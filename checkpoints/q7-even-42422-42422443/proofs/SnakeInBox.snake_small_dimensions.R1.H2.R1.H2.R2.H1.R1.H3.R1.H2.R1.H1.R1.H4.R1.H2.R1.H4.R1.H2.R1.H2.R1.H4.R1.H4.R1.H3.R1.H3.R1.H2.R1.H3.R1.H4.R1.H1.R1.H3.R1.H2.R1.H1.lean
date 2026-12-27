import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s32395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506535) (lf 999907978860085268) (lf 90117)) (node (lf 3288670247) (lf 1144031962157006934) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461164236816) (lf 1080990361923141684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 1022431474957811738) (lf 7449927727) (lf 7449927727))) (node (node (lf 1384593) (lf 117653515894789) (lf 7010483408616565243930) (lf 1384593)) (node (lf 64324987297813) (lf 126450682724396) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 981896874993287244) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852564533) (lf 1130507972423172152) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 117653515960325) (lf 990896382632509476) (lf 14161191059)) (node (lf 8523341871) (lf 1144050653250650156) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 1008923970718318676) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 6493974566855176880140) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1810593) (lf 1080976068271767559) (lf 999906882167013438) (lf 1810593)) (node (lf 15638012101) (lf 1035953265466703918) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 9372063014101892137072) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 7674638246268285353998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3424627) (lf 999883789738131478) (lf 1204359)) (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 6107603027) (lf 100061195911222) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 1022425977802244128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 100064484048942) (lf 108861986488346) (lf 13624270987)) (node (lf 105015777091751) (lf 112155823800364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 9150566957436944203852) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 138003609010238) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 136348368306228) (lf 8560081975002093977638) (lf 84023517546404981246148614)) (node (lf 14161584323) (lf 1008906378532012078) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1117018059967332436) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 108861046964236) (lf 3195149) (lf 3195149))) (node (node (lf 1288063580436119566) (lf 125351037091845) (lf 999907982081310788) (lf 1288063580436119566)) (node (lf 1679437) (lf 1035927976698888244) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 1022405085873045518) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 999906878945787918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 3473789) (lf 999890386807996438) (lf 1351813)) (node (lf 11068532859376786292748) (lf 1117019160351539302) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308436063486509076) (lf 8412679167994082541622) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974947) (lf 1022425978070679588) (lf 974947) (lf 974947))) (node (node (lf 79174434898054) (lf 119855827861550) (lf 999895885037305888) (lf 79174434898054)) (node (lf 1515577) (lf 119852807913516) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 119852807913550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543862660726840) (lf 124809335406672) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825475609) (lf 981884783251111990) (lf 101166881374256) (lf 3825475609)) (node (lf 1026932878649892996) (lf 5637783598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 8855473100950141190230) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 7231799294908138962958) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 119852807913477) (lf 14899789894) (lf 11476967587)) (node (lf 130306155323533) (lf 123151745400884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 1022401787740766228) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 127552879132686) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335877) (lf 8925855788) (lf 999906879482658838) (lf 335877)) (node (lf 11215841098488869093392) (lf 5637521452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 9150611981338590085174) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 1022435873809694758) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 136348502523950) (lf 990906277968871456) (lf 11879456911)) (node (lf 1116994424628641944) (lf 1080983764853276716) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1144037465621479638) (lf 1080983764853276750) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2056411) (lf 1859804) (lf 2056411) (lf 2056411))) (node (node (lf 14698111115) (lf 1144014369836744758) (lf 104465953177656) (lf 14698111115)) (node (lf 4899528773) (lf 981902372551442478) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 9372026973210245202010) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244337) (lf 7231844330904412749838) (lf 3244337) (lf 3244337))) (node (node (lf 56628003282983) (lf 139646903238740) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920480632667160590) (lf 1144031961552699444) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 1022407285433204758) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 990883187419037716) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3359083) (lf 114359142055956) (lf 155655)) (node (lf 3825541157) (lf 1035947770123173978) (lf 3825541157) (lf 3825541157)) (node (lf 123709085556881) (lf 1144046255204073524) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1044959918455324698) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646761) (lf 125353251864620) (lf 999887088541499418) (lf 1646761)) (node (lf 11363716796102272647188) (lf 918834384642424876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103971162662587912732344344) (lf 1080976068271833164) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 1022431476971077688) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 123154228576308) (lf 999907979933827108) (lf 12013756563)) (node (lf 1564849) (lf 5637570606) (lf 1564849) (lf 1564849)) (node (lf 1013431976714764496) (lf 1008926169741606996) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 7674584201973245181964) (lf 3162371) (lf 3162371))) (node (node (lf 990879889287708812) (lf 1144026463994478597) (lf 999913479236878398) (lf 990879889287708812)) (node (lf 1663051) (lf 1117019159478976558) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1022418279878557708) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 96766553096206) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3252619) (lf 6789122477532624715798) (lf 1335435)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1035927976699084854) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 120957017284640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 5234868229) (lf 122060555894810) (lf 1155085)) (node (lf 105015642841255) (lf 1035940071326973996) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454455960) (lf 9371954907919625748556) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 16845881406) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 139646432870407) (lf 101166210285606) (lf 963853893275631750)) (node (lf 1613893) (lf 1116992771199516718) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1144040757645852756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 14899314700) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 126452897726542) (lf 999913479639531588) (lf 6509830161)) (node (lf 12249124497688531386436) (lf 112155421147188) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 1022413881966198798) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 999907978457432078) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 3383707) (lf 999895884366217238) (lf 188423)) (node (lf 34637904994343) (lf 1117024657037197317) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419557713788998) (lf 9371909859828724056118) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811059) (lf 124809335046180) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 125351036829701) (lf 999900283083882528) (lf 1140973581)) (node (lf 11511025036863824265240) (lf 131948912214060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 131948912214094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775325369) (lf 15235416144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780631) (lf 1026920777309929477) (lf 7674728336952530599984) (lf 10805780631)) (node (lf 47834057990211) (lf 126450682937390) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273252903) (lf 9372062999808240975958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 82472901722126) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 125351037140997) (lf 118761215164496) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 117653516222516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 1130507970007253012) (lf 1859787) (lf 1859787)) (node (lf 3473751) (lf 6493947549655459119124) (lf 3473751) (lf 3473751)))) (node (node (node (lf 598033) (lf 9060122668) (lf 8560181045397803286550) (lf 598033)) (node (lf 16174686377) (lf 125351036829740) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 9371981917422762115126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 15235072038) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 100059182432261) (lf 118757993938976) (lf 14026940557)) (node (lf 172626681348122) (lf 1080987063388209196) (lf 172626681348122) (lf 172626681348122)) (node (lf 1843297) (lf 1035951066443415630) (lf 1843297) (lf 1843297)) (node (lf 3113068) (lf 15571116136) (lf 3113068) (lf 3113068))) (node (node (lf 1319067) (lf 112155823800325) (lf 108863999754296) (lf 1319067)) (node (lf 5436416069) (lf 1144031961552699438) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 9150612004428334268512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391797) (lf 999887087736193038) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120682653817520134) (lf 981902375571374166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523155985) (lf 1080983764853276724) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315497005) (lf 1022431474689376278) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 96766955749396) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 14899380244) (lf 286739)) (node (lf 7046897705) (lf 1117012563281772634) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898653896) (lf 7896125297933001785398) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 1022408385615937568) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 131950321729580) (lf 96767358402586) (lf 1812045835)) (node (lf 34638441930775) (lf 981884780365135916) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 8486466156383682871372) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 124809469427768) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 125351036878855) (lf 999917875538624548) (lf 10182981044251920580612)) (node (lf 12819243169) (lf 126450682724398) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976446263456) (lf 1144034160575987796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 990888684440387596) (lf 3547567) (lf 3547567))) (node (node (lf 2214780943) (lf 9060384846) (lf 118760007204926) (lf 2214780943)) (node (lf 6107553867) (lf 1144050653250650158) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 124809469067276) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 7674701296663068655630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3449251) (lf 990879889018322966) (lf 1597603)) (node (lf 385067) (lf 1117018060839911524) (lf 385067) (lf 385067)) (node (lf 981902380672499858) (lf 981884780365381686) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8892402629997261095088) (lf 15235022880) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 8926167086) (lf 990882088712699936) (lf 13758472331)) (node (lf 135802505322647) (lf 117653516173356) (lf 135802505322647) (lf 135802505322647)) (node (lf 190221619118106) (lf 9371972922318135263308) (lf 190221619118106) (lf 190221619118106)) (node (lf 16577650871) (lf 16845930564) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 100064484245558) (lf 108862791794726) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 963882476215304238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 8486484176279750525014) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 990873291411587086) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 136347495546885) (lf 14899773508) (lf 1319057)) (node (lf 121510062301387) (lf 1008918473160097844) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 936826794463068174) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 114358739402766) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 3506559) (lf 8560117995003019984918) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 1144046255808168048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110882003) (lf 9150566945342316298294) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 16845668388) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 126452897726510) (lf 7969849211738563002400) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 1026938369496236076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305037) (lf 1008923970718318670) (lf 15101305037) (lf 15101305037)) (node (lf 136904835801273) (lf 124809469689944) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877013) (lf 1035927978913873974) (lf 122060556075056) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 117653516222510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 9371954915616207143002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 7231817309306648477710) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 126452763508820) (lf 127557308317776) (lf 88253503491431971867082756)) (node (lf 8707854109071898083468) (lf 126450682986548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 1022435872601735188) (lf 1663147) (lf 1663147)) (node (lf 3227993) (lf 7969714097152671875092) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253511) (lf 112159112134700) (lf 114359276273686) (lf 1253511)) (node (lf 3691421747) (lf 100059182432300) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 112155823816780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 1022435874480783408) (lf 991349) (lf 991349))) (node (node (lf 7674638256168252850316) (lf 112159112134708) (lf 14899478560) (lf 7674638256168252850316)) (node (lf 516151) (lf 1080989262411497516) (lf 516151) (lf 516151)) (node (lf 193520556703776) (lf 1117018059967332430) (lf 193520556703776) (lf 193520556703776)) (node (lf 210015244697710) (lf 78074720927756) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14832328853) (lf 981896878013235276) (lf 999917876880801848) (lf 14832328853)) (node (lf 7047094345) (lf 1080983764853276718) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 9372026976508780085344) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 8560027918612425900046) (lf 3424567) (lf 3424567))) (node (node (lf 127005875298467) (lf 1026938371845161046) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412305) (lf 1035951066443415604) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302001868) (lf 138003608682518) (lf 131957302001868) (lf 131957302001868)) (node (lf 3375461) (lf 7231979442191768993812) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7010456384819777716246) (lf 1204357)) (node (lf 15637749927) (lf 1026943869403299936) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 8486421108292781178934) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 1022418281220735008) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476770955) (lf 139647037456428) (lf 999903581216161818) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 1080963973643681836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 8265123241897275113548) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 16845832248) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 131948911951877) (lf 14899511332) (lf 1237015)) (node (lf 12416589985) (lf 918834384642424878) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 1117015860944044116) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 990896381021896716) (lf 3227913) (lf 3227913))) (node (node (lf 4228079639) (lf 119855693643854) (lf 14899724350) (lf 4228079639)) (node (lf 13758980235) (lf 963870381587218484) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1022398488803180558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 8560145012202737745934) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 3375485) (lf 90170020102166) (lf 303109)) (node (lf 26941055131685) (lf 1144039658604183652) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623812) (lf 1116992771199762486) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 1022418281489170468) (lf 974965) (lf 974965))) (node (node (lf 5301739535) (lf 117656670355502) (lf 91270202834976) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 131948912164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 9150666036628746534988) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164312) (lf 1044959921408114758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 963870381587218437) (lf 14899527718) (lf 5972893719)) (node (lf 918844288368394372) (lf 1035940071326973998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 8412724221582542372950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 5682272792713718054926) (lf 3408159) (lf 3408159))) (node (node (lf 15100813457) (lf 139646903238734) (lf 999917877820325958) (lf 15100813457)) (node (lf 130306155323589) (lf 1144026463994478644) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941731) (lf 138003608616974) (lf 1941731) (lf 1941731)) (node (lf 3375445) (lf 122060555796494) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204807) (lf 9060384773) (lf 999903580947726358) (lf 204807)) (node (lf 1450033) (lf 3490037804) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 8855446061760190873654) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 1022424878693253158) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 131950455947310) (lf 990899680899006496) (lf 5436088337)) (node (lf 136901614297257) (lf 1144031961552699436) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202833862871) (lf 1144031961552699470) (lf 140202833862871) (lf 140202833862871)) (node (lf 9187586568371679461560) (lf 16846094424) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576596) (lf 1080963975187660854) (lf 7231979461982978293816) (lf 7969822190145161576596)) (node (lf 8486466154191170060422) (lf 126450682986542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 8855473103149164445786) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440943) (lf 84671925010446) (lf 3440943) (lf 3440943))) (node (node (lf 1026913085091496068) (lf 136348368306260) (lf 1818844) (lf 1026913085091496068)) (node (lf 12322920481182758551622) (lf 981902372551442484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 925805) (lf 15234924564) (lf 925805) (lf 925805)) (node (lf 3359067) (lf 7231862348601457147924) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253509) (lf 8926117932) (lf 1044957169407819798) (lf 1253509)) (node (lf 12282388627) (lf 117653515960364) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1080976068271784012) (lf 66526426882133) (lf 66526426882133)) (node (lf 958565) (lf 1044959919931719728) (lf 958565) (lf 958565))) (node (node (lf 5570207763) (lf 5637570565) (lf 7674638258362913259556) (lf 5570207763)) (node (lf 1040447) (lf 1117019159478976556) (lf 1040447) (lf 1040447)) (node (lf 123710025212065) (lf 1117024657037197390) (lf 123710025212065) (lf 123710025212065)) (node (lf 1720444884563640382) (lf 7674512144379207122956) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319061) (lf 1026932874287022156) (lf 14765457464) (lf 1319061)) (node (lf 14564270279) (lf 1035951066443415598) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 9372063007504822370404) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211577) (lf 990883187016384526) (lf 3211577) (lf 3211577))) (node (node (lf 1035927981128999046) (lf 1080981567373705302) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192777) (lf 1035953265466703924) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 1022405086678351898) (lf 7584211023) (lf 7584211023)) (node (lf 3359079) (lf 104463537258516) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 108861583835156) (lf 286725)) (node (lf 3825541159) (lf 1008926172358901850) (lf 3825541159) (lf 3825541159)) (node (lf 123709085556937) (lf 1117019159478976564) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 1646737) (lf 119855693643820) (lf 7231844337501482516506) (lf 1646737)) (node (lf 11363716797751741530148) (lf 131948911951916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769429) (lf 1008918473160163404) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852433461) (lf 1022424879901212728) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 117656670355508) (lf 999903581887250468) (lf 10403111059)) (node (lf 17114325175) (lf 100059182432302) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961569) (lf 1080981565829988436) (lf 123709890961569) (lf 123709890961569)) (node (lf 1148555360443547838) (lf 7674566187574735667212) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220749) (lf 1080976069815566412) (lf 107764890763326) (lf 1220749)) (node (lf 14564335817) (lf 1117018059967332398) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 1022395190134030348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 990888684574605326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3473779) (lf 8559982887014198624278) (lf 1335431)) (node (lf 15637815465) (lf 1144037459110920199) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 981884780365332534) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1130512368859136032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476885643) (lf 100064618266670) (lf 999913476820959258) (lf 11476885643)) (node (lf 105015777091735) (lf 963882476215304236) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570648) (lf 9371927886321861476428) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 1044959920871243838) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 136347495333895) (lf 96768163708966) (lf 118209782161559)) (node (lf 13624729795) (lf 1026920777309929518) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1144039658134208596) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 114358605185036) (lf 3244301) (lf 3244301))) (node (node (lf 1288063580033433614) (lf 125353251864654) (lf 8560181070686570725444) (lf 1288063580033433614)) (node (lf 42336231399437) (lf 1080963973643681844) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 1130491476929937422) (lf 893027) (lf 893027)) (node (lf 3375437) (lf 107761669537806) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3506557) (lf 91269531746326) (lf 1613957)) (node (lf 11068532857727317475340) (lf 1117019160485757030) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761367) (lf 8486466144289054965814) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 936838889090973732) (lf 974931) (lf 974931))) (node (node (lf 9664848006) (lf 123154228576302) (lf 96767761055776) (lf 9664848006)) (node (lf 66524279136309) (lf 123151745450028) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 123151745450062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496542763149099064) (lf 124809469624400) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972959257) (lf 981884783385329718) (lf 990896383437815856) (lf 5972959257)) (node (lf 1630279) (lf 119852807864366) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 9150621006130030886998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 7305586271203111387150) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 119855693643860) (lf 127556637229126) (lf 12013838499)) (node (lf 130306960629957) (lf 131948912164916) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056431) (lf 1022405086275698708) (lf 2056431) (lf 2056431)) (node (lf 3359063) (lf 5903633724897170210836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598021) (lf 9060073516) (lf 107762206408726) (lf 598021)) (node (lf 91882494582086001678942224) (lf 117653515911212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 9371972910223507357750) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 124809469280294) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 139646432821253) (lf 999913477223612448) (lf 14026940559)) (node (lf 172627486720042) (lf 1117012562409111596) (lf 172627486720042) (lf 172627486720042)) (node (lf 139653010940122) (lf 1117012562409111630) (lf 139653010940122) (lf 139653010940122)) (node (lf 25502318700) (lf 2056412) (lf 25502318700) (lf 25502318700))) (node (node (lf 119857170497674) (lf 1144014369366392839) (lf 107764488110136) (lf 119857170497674)) (node (lf 5436416071) (lf 1008923970718318638) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 9372063002007264231514) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 7674566188674247294990) (lf 3260721) (lf 3260721))) (node (node (lf 56628003266595) (lf 139646433132551) (lf 56628003266595) (lf 56628003266595)) (node (lf 1712209) (lf 1008926169741606964) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 1022408384944848918) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 91269397528596) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3391851) (lf 999917874464882708) (lf 548871)) (node (lf 7046766629) (lf 1080983764853276677) (lf 7046766629) (lf 7046766629)) (node (lf 132505178579089) (lf 1144050653250650164) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 15234973722) (lf 17114734831) (lf 17114734831))) (node (node (lf 7379454317793767374980) (lf 125351036813319) (lf 87971265249306) (lf 7379454317793767374980)) (node (lf 1499191) (lf 100060793061420) (lf 1499191) (lf 1499191)) (node (lf 103972048106303450790821912) (lf 1117004865827668044) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817079) (lf 1022435875017654328) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 123154362794036) (lf 108862657576996) (lf 14161240211)) (node (lf 1564833) (lf 119852807651374) (lf 1564833) (lf 1564833)) (node (lf 8302034753247350751392) (lf 1035947767908483156) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3416479) (lf 7674593209172499939340) (lf 3416479) (lf 3416479))) (node (node (lf 2214813719) (lf 1144026464464650316) (lf 114361960628286) (lf 2214813719)) (node (lf 5302231115) (lf 1144040757645852718) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1022431474018287628) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 8560117990604973473806) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3375481) (lf 7010483406417541988374) (lf 1597579)) (node (lf 3154485291) (lf 1080989262411497477) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 1080963973643878454) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 124809335013408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 8926117934) (lf 14765211674) (lf 9887652990688889487364)) (node (lf 105015642841239) (lf 1080976068271767596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8486529206778466173004) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 1022425980218163268) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 139647037456436) (lf 990896382766727206) (lf 7896026202252887867526)) (node (lf 55530505183301) (lf 1144014369366392878) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 1117024657037197396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 127552744914956) (lf 3195157) (lf 3195157))) (node (node (lf 1297089471455625232) (lf 131948912164869) (lf 990910678431367236) (lf 1297089471455625232)) (node (lf 100344827885064449117683724) (lf 112155823800372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 1022418280012775438) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 108861181181966) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 3408255) (lf 96767089967126) (lf 319495)) (node (lf 26941189316623) (lf 1117024657037197319) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788950) (lf 8412697182392592056374) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 679987) (lf 124809469263908) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 125353251864622) (lf 101165807632416) (lf 2214731791)) (node (lf 11511308765289750364184) (lf 136347495596076) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890977997) (lf 136347495596110) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238745) (lf 16846028880) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393367) (lf 1026920779524898870) (lf 108863462883376) (lf 12416393367)) (node (lf 56630687948871) (lf 131948912164910) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 8412724223781565628506) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375405) (lf 5903651735997144842254) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 125353251864660) (lf 122060556337232) (lf 1351717)) (node (lf 8707800064226900869260) (lf 119852807913524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 1022425976996937748) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 84672327663636) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014184452) (lf 100059182366725) (lf 108861718052886) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 126450682675244) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 9150666024534118629430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 16845684774) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 100064484048948) (lf 122060555943968) (lf 11879587985)) (node (lf 1414164371210584090) (lf 1117015860944044076) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 53332287299617) (lf 1080987063388209230) (lf 53332287299617) (lf 53332287299617)) (node (lf 25502318700) (lf 5903597691702104670220) (lf 25502318700) (lf 25502318700))) (node (node (lf 14832378011) (lf 112159112200268) (lf 990906279579484216) (lf 14832378011)) (node (lf 5973286981) (lf 1008926169741606958) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 9371972933313251541088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 87970459942926) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952419553286) (lf 1008923973335646294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412361) (lf 1117012562409111604) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177957) (lf 120956346195990) (lf 16175177957) (lf 16175177957)) (node (lf 3440993) (lf 7969822183543728963604) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 127553281785876) (lf 548883)) (node (lf 11342766245) (lf 1144034160575987717) (lf 11342766245) (lf 11342766245)) (node (lf 1008921229187940496) (lf 8043699250522946633782) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129722695729) (lf 1130494776672829472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812062219) (lf 131948911886343) (lf 101165404979226) (lf 1812062219)) (node (lf 31339772698647) (lf 1008906378532012076) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 8855401037858544992332) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 138003608961080) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 126450682724357) (lf 118758262374436) (lf 83418980840614172431630340)) (node (lf 1515697) (lf 131948911951918) (lf 1515697) (lf 1515697)) (node (lf 1013430876934635680) (lf 1026943867054456916) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 96766418878476) (lf 3383707) (lf 3383707))) (node (node (lf 4228128791) (lf 117656670355534) (lf 122060556189758) (lf 4228128791)) (node (lf 5302214667) (lf 918834384642424884) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803241) (lf 1044959917515800588) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227973) (lf 7969849201842958352398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 999887088273063958) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1117018059967332359) (lf 3154468875) (lf 3154468875)) (node (lf 48933972369477) (lf 1008906378532257846) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919390896) (lf 16845635616) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13758505101) (lf 5637521415) (lf 999889287967440928) (lf 13758505101)) (node (lf 135801968320663) (lf 123151745400876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558295504352788506) (lf 8855473095452583051340) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2039929) (lf 1022431477910601798) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 100064618463286) (lf 114360350015526) (lf 1677910037)) (node (lf 125907571876035) (lf 981896874993221678) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 8855419057754612645974) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 999880490666328078) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 136348368306254) (lf 127556503011396) (lf 15100813457)) (node (lf 114912724082829) (lf 1035940071326974004) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1022431474152505358) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 990910674807488526) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 3539327) (lf 101165136543766) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 1144050653250650117) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 9371927874227233570870) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 1022413883576811558) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 131948911902725) (lf 990896382364074016) (lf 3288473613)) (node (lf 12416639145) (lf 1035945568885194796) (lf 12416639145) (lf 12416639145)) (node (lf 123160135155916) (lf 1026938369496236110) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121531563521933528) (lf 1044959922616074328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416458905) (lf 1080963973643681797) (lf 14765391920) (lf 12416458905)) (node (lf 127008023060679) (lf 119852807913518) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 8486529214475047567450) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 7969687072256372719630) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 126452897726548) (lf 14765719640) (lf 88255274378863047984037892)) (node (lf 44535523139655) (lf 131948912214068) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023323630321834) (lf 124809334915092) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 990879888884105236) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 112155286667271) (lf 118757322850326) (lf 1384583)) (node (lf 434227) (lf 112155286732844) (lf 434227) (lf 434227)) (node (lf 1777753) (lf 963882476215320652) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 124809335144496) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 5234917381) (lf 127554087092256) (lf 1204243)) (node (lf 8523341879) (lf 1117018059967332396) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401054597152) (lf 1144039658134208590) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884563640382) (lf 5903624713299868942348) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269901) (lf 1008918475777507404) (lf 118759604551736) (lf 1269901)) (node (lf 7047159881) (lf 1117012562409111598) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 8855473108646722584676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 90169483231246) (lf 3473719) (lf 3473719))) (node (node (lf 819747502366670982) (lf 1035945571099918422) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62127843434513) (lf 1080987063388209204) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1044959918186889238) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 990896381558767636) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7231817313704694988822) (lf 1335429)) (node (lf 11879653541) (lf 1035951068658057312) (lf 11879653541) (lf 11879653541)) (node (lf 8855446076609772716176) (lf 8855355989767643299894) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 1130504672277626912) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624254603) (lf 3490037765) (lf 8560145018799807512602) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1116992771199516716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930377) (lf 8412697194487219961932) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 936853182742134846) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 131950321729588) (lf 127554355527716) (lf 5838675991)) (node (lf 104465954111648) (lf 100060793061422) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 1144037459110920276) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 999903580276637708) (lf 3260681) (lf 3260681))) (node (node (lf 4228079631) (lf 119855827861582) (lf 127556100358206) (lf 4228079631)) (node (lf 14698504387) (lf 981884780365135924) (lf 14698504387) (lf 14698504387)) (node (lf 9150634525732254580904) (lf 675618016075104270) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 104463134605326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 3391869) (lf 6789149499130388987926) (lf 565253)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 1144014369366638646) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958563) (lf 1022421580024102948) (lf 958563) (lf 958563))) (node (node (lf 5301985295) (lf 117656804573230) (lf 6789194540624220913696) (lf 5301985295)) (node (lf 9076626847213796245654) (lf 136347495546924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 9372026965513663807564) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466164280) (lf 15235334214) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 963870384741597238) (lf 127554489745446) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 1080976068271767598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 8486511197877514797142) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 5903633721598635327502) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 139647037456462) (lf 118760544075846) (lf 2617548835)) (node (lf 114912724033677) (lf 5637783604) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 1044959917650018318) (lf 2056429) (lf 2056429)) (node (lf 3391829) (lf 14765113358) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335879) (lf 117656804573189) (lf 8560145016600784257046) (lf 335879)) (node (lf 26941189365777) (lf 100059182383148) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 9371954895824997842998) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 1022425978204897318) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 136347495284741) (lf 107762877497376) (lf 5436219409)) (node (lf 136901614297241) (lf 1008926169741606956) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612375) (lf 1008926169741606990) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531562716496056) (lf 15235530972) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 1116992771199516677) (lf 990896383974686776) (lf 1269787)) (node (lf 1035945575462789254) (lf 131948912214062) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 9150621008329054142554) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 6493974567954688507918) (lf 3457327) (lf 3457327))) (node (node (lf 125355399856260) (lf 136347495596039) (lf 15571058792) (lf 125355399856260)) (node (lf 100949364581849158054887438) (lf 1008923970718318644) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194637) (lf 16845537300) (lf 7584194637) (lf 7584194637)) (node (lf 3391835) (lf 7305649324896429572116) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384581) (lf 9060335660) (lf 14899396630) (lf 1384581)) (node (lf 100067571941522) (lf 119852807651372) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603545) (lf 1117004865827618892) (lf 48934106603545) (lf 48934106603545)) (node (lf 958549) (lf 15235153968) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 8926167092) (lf 990888686051000356) (lf 10134659219)) (node (lf 4228309039) (lf 1144040757645852716) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179345) (lf 1144046255204073550) (lf 123710025179345) (lf 123710025179345)) (node (lf 140204310257855) (lf 81373255860236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14832378005) (lf 1035940073407561804) (lf 14899675192) (lf 14832378005)) (node (lf 15638012103) (lf 1080987063388209198) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 9150666050922397696102) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227961) (lf 8560036925811680657422) (lf 3227961) (lf 3227961))) (node (node (lf 1035927981061849222) (lf 1117010363385823237) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553310987325458780586000) (lf 1080989262411497524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 1022408385213284378) (lf 7584210991) (lf 7584210991)) (node (lf 3408231) (lf 7305793440084505690132) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 990906277163565076) (lf 548869)) (node (lf 7046766631) (lf 1026940568519524357) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579145) (lf 1144040757645852724) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 124809334964250) (lf 8523735087) (lf 8523735087))) (node (node (lf 1384601) (lf 119855827861548) (lf 7969714100451206758426) (lf 1384601)) (node (lf 11363716797751741530132) (lf 136347495333932) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287332377) (lf 1026932871938080844) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114405) (lf 1022425979412856888) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 119852807651333) (lf 104464611000356) (lf 12013723795)) (node (lf 17047216310) (lf 112155286732846) (lf 17047216310) (lf 17047216310)) (node (lf 123709890896033) (lf 1117010363385823316) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555359906676926) (lf 990879888347234316) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1810581) (lf 1117004865827602437) (lf 999907981678657598) (lf 1810581)) (node (lf 15638077641) (lf 1144039658134208558) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 1022405085738827788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 999895883829346318) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3506547) (lf 84672461881366) (lf 1597575)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 5839151123) (lf 1008906378532208694) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856721) (lf 1022431475360464928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624369291) (lf 112159112134702) (lf 114359544709146) (lf 13624369291)) (node (lf 101717107859607) (lf 981896874993221676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962432152) (lf 8412724216084984234060) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130743) (lf 12751495230) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 139646432870405) (lf 990893084231794726) (lf 118209782145171)) (node (lf 14161600707) (lf 1035927976698888238) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 1080990361923141716) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 118756651761676) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 125353386082382) (lf 108864805060676) (lf 1318945)) (node (lf 44535388872717) (lf 1116992771199516724) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 1022407284896333838) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 7969885230639977381902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 3539325) (lf 6789194535126662774806) (lf 1105927)) (node (lf 26941189349415) (lf 1144040758115811430) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 8855401025763917086774) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 1022431475628900388) (lf 974899) (lf 974899))) (node (node (lf 9597698182) (lf 123151745138695) (lf 7969822190140798730272) (lf 9597698182)) (node (lf 66524279136297) (lf 125351037141036) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 125351037141070) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456473) (lf 1044959922079203408) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5973155865) (lf 1008906378532012039) (lf 999903582692556848) (lf 5973155865)) (node (lf 47834058006599) (lf 123151745400878) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 9150666042126304673878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 990874390923231246) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 119855827861588) (lf 990910679236673616) (lf 11476983971)) (node (lf 121509793800333) (lf 136347495546932) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 1130491477332590612) (lf 1958091) (lf 1958091)) (node (lf 3408215) (lf 6789077440436839301140) (lf 3408215) (lf 3408215)))) (node (node (node (lf 204817) (lf 8925904940) (lf 990900779739562006) (lf 204817)) (node (lf 11216124826914795094032) (lf 119852807602220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 8855473083357955145782) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056371) (lf 138003608813606) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 139646903238702) (lf 114359947362336) (lf 10805715085)) (node (lf 172627486720026) (lf 1144034160575987756) (lf 172627486720026) (lf 172627486720026)) (node (lf 139653010940118) (lf 1144034160575987790) (lf 139653010940118) (lf 139653010940118)) (node (lf 25502318700) (lf 1859806) (lf 25502318700) (lf 25502318700))) (node (node (lf 10805797013) (lf 1144014369970962486) (lf 990900782021263416) (lf 10805797013)) (node (lf 5973286983) (lf 1080981565829988398) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 8486529217773582450784) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 7969714093854136991758) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 139647037456468) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 1026940568519524404) (lf 53331750412365) (lf 53331750412365)) (node (lf 893005) (lf 1022418280549646358) (lf 893005) (lf 893005)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 118757188632596) (lf 155659)) (node (lf 3825606697) (lf 1080983766262743130) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353737) (lf 918834384776822838) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 16845586458) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 126450682658821) (lf 91269800181786) (lf 1138699)) (node (lf 31339772796967) (lf 100061195714604) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584074776) (lf 1144026463994544204) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 120958627897400) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 125351036878853) (lf 990906278237306916) (lf 7748434236364146507923)) (node (lf 12819308721) (lf 123151745187886) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976714764448) (lf 1080983764853276756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3482023) (lf 91268860657676) (lf 3482023) (lf 3482023))) (node (node (lf 2214813711) (lf 1144026464598868044) (lf 990910678028714046) (lf 2214813711)) (node (lf 6107537483) (lf 1117024657037197358) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899593) (lf 1022435872064864268) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 101164599672846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3408249) (lf 7231844335302459260950) (lf 1335443)) (node (lf 368683) (lf 1080989263820882020) (lf 368683) (lf 368683)) (node (lf 14698569923) (lf 1116992771199713334) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 124809469231136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887797105876965343236) (lf 9060335662) (lf 14899429402) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 1144026463994478636) (lf 100617327796375) (lf 100617327796375)) (node (lf 190221619183690) (lf 8855464088253328293964) (lf 190221619183690) (lf 190221619183690)) (node (lf 16577781975) (lf 124809469526084) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198214) (lf 918834388602028086) (lf 104464745218086) (lf 963870386017198214)) (node (lf 55531042086981) (lf 112155421147182) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1144046255204073556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 6493920524759159963662) (lf 3227925) (lf 3227925))) (node (node (lf 1319065) (lf 131950321729614) (lf 118760409858116) (lf 1319065)) (node (lf 12249124496039062568972) (lf 963882476215304244) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909355) (lf 1022424877082640398) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 990906276760911886) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 3441023) (lf 7674674279463350894614) (lf 581639)) (node (lf 34637904994319) (lf 1144046255204073477) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104419557713690646) (lf 8486484158687564480566) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13651122103079349665842) (lf 1044959919126413348) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473615) (lf 125353386082350) (lf 7305766425083811184672) (lf 3288473615)) (node (lf 94300641405253634983526424) (lf 139646433132588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305051) (lf 139646433132622) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238713) (lf 120960775381080) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563877015) (lf 1026920777309929479) (lf 114361021104176) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 136347495546926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 8486511200076538052698) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391789) (lf 6493947546356924235790) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 125351037140999) (lf 14765654096) (lf 55528357437477)) (node (lf 8707854109071898132620) (lf 123151745450036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 936830092997951508) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 6493974571253223391252) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1106053) (lf 100064484048940) (lf 999913476552523798) (lf 1106053)) (node (lf 131953274978448) (lf 136347495284780) (lf 131953274978448) (lf 131953274978448)) (node (lf 9076770979996205891734) (lf 9372026953419035902006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 1022418282294476848) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 100059182432263) (lf 14765260832) (lf 14027071633)) (node (lf 1564735) (lf 1144037459110920236) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 1144037459110920270) (lf 193520556769360) (lf 193520556769360)) (node (lf 25502318700) (lf 6493893502061884063756) (lf 25502318700) (lf 25502318700))) (node (node (lf 10403094669) (lf 112155823800327) (lf 999913478834225208) (lf 10403094669)) (node (lf 7047028805) (lf 1026940568519524398) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 8855473106447699329120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473717) (lf 7674584203072756809742) (lf 3473717) (lf 3473717))) (node (node (lf 127004935774371) (lf 1026938369496236037) (lf 127004935774371) (lf 127004935774371)) (node (lf 62127843434569) (lf 1144034160575987764) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 124809334931478) (lf 16175177933) (lf 16175177933)) (node (lf 3490145) (lf 990893083023835156) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 5903651740395191353366) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1144034161180262490) (lf 11879653543) (lf 11879653543)) (node (lf 1080978823225868432) (lf 8265060179407863906358) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129722499121) (lf 1022413883174158368) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 139646432804869) (lf 7969849208440028119066) (lf 9597722763)) (node (lf 30239992635415) (lf 1026920777309929516) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 9150548943038434689100) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 1044959920468590648) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981059645284720644) (lf 126452763508788) (lf 1044956070835716132) (lf 10182981059645284720644)) (node (lf 1515681) (lf 136347495333934) (lf 1515681) (lf 1515681)) (node (lf 1859683) (lf 1035951066443415636) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761))) (node (node (lf 4228128783) (lf 117656804573262) (lf 14765506622) (lf 4228128783)) (node (lf 13758980291) (lf 100060793061428) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063176) (lf 15234859020) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260741) (lf 990896381156114446) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 3187075) (lf 87970996813846) (lf 106501)) (node (lf 352291) (lf 1117018060974129252) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 1026920777310175286) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367650955440) (lf 1022408385884373028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 918813498284261508) (lf 9060384814) (lf 90170691190816) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 125351037091884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 9150621000632472748108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 66528305946681) (lf 1022435875957178438) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797335) (lf 100061195714565) (lf 118758396592166) (lf 2214797335)) (node (lf 125907840311491) (lf 1008918473160097838) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644037) (lf 9150566962934502342742) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 8559955861018387841038) (lf 3211543) (lf 3211543))) (node (node (lf 1843361) (lf 136348502523982) (lf 114362497499206) (lf 1843361)) (node (lf 121509793849541) (lf 1080976068271767604) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164704931299370) (lf 1022435872199081998) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3260753) (lf 999917874062229518) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 9060122629) (lf 7969849206241004863510) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 1144050653720461432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 8412724203990356328502) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 1022418281623388198) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 131950321729582) (lf 999903581618815008) (lf 5435957261)) (node (lf 12416639129) (lf 1080981565829988396) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 1080981565829988430) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 14496325720) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563942553) (lf 1080963975053443126) (lf 14899609648) (lf 14563942553)) (node (lf 963880284776317062) (lf 123151745450030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777063) (lf 8855464095949909688410) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 990876589946519566) (lf 3359023) (lf 3359023))) (node (node (lf 92370051022980) (lf 131950321729620) (lf 14899937368) (lf 92370051022980)) (node (lf 44535523106831) (lf 136347495596084) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 124809469132820) (lf 1941613) (lf 1941613)) (node (lf 3293529) (lf 999887088138846228) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646727) (lf 112159246352428) (lf 122060555862038) (lf 1646727)) (node (lf 450611) (lf 5234917420) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 981896874993238092) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 124809469362224) (lf 8121131093) (lf 8121131093))) (node (node (lf 1543675923) (lf 8926117940) (lf 990883188492779556) (lf 1543675923)) (node (lf 516143) (lf 1144039658134208556) (lf 516143) (lf 516143)) (node (lf 123710025212121) (lf 1117019159478976590) (lf 123710025212121) (lf 123710025212121)) (node (lf 210015244697662) (lf 6051198665889813790732) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14832328845) (lf 1026932874152804428) (lf 122060556140600) (lf 14832328845)) (node (lf 13490512069) (lf 1144034160575987758) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 9371981942711529554020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 7305658328797149446158) (lf 3522871) (lf 3522871))) (node (node (lf 1035920284480454790) (lf 1080981565829988357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192781) (lf 1117015860944044084) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 15234940950) (lf 7584211047) (lf 7584211047)) (node (lf 3457381) (lf 999903580813508628) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7969687076654419230742) (lf 1597573)) (node (lf 12416524453) (lf 1080987064797626464) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 9150503894947532996662) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 1022424878290599968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 8925904942) (lf 104463939911706) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 1144014369366392876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 8486484170782192386124) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 972881979761164350) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 131950455947316) (lf 6789194543922755797030) (lf 5838659603)) (node (lf 4765294659) (lf 100061195714606) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1035953265466703956) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 104463000387596) (lf 3293449) (lf 3293449))) (node (node (lf 4228046863) (lf 123154228576334) (lf 7674737355146901635140) (lf 4228046863)) (node (lf 14698504331) (lf 1008906378532012084) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579047833768) (lf 1022399588314824718) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 7674728318260832927758) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 3416479) (lf 7305658333195195957270) (lf 1155205)) (node (lf 11068532859376786292772) (lf 1080990363332509798) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 8043744286519220420662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 1130507971080994852) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 119852807602181) (lf 7674638256163890004000) (lf 81605370723237347941498886)) (node (lf 9076653869361651826838) (lf 139646433083436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 9372062994310682837068) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466033208) (lf 16845946950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 963870384875814966) (lf 990893084902883376) (lf 3825410069)) (node (lf 1026930679425286276) (lf 1117004865827602478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 8855446079352376918102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 6493929531958414721038) (lf 3522847) (lf 3522847))) (node (node (lf 3422871587) (lf 117653516222469) (lf 122060556255302) (lf 3422871587)) (node (lf 130306960662733) (lf 117653516173364) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 15234875406) (lf 1941707) (lf 1941707)) (node (lf 3424597) (lf 1044957168870948878) (lf 3424597) (lf 3424597)))) (node (node (node (lf 139269) (lf 136348502523909) (lf 104463671476246) (lf 139269)) (node (lf 62125695688749) (lf 112155286683692) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 8486529194683838267446) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 936839988602601510) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 136348368306222) (lf 999907979665391648) (lf 9731956877)) (node (lf 16711622825) (lf 1026940568519524396) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 1026940568519524430) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121530463204868280) (lf 16846143708) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 745499) (lf 1116992772072472630) (lf 999903583229427768) (lf 745499)) (node (lf 1035945575395639430) (lf 136347495596078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 9371981937213971415130) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506479) (lf 6789122473134578204686) (lf 3506479) (lf 3506479))) (node (node (lf 125355601207428) (lf 136348502523988) (lf 15571075176) (lf 125355601207428)) (node (lf 12322920481182758551566) (lf 1080981565829988404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194605) (lf 1022401787874983958) (lf 7584194605) (lf 7584194605)) (node (lf 3440987) (lf 990882087907393556) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646725) (lf 8926167084) (lf 127553416003606) (lf 1646725)) (node (lf 31339638579221) (lf 123151745187884) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 1144026463994495052) (lf 53332287348809) (lf 53332287348809)) (node (lf 958517) (lf 16845766704) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 5637570567) (lf 96768029491236) (lf 10403094675)) (node (lf 69823216672815) (lf 1117024657037197356) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 1144050653250650190) (lf 123710025179297) (lf 123710025179297)) (node (lf 140203773386943) (lf 999881590043754508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319053) (lf 1035940073541779532) (lf 127555697705016) (lf 1319053)) (node (lf 14027399365) (lf 1117015860944044078) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659625) (lf 9372026979807314968678) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277113) (lf 91268994875406) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 1117010364392734806) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 1117018059967332404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 1022413882771505178) (lf 8523735143) (lf 8523735143)) (node (lf 3424615) (lf 107762072190996) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 999913476418306068) (lf 90119)) (node (lf 3288670245) (lf 1026940570868416602) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353741) (lf 1117024657037197364) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 124809469181978) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646745) (lf 123154362794028) (lf 990879889286758426) (lf 1646745)) (node (lf 93091568007182266614972436) (lf 139646432870444) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769417) (lf 1035940071327039564) (lf 66526963769417) (lf 66526963769417)) (node (lf 16645005540) (lf 936849884207251512) (lf 16645005540) (lf 16645005540))) (node (node (lf 14161207443) (lf 119855827861556) (lf 990900780679086116) (lf 14161207443)) (node (lf 1564857) (lf 5234917422) (lf 1564857) (lf 1564857)) (node (lf 123709622460577) (lf 1144031961552699476) (lf 123709622460577) (lf 123709622460577)) (node (lf 9408965512754617893054) (lf 87970325725196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1810573) (lf 1117004866700378188) (lf 108864402407486) (lf 1810573)) (node (lf 15638143177) (lf 1080990361923141678) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 1022407284762116108) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 8560081961807954444302) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3539315) (lf 6493974572352735019030) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1035953267547095140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 1026920777310126134) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 1022435873407041568) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7453250302387237781643) (lf 112159246352430) (lf 118757591285786) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 1008918473160097836) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150593986187843141784) (lf 8855446073854818779212) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 15235268670) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 139646903238708) (lf 8560118003799113007142) (lf 819738705199775878)) (node (lf 8338874188302428700867) (lf 1080963973643681838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1117019159478976596) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 14765096972) (lf 3162383) (lf 3162383))) (node (node (lf 6509830169) (lf 126452763508814) (lf 990906280384790596) (lf 6509830169)) (node (lf 59928551661581) (lf 1144014369366392884) (lf 59928551661581) (lf 59928551661581)) (node (lf 892971) (lf 1022408384407977998) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 990900779202691086) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 3359103) (lf 7010555464011580047382) (lf 122887)) (node (lf 26941189349391) (lf 1144040758250029158) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106488855) (lf 9150548930943806783542) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 1022435873675477028) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 123154362794030) (lf 990893083829141536) (lf 1187857)) (node (lf 66524279136281) (lf 126450682986540) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224362949183415074970) (lf 126450682986574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905775456441) (lf 13959454800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893333) (lf 1008906381149601846) (lf 104465416306736) (lf 10268893333)) (node (lf 56630151028807) (lf 125351037091886) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 9372026971011221946454) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 999881590177972238) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 123154362794068) (lf 999917878491414608) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 139646433083444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 1022413882368851988) (lf 1958059) (lf 1958059)) (node (lf 3424599) (lf 82473304375316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 335889) (lf 3490021383) (lf 999907978994302998) (lf 335889)) (node (lf 11216124826914660876304) (lf 123151745138732) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 9150620988537844842550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 1044959919260631078) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 139647037456430) (lf 990910676015448096) (lf 11879456909)) (node (lf 172627486654490) (lf 1035951066443415596) (lf 172627486654490) (lf 172627486654490)) (node (lf 139652943790294) (lf 1026943867054456910) (lf 139652943790294) (lf 139652943790294)) (node (lf 3113076) (lf 2056414) (lf 3113076) (lf 3113076))) (node (node (lf 10805797005) (lf 112159246368844) (lf 999907981276004408) (lf 10805797005)) (node (lf 7047028807) (lf 1117010363385823278) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 8855464099248444571744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 990879888481452046) (lf 3375413) (lf 3375413))) (node (node (lf 88858040197222780681601030) (lf 981902372551442437) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434573) (lf 1035947767908483124) (lf 62127843434573) (lf 62127843434573)) (node (lf 892973) (lf 1022425977131155478) (lf 892973) (lf 892973)) (node (lf 3375457) (lf 990888684977258516) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 14765162516) (lf 548875)) (node (lf 7046832169) (lf 1117012562409111557) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353681) (lf 918834385179476022) (lf 132506252353681) (lf 132506252353681)) (node (lf 139654084813030) (lf 1022407286104293408) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1006739467) (lf 126452897726508) (lf 7010555466210603302938) (lf 1006739467)) (node (lf 34638441930791) (lf 963870381587218476) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297449857048) (lf 8043744298613848326220) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 124809335210040) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 125353251864628) (lf 114360215797796) (lf 10182836929063844724740)) (node (lf 12819308705) (lf 125351036878894) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976714698912) (lf 1117012562409111636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795))) (node (node (lf 4228128795) (lf 5637783557) (lf 999917877283455038) (lf 4228128795)) (node (lf 5302214723) (lf 1144046255204073518) (lf 5302214723) (lf 5302214723)) (node (lf 136904835899561) (lf 124809334849548) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 7305766415188206534670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7969714098252183502870) (lf 1597587)) (node (lf 3154468899) (lf 1080989262411497479) (lf 3154468899) (lf 3154468899)) (node (lf 14698569875) (lf 1144014369366589494) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 1044959918857977888) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797121270329483268) (lf 5637521413) (lf 127553684439066) (lf 9887797121270329483268)) (node (lf 105015642742935) (lf 5637783596) (lf 105015642742935) (lf 105015642742935)) (node (lf 190221619183642) (lf 9150611993433217990732) (lf 190221619183642) (lf 190221619183642)) (node (lf 16577781943) (lf 15235317828) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 100060793061381) (lf 107763280150566) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 112155823800366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1144050653250650196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 7674512145478718750734) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 131950455947342) (lf 14765555780) (lf 15100813465)) (node (lf 12249124497688531337228) (lf 981896874993221684) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811083) (lf 1022425976594284558) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 999913476015652878) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 3473791) (lf 990893083158052886) (lf 1171591)) (node (lf 34637770711055) (lf 1144046255673950320) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419007622332438) (lf 8855419040162426601526) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 15235055652) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 126452763508782) (lf 7674701306558673305632) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 1008923970718318636) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853197) (lf 981902372551442510) (lf 14832853197) (lf 14832853197)) (node (lf 136905641107641) (lf 124809335472216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393365) (lf 1035927978779656246) (lf 118759067680816) (lf 12416393365)) (node (lf 98531217785703672605851654) (lf 139646433083438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 8855446081551400173658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 7010456380421731205134) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 125353386082388) (lf 14899871824) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 125351037141044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 1022431474555158548) (lf 2056363) (lf 2056363)) (node (lf 3211609) (lf 6789122476433113088020) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187975) (lf 100059182366727) (lf 8560226081394077073430) (lf 1187975)) (node (lf 1466419) (lf 139646432821292) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9372062982216054931510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 936845486160740400) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 100064618266676) (lf 1044957170078908448) (lf 14027202705)) (node (lf 4228309039) (lf 1035953265466703916) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769312) (lf 1035953265466703950) (lf 193520556769312) (lf 193520556769312)) (node (lf 2089087) (lf 7674485122781442850828) (lf 2089087) (lf 2089087))) (node (node (lf 1269909) (lf 981896877879017548) (lf 114361557975096) (lf 1269909)) (node (lf 5973352521) (lf 1035947767908483118) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 990882087504740366) (lf 3408183) (lf 3408183))) (node (node (lf 127005875314855) (lf 1026938369496236039) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 1026943867054456884) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 124809469149206) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 101165002326036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 6493947550754970746902) (lf 1138821)) (node (lf 12416524455) (lf 1026943869269082208) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898653840) (lf 8412634131997808754742) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129454063665) (lf 1130500274231050272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 139646903238700) (lf 990896381961420826) (lf 10403029131)) (node (lf 34638307581975) (lf 1035927976698888236) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 9371909871923351961676) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 15235219512) (lf 8523800631) (lf 8523800631))) (node (node (lf 83572884127876) (lf 126452897726516) (lf 14765293604) (lf 83572884127876)) (node (lf 1450145) (lf 139646432870446) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 1080987063388209236) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 7674701295563557027852) (lf 3211529) (lf 3211529))) (node (node (lf 1812127759) (lf 119852807864325) (lf 1044957172092174398) (lf 1812127759)) (node (lf 14698520779) (lf 100061195714612) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063144) (lf 16845471756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 999903580410855438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3219847) (lf 999889287296352278) (lf 172037)) (node (lf 11476942986) (lf 1144039658134208517) (lf 11476942986) (lf 11476942986)) (node (lf 48933972254741) (lf 1080963973643927606) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 1022413883442593828) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1171471) (lf 117653515911173) (lf 6789149504627947126816) (lf 1171471)) (node (lf 9076653869361651925158) (lf 126450682937388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350227) (lf 9371981929517390020684) (lf 122610379350227) (lf 122610379350227)) (node (lf 66527500640313) (lf 124809469542470) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 100064484294710) (lf 14765309990) (lf 3825410071)) (node (lf 125907840344261) (lf 1026932871938015278) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 9371927891819419615318) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 81373390077966) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 139646433083397) (lf 990910678565584966) (lf 15100813465)) (node (lf 121510062301381) (lf 1117004865827602484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 124809469083662) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 118756785979406) (lf 3342673) (lf 3342673)))) (node (node (node (lf 139271) (lf 100064618266629) (lf 990896381692985366) (lf 139271)) (node (lf 91277957943849737030778894) (lf 1144050653250650119) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653084887) (lf 8486511180285328752694) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 1022421580158320678) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 131948911902727) (lf 104464342564896) (lf 3288604689)) (node (lf 16711622839) (lf 1117010363385823276) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 1117010363385823310) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521802424) (lf 15235481688) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139161) (lf 1080963973643681799) (lf 127555160834096) (lf 14564139161)) (node (lf 1035937878814244998) (lf 125351037141038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 9371972930014716657754) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 999883789201260558) (lf 3408175) (lf 3408175))) (node (node (lf 1026913085091496068) (lf 136347495596037) (lf 127557845188696) (lf 1026913085091496068)) (node (lf 43435743043599) (lf 139646433132596) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194661) (lf 1044959918052671508) (lf 7584194661) (lf 7584194661)) (node (lf 3342681) (lf 87970862596116) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187973) (lf 5234851845) (lf 14765178902) (lf 1187973)) (node (lf 12282388643) (lf 5637570604) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1035940071326990412) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131061) (lf 138003608895536) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 9060335668) (lf 91270471270436) (lf 1812111379)) (node (lf 8523341871) (lf 1080990361923141676) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 1144040757645852750) (lf 123710025212113) (lf 123710025212113)) (node (lf 210015244632126) (lf 7231790286609372577804) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1810587) (lf 1026932871938015239) (lf 1044956072177893432) (lf 1810587)) (node (lf 14027399367) (lf 1026943867054456878) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487591464) (lf 9372026978707803340900) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178809) (lf 7674593210272011567118) (lf 3178809) (lf 3178809))) (node (node (lf 8486322021408760414342) (lf 1080981567239487574) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395921) (lf 1144037459110920244) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 16845553686) (lf 8523751535) (lf 8523751535)) (node (lf 3506533) (lf 8560145015501272629268) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 990876590483390486) (lf 1138823)) (node (lf 15637749925) (lf 1080987064931844192) (lf 15637749925) (lf 15637749925)) (node (lf 5839167571) (lf 9371864823832450269238) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1130511269347491872) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 100059182383109) (lf 107762474844186) (lf 11476787339)) (node (lf 101717107957911) (lf 112155421147180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570696) (lf 8855419052257054507084) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114800375) (lf 138003474792510) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838921751) (lf 136347495333893) (lf 990888686185218086) (lf 5838921751)) (node (lf 13356277955) (lf 981884780365135918) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1080989262411497556) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 999907978323214348) (lf 3326217) (lf 3326217))) (node (node (lf 1288063580436119574) (lf 123154362794062) (lf 990900782826569796) (lf 1288063580436119574)) (node (lf 981896882577490058) (lf 1026920777309929524) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9150666052578913616040) (lf 1022401787338113038) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 990899679691046926) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 3441021) (lf 990883187553255446) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 1080990363466727526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308434414017740820) (lf 8265105215404137693238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 1022424878559035428) (lf 958515) (lf 958515))) (node (node (lf 79174434898054) (lf 119852807602183) (lf 990888685782564896) (lf 79174434898054)) (node (lf 9076653868811560468630) (lf 117653516222508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 117653516222542) (lf 122610245001371) (lf 122610245001371)) (node (lf 113643491687329514818043960) (lf 1022435876628267088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893717) (lf 981884780365135877) (lf 8560118009296671146032) (lf 5972893717)) (node (lf 1026932878448541828) (lf 1144026463994478638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 8486529212276024311894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 7010438366023221690382) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 117656804573268) (lf 14765572166) (lf 11208532131)) (node (lf 121510062301325) (lf 119852807864372) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 16845488142) (lf 1941675) (lf 1941675)) (node (lf 3473749) (lf 14899331086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 204805) (lf 139647037456389) (lf 990899680227917846) (lf 204805)) (node (lf 62125695688745) (lf 5234868268) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 8855464076158700388406) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 1022431475763118118) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 136347495284743) (lf 108862389141536) (lf 10805715087)) (node (lf 16711622809) (lf 1035947767908483116) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373654) (lf 1035947767908483150) (lf 123160269373654) (lf 123160269373654)) (node (lf 2089211) (lf 1802339) (lf 2089211) (lf 2089211))) (node (node (lf 14698111123) (lf 1144014369366392837) (lf 8560145035292481929272) (lf 14698111123)) (node (lf 1646665) (lf 139646433132590) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 9150666044325327929434) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522863) (lf 7010483402019495477262) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 139646433132549) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758518798) (lf 1117010363385823284) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 893029) (lf 1022405086409916438) (lf 893029) (lf 893029)) (node (lf 3473755) (lf 7305658332095684329492) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253521) (lf 9060384812) (lf 6493974574551758274586) (lf 1253521)) (node (lf 31339638464533) (lf 125351036878892) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 963882476215369804) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852564565) (lf 1022421581366280248) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 9060384820) (lf 990893084097576996) (lf 12013707411)) (node (lf 8523341879) (lf 1144046255204073516) (lf 8523341879) (lf 8523341879)) (node (lf 123710025113761) (lf 981902372551442516) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555360443678942) (lf 82472767504396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832377997) (lf 1080976069681348684) (lf 990899682912272446) (lf 14832377997)) (node (lf 14564270277) (lf 1144037459110920238) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 9372063008604333998182) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 7305703364793423233038) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 1144031961552699397) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 1144039658134208564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 1022425977399590938) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 990900779605344276) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p32395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf436b86e10dbe4d149a5c49d269312649a353458dbe4cdc3288659267a1b542c9859126721b8451d8a390dae170c9a2932f0c66102c2698ee2a68f137477353458dbe28ec51c85c3093a4ce4997840f0c653a863dc843a942f199432c8309142e127424c814d1aca2ddc69c82b91a261a4c17b841f18aa19ec74fc275246d285e1358e9f142e28640454e9f9d420bdc74f4ea1919a232c9974e9f9d4213d474f533da67a1b442c89337060e0c4c16b8ea91dc6170c31981851db2376c9a286df1a460bcc61a5345886e3ac402183b706814d0e38d811110261cba93cc06b24f21f4a99fd33f0e314d063e8933f90521eca99ec5c326770c4c3175339947228ec04553378cb2170c32885870c5e4cd618986d4a667038c0455331861218ca997c26b04d2022a996c22d05cd4cae09b814508954ca68f5867b24814c9e173878b09694c96213832506a94c8e15f82b70206052c094532184ea057490d84af0f171e2c3c787e2a63f1b7c353860d0e01490e1799242a5ef1a7497b531d90621f1a98dc5f907ce16d497383d8a6331fbc3d7531782ae088498ac0ef01154c4e3c7878aa3ff47fc54253118ee64c3e40d87fea3ff17548ff884910724b64372530d89ae13028ffc22d0f02211c9868c0b05f247fc171529385e64a4a986c22d0b7616dc9858ba50d560c0c380530b84ea0bc41715309908e1e04983c6f30c8a0b8a982c849108e1bc2981c2f924054c069168838a5ff057425852fd907a1fa23d3c83910921e9a94cc51925314bee34985fd0de14be62e48667098d4bde08f829ca5eb0d2c2a752f381c2030295ec3810115202e3ed880b25794bc60c68252a5df079412b52ed87c6159431652eba4f201aa974c7410ef720a43bd52e7901620f43d452e58faa1dfe3f2877ea5c7108c22547138bee1c4a970c5f70de1203640685b4a5bf182c37f52dd8d521bfa96dc34b23814b6633d8bd48e171c2c41d52af87ce1872950c38d0bca4a82954d2af0ba51c4e3f6871325514b2e96587c68e271f6437887130c72491a96bc8490fb14aa625884af0b564aa296ac6030ded4b4e3058704a5a302ec7cb52438d2e1bd23f6c84710961c4c38588390fb6490a387c70f0fd94b3e05d8fb8a59b040c09752c388ea112a251c5e725861bc224fc49f010e128a237c5e50dc511a6237865d08d14b2e418884c8dc71b8c964c75f258f1a4c2fe86f28aa714642a952c58bca1bb633d86eca5871d7c37452c18432084c29f52bf8a4214940fa52bd895a191c2da48098e2620242da52bb8dd64ae62da88391092202295bc2190c5d1f8638787e0a56b1794959d2b30dc620e438987d9108e487a959c3910c0618e431e86f1082e12b2958c83d0fb54abe1cc839500654ab63788417882e1f6a955d29b10994aa632186f0a54f148c2928032a54b1a5437852a390821e9640d87a4902b186c41d883d10294a86425870b0fb6211c38988390dc618f4256529f8bde174a3afd283108d1c3628c87830f0e1c2c38687570ff6203412b855307ae16d2388c7110ebd4a763ac929b90621ff28f7d1ef0b694a661a58552a52f1ffc40d87c8a52b16d43ef881b10194a4e13a82e2a52308c413a82eaa51f0534093528d883e1122945c3e30c314a262119287872212d2942c7d92507212441c475b90361d6a940c23105ee095c37c875b1036213a93fc0c50186009c03f8128a4fb03ec08b527b859e01ac3be927990261c6a93bc2790cda041c15c5275863e0d5a0ebc0410426075a939c427098503fe08080ff0cd949c61bb8414a4df114422b866ca4bb155c1bd925ca4db14842ac85d283af06fc0eb526980aa49a2935c5ef0bda1662934c32306a9499e0e28236a4cb47841ad837506ee0f1a92ec05324b9498e02982170115498625f85d2a4bf0e5c2e9525d83ee00c41ac525b86ee106292cc05506f6022a92bd0f30c2e439292ac5210dbe1a9c33652538426014c0df81f6a4a3014c10a81f88003003c003800100d60d3438a8799906a1e62927c4030115068e17581a3249b1e0c41e8738a497491425882e50fb218fc924c713248f20e437552458f021e24389870f10721f84921c4af096218f4920c5a50dd548fe17a80bb034148f616e82df011548ee34b82ff0df148e61c2808aa46f48d437588390e261e0440e82e30b62193291ac5a30b4e19341719233904220c43c2523180fe1282917c41f08ea1122916c8490f0148ae13a869705d648a690386f2882f1c2c42544118822020c20b51fb8a2e1a042f191faa44f11d427652258a3e14f2911c6b10cd948863708397098d487e30183910de2190c256521d86fe1b4a90dc15d05d5486608f819ea42f19f490ac5e70dc948366be82f91afa4834909c8390e261e0442392118dea1bdc322920f8b5a0b8a906d20d0cfa3002906c6e50bce2bda901d2030e2620e48fb87830e16482e42592098dea1bdc31c85a10dc947de172863f23ed481e4259205907a1e0a901c781108e480617291ff8c8a1bd28fec27305c547ee0e7852ea3f30f9427651f785ce169c37251f58fb21f6c389870b1072212c8f9c6e30b421bc28f8c15d046212bc32582eaa3df20f440551ed84ea0ba28f5c421095947a618f83750d0a0cf28f3c15d05cd47964248846a3c71c3c42851e186460d728efc6ab0e0d165e1c5834b07b116562ca80890b2d) (ReplayFast.packedGroup 6 0x1c6e8b98479186d1c6663285490e321c6c1ad914a8e37159436d847318ca15246228699164e180412282490e3631b49c6884d10621f1c224841f186d1d860c582ea8e371b6c2398c450dbe1a7c37f86d50d0a317c2508c370bbe135c20f8c2b189e11241c8880b0f891c66593856518d6478c1248ba326f62a622b6cc650ada311410780c70a92092c12493a727561c640a0811b20691c664ab895300d61c6438d882910261d843be93a8a757037c1ad8faaa753099c9bd82c88f0320e4424878123f94e9e1ad9168a74b456412b53a3831a3e2205fc0bf2743027c05085d2a3c712948f1483b907a20ec372539fa11a42e40c68f7ca73b3f040c690aea73707942b5913aa3c7455c8a786b72281172e1ac8523064a19b2053c66d021a172c05347cf827e00ec3e740a78b92029c95347af8826135c1cf46f98c060f7437c91e30f5d4e66071939486470c8c1ab53978ca6196c3695395814203029c9c6850b0e1b4a9c8c5e3039e08f29c7c05508d14e3630086930df14e2e1c583e507b94e2689c824b1f7d0b6e7cd824b22590b6616d82d8a25f44bc8d9453d8d0a487429e46dd8d4611ac32a86d68db71b6c32786dca70f1b343658158a70b144c732c49b1cc94e0e0a6814b0dad0b6616c808aa16742cc7ea827f21914336039802303b13cce8038f3307aa4002841d0cd1ebe0f54867502d80a2014c15f4f619ec240b40cb9082a6ff421c81881971ecd4de617b82ef12c14dde43682ef10c14db628c86010d364de2036c6510086220c036936726da227448789270bbe4dd633c937184624dca9b6c65100da4d9c02188830cfa4dc42f3936d119628e4115937385ee4dfa9b6c65100da4dc40e7936726e6239417c936ca6e70bd402081cf22094dc69b88860a5fb4bf441d537185ea4dc2036c043110601b400d807b05da4dd414581f326c24dcc44e890f122a177c118827505c6079434d86010e1a23d29b9c06d00f6006c9ba828b03e64d84176804311064dcc2f393771196289c11591fd03ca1a6c300870d13454dde9ba937304e20bb49bb538185da49248fe537983ca15429b1c1e526c54dd6176804311064dd42f39379113a243c475822b0cf20c0c493937f8c0a4a0a9bec13d24f54de6176804311064de4465937ba3fa1e044248839242d4de6176827326ef08b417187811092491a9bac86526e70bb49b8c67d0086220c430888923fa177c924536f8caa114c36b536d80824412923c6790bbe491a9b5c67926d3177c37253618a424d829b3c69f1d951d4640d8750a6cb0e448f551fd846247f29b1c11f069640f29b0c57f0d42285a9afc57f0c1218ba984c423095d4a0e372928326114d6e40d87aca49349243c047cf886e1f3a897d12f0a9246929a5c2f505c54cfe11882ef05c54cf60c083ce8feb08b4949476d85061fd440d876ca66b1fcc418874ea2b31d6c3c34ff19fe209fc8ac5233a46619323aac8490ea93b660ff8e669d273a4c0354ecb8c161c02728c8490f020b8a50bc6090abd1f663ec88490fce13b24b7c6a309261b4a478c2d70d4a1b52441c51f11051ff63fe88310f55220e34285870a7919463289335142e1b7c478862b110625bc44b48838bbe1b844b788792566220a4b7c03d008225ba4e1c81b0fe925be73e8e510476365a478c651007a010c99a857f0aca285c28b86e10dbe17341e585df0cf223c443e896b13c227444e1822d0bfa0e3495d48f18cf21b8436f8ebd131625ec4b788a50d26108417b923704e623c275ec6790bbe3a6628b832d0a561fcc418883f0dd539ae2fe854e9b7320a438c806a8ccb4cfc03546598fe620c441f4651942e4cd46dc86650b8618cc99e86e10dbe1964328826b265e48f49a586d681d74d1407586d68e6720d43994e65893a022a075c15301d519962ef804f00aa19943688e651d3239aa40fc83d103e193274ccecb1d7a0f546df4e6b8cc6014402a865908da265476c84471d7939960288df68ccb014c02886e10dbe199432c82bb1cca37dc73582931d3139ae0298e6a9ccb250c49992b312c936e699a933d1cca19643288db90dae18ac9ad923ca6874d0c035535b9db239f4331865900a2013c02980551bee36fc7358ebd08da092c22388ba8f9f4d2408887cf0e5720dc395534986d6123a749c7210e2d39de3a081aa9b7336e4732c40f1dce1b8436f84e29b731b443158593269213ec9ab80511be2013c6dc8e6500a21964332805305763a4c9ad8e76a6bb0a4c4514e6580a639929a4d349009e014c02886590cca0aec74c8e7d1bee36fc735935b8526092c45153498dc21b7c9a4808aa6b31dec3b05357893a4d56207808aa6a703b418d47838ede20f43c182e2901720f4405477190621dc29a7c681104320c4410864c8ed320f43b447d190521f42393c8350e4d4d3634985fd08da0d0c37c92ab0a9d4d1e9878786a52f1a6422492970a9d1c8641b8720a68b0554075c0eb01154cd62e1862f0ca2196499a533d8cb2170c32885910c5a4cde1c186d2942f285c71981811dc5285e3288659267a1b5c99b85c3268a4d1c9a68633269e285a9a8c34b1349285e32c86510dae1b542c985910afe285a9a7c6510cb21b542c886d709d23b8c77384a102ee1164706818b1bed4d3637086df1dc614042718ee6a68f194432c933d0dae127424c86e10dbe4d1a9a2c6590ca2)) (q (ReplayFast.packedGroup 6 0x31643548b270dfe473c2db85c5185602ec1f28fbf1836030c06e83cb24ea12a49d353c998b20784635867118ca1a34423856d0a32136c6158c4f174630dc254848308424d948b987dd0f7a208413e843aa78f17542f786eb183621049ad938aa7573dac0c98f4883c315b442393b918b22c9c0f08c370cf6317c2ef86eb10724b5c2a686a90e064e045d1454d89b64eaa0f0cc370cf61acc3548b2718ca25644aa851f0d0a1b5436b858f011607e40f080e10a9a4e267df80bb1855153636f851909b611549378c2b189e09bc05d842126ca3eac7be87dd0a9a20820f0c0c712a6255c9e39155227245ec8e7938903c230ac06f83eb21e2069c93d53c788e619ec36f86010a32254c4ab84db24de30ac627826f017610849b283910fbe1f7496b935b0f7a20843f383e10876153427783470276448c894820d24f54f1610d81dca787088c2cc53c1872212b29dfc439277b1ef43ee53bba5ae47aa9dcc6a909b2124c9d386dd06ae4ede0178126a76b1f848f553b38206049a9d8c6710dc94ebe33a84830d714eb626a93ab98564d9462753a98e3a1d9413353a788d2119c2158126a733179c54c536f89aa109c26053578d0a16623ffc32d0a5515b62b68c65164e25643ff835b18563dfc05d80e11f551ffe3ff8c44a64711fc35c532184620baa98dc54125eb086c0ea529781c2030a948c22b101915b64ac856ca50344d42a491baa4ff45ec35b91d4a4cb0c7c1ac522b8236047400a8714a3e311e435c4e6b871a47aa386c6070e1921261c5931a907b0bd48f84837845a478a05fc04f017d20d628c9296906310349ab482f85e24c82414d02d264514f628f853c904f1a6497a48258c0a4a02411c05524c9206e179922a8b2f17fc2cb48198cba4dba409c5191cd5203e028927e8ff30bbc948452b8a2e14aa087c037021d153e28c854e83a700e40e941d180720742198c03b06610cbe01d832e815700d405540ad806a02b2057c035015d04860248120822700dc08940bd808e02f20f4c04b03d1079e02581e6822b00dc08a41eb809607aa088c03702210d3e026834e86a301341a8434d809a0d322a8c5190aa11d3641e874c8f7720f43dd47ef9092203a3e1c8490ff11ed642487c28f2b204c3ca476390261d8a3cec8130f691e4e409879c8f1f20a43c9472d90521cb23bac78f0ee91d4e3c787528e7b1e3c39e47cb8fde1f2a3e0c7ef0f811cee3f7873a901b206c4064807903620623f9c831105d1dae418876a8f7b20c43de479790621fca3c6c78d0f2d1f5e3c687d68f6f1e343db47a18f1a1e823f2c7e5100d1d963f287648e931f943a447458fca1d123c8c8370f21005641a80148e8f20d43a3464d904e193240ec8250c992046411864c901f207432645b5902216d238fc80f0b6901ae38f806a8e3b1c7403547178e2e01aa38ac71500d54e5642986f28fb70be40ae82e50c960b9c2d986450b5a1bcc425883d0fb612d2296c5170a5914be28b852e864701541915367809e4e52947c051251d4c9636f93669d971b7c76552f3809e4bca50bc521142d4c3602a9324a5a71b7c96952df8dbe4b7a96ec6df25b94b0628f92c0a4fb00fc93e527580aa49d2966c05125994be630192a4a4e71b8493952bf8146499a92ec21924b907ce02981f283eb014c0fa41f780a607da0fdc05303f50d6602a835886bb01541ae435780aa0d5a1aac05506a90d6e02a835aa3c301548f047038dbe1c0a380c6df0e011c1636f87048dff1b7c37f47078dbe1c1a8efc6df23bd07e602981f8898b1b8426244c38dc2130a264c6e10991130637084c0898f1b8426341c98a4a0722193c523064d031602780c48ac714842b1412980a204a2095c051025504be028812e825b014409640c3809e030a060c04f018102d601e80b4822f00fc08b412780a2049a29fc51f0a7d150e28f85428ac314842b0455f8a42157a2aec5210ab9075602081d483bb01040ee41d9808207620edc04103b50cee021833a8673010c19c433f80860cfa19ec04306790d0602183408a83147c2a045458a3e15128f4c04f2731433602090cc910717ac44151138dc24be2790c053257d1c2602191e88adb04b46328c45164e1c242dd85bd108e3c842b2911318d60d6c6158f7f069602048a581f90ada44c2889cc450d32180461580bb06961eb2790cb27188a3194889835b18563dfc05d834b0102452c7d5859901ba14cc7908a990476442a973d2e70b69478e0ae924523cd211e632871b964e31b438d8847109220e49d047ff869630aa384c7ff0e111eb634f8c450db61b542398655186e128420f84490f92206c3d683e107160e4460d8c4f09964c323ffc60f164e3114632835b18563dfc1a58081229647040fc86fd226209248c3470998ca1c248f18c45164e31b418085190d324b1c427881b0ffe180497a8c2aa7432a6490b8ba2a3c71b7c5938c4518ca0d6c61580bb06963eac75d93a10189444e6228c6506b630ac1a591c28e370c049c647198bca306a384c7190e36444c89181f901021c22889c6b3188a255c4a9812d041e3dfc04080c703f244cc894904306e2046c93d4f7f964e3114632835b1856030c405c0bb0f8f0d2c7d54709964e3114632835b1856030c05d834b1efd005638480148e371c646228c6b094a255438d86b7226a494c0fd9113005a045c5d1827f2019) (ReplayFast.packedGroup 6 0x316426d8c4508fe127c3fb53818cde1a145d18c5f0bbe4e04593481d8a9a06f49ec881ca84b0c7c1aa5419a7ae4fb61f293cda79a210a40ecc6b0ce2135c62c84db188a11fc3478c37093e107c8e98ed5097212dc853925504de208440e87eb0f9613bc0c5844aa7b3153426b84db27b14fa6372930105c94f660de93ed18be1a9c6228c590cf2177c9f48c3708ea107c375883f10861ef4387843909de0cb460d93d9099e01fc9c19077018606447dd53e98d4e160c9f453ed8d4e15ec9f693e9a84a1b4a2a6c54d037a313c615839127d2311427386a70c1a509c33783910d0a30dca0c8c5e8a9b06f49f484e70c1a1a9c6278c4518560e442a6942798d6500c61b541b8f962072a01c6710d1e500c23c91eb06861f74a0d855ca84b18343538379070e1572a11c60d0d4e158c2ae82190b3d15360de93e909ce1a9c627854d1856502c9f68c5f283a30daa10c15d0969507e0d98512a83b0e4433f94198bbe1be48f5540b8936160c36953ed8c1a1a9c2bd86d50aba157c10b8355006207ca9f4c54d185613646368c4f0c064fa49efc2f90ded4f1e0c5905c8adb049c01380c48a9b06f462c84e309be1a9c306854d01060d4c2ae8583070e15b4635479ba1ca437c1ea8f6a8adb30ac59380c301763edc2418c368a9b30ac6278c5909c6137c0de854d0886183435386df07222c9c30380bb27be1e6c3d483e1068615b42ae479b9efe30da2b6cc2b164e02ec3038c6b0ce2313c0de85470a42158c10c81f30b3e00c401481c50a4e4f1c29a80c50ba63e8c61b8fab073e15b41b1831d06a20e843cd879106614f7e6158b270176181c0de93ed0aba4f7c2b153ed87220d0c1f087a925624bfa9efcc2b164e02ec3038c6b0ce206f4290821903e6167c0188029038a06fc9e380c50a8a174c7dd83b50671200610c81f28a9b313c1c893ed037a20043378685186e317c9ef854c90031a9c369857b18be177c33c88010dd54fb60de860d0d4e1b7c29084550aba158c365858524de4e660e381f298cb10dc808471b836a14420f0c32f0f1a01aa0dec71b037a50640f08c2b18ca30da9c4c8270d721f0c4154c6598ca31141a58c6b18b21a349cc941c83c330dca0c8c6b0ce231640f08c6d27da31920f0c48318ca1a340f080890106502c2a682c10fba4e24a0dc7f30aca1ae2a0ccc6518b2506c622869903c230ac272834b0d3e506461b941d88ea19ec20f84490dd61c2c3e2541b83c231943518c370cf65064375883925ae47942a692fb18d950662ea85df18be14f62c6853ca82f06d428943378bde0cdc912541585f209cc379881f1095504e3f0881ca77f0cb49df54118e1620b2a07c0bb1f51503608193cb8296049a0f0c1e10e354eb660d8c59185610441f291ce8e3730ac59393cb017601fc0618fbe83c307840decc65275a311438d84d7189e06f461553ad98ca13649d68c6ca81308942cc41e198ca078438d5329a42e2a620f0d4092652502462281e118ca30ac1ad834b185625644aa82df247a2c9c09680bb20d63eac06f93f921be062c850540b890619d42a686bd0fe61f72a04c4db280f313c9d0cc2b07224e84400c83925ae4bfa0dec95312ae06f461b447b8722108c3fd880125624c643e584b507c2065c22741bd869617fc1c884230d32146433d91eb0fbe1f749ad930f263a20841f083d9104e154c22480bb01720dc410281bd08f61c743a481e6a80b4ac48f55403884611e48f5940188924c743ee53ff8eca1c729fec2051b714fee37c84b0a7f3027406253f790761ea29fac71d0eca09923ffc5e10ffd4efe9df8e6aa4ff49fc8ee53f3a0ba111c8c853e990964ac49f453f189a2144a9f7c2f90de54ca66228c5918d611fc6328c2b06b60d2c24f91ba9eff4ac4385932883c34fbc0f0807f12b23dfa9f7c1e1010a01fc9ab8c6b0b3a4e229f6d2fb10964fae38586750dcd4e269f58b2701864e229f5cc2b18ca2c9c0fc80c301763df47c68fc10a921adc7d584551f6d4d5e351808509321b6c9ab86d68e33132c38c86eaa7d30e448f58c36a75b4bec42592b1275a30da9f3c09d25e54f9604e80c0a7c71a7c37f53e188e61b6a9efc5df0df14f7642186eaa7b709cc17553d9988a316461b84a108ea1fde26791d28f8314ac21c87c10fed4f5e2f286eaa7ab19ec37353d3a50a1b9a2cbc3e50b2d1f1e33887ab8bca4e3437cd2850dd507863d581e107c62c9c6328c2b01761be463693b91f7e1364622835b0f8d4ee607180c28adb0e442b691ea8f571eac9dc81e0a7a3120c27653cf831a13c29dccc6b164e319420c8c2b0102038c05d81f90b3a3e347be8fc11f7e1adc2a48fb71f56115425347ab83c20f8c5938c6527721eac63686f918554ee635993b903c14f3638784eca77331641f18c65164e18044a98957083230ac04080c701da03bc07180bb03f23dac7c48f8d1efa069c124820d24f60d1c1ef8ba30f5248148fe538d8846211e1c684ac8df30c049c6884f26b61a4c30080bb0df20f7c1c4839107160d2c6278c1b188a135421387ad899613023d5c1e1164e31949dc8c2b188a1a6434f86df07c6180405d834b07be1eac94d854f0aca1b6c3d684fb0b8a1bfa2b6c7df26b60f720f0c56d108e4f2c26c81e0a7972c9c61580bb1f7e030c06280df004e02748788127279342b40c5907a83c30784423856d2792))) (q (q (ReplayFast.packedGroup 6 0x1cc2a78c14b042e0a9417054ef8c4a187c2e954cb870217b4a6554ed8bd6166aa75c5010c651cde3d08736a9d3013402490668ecb183438342638e3a1d94131478d89d64752392c32f0f1a1c92a73c59d010a129a8ebd28123ad53961df841aa9c703a420c54e186f60d6aa6fc5b70b8a0f32a6ed4dd090611fc55f54dd959611d456b533d8b8a16dc0be933ca9b7185c8ee54d98112020420c54d78ace0cc2a6ac6d10b39534e2ec8814a9a30d9c6dc43c18516047ca479072857b0ecc1e085d2856b0af432f82b4a99f009404554cda61e2042a65c531067552b606e94aca99314e419e54c7821219b2a62c0f50221530e28084a0a983110c25042a7854e0a7c33647458e8a1cc2a5fc1d50a7d02f604780bca97b14d419e4095812a037406054bb8cd2196c15d54b98c821924a5bc6f3296b481c17154b38436076240ac8150dd552c610e81d8a95f1a9415b52bd80864af2a56c095016952ae213846a9ad335a423a8d20a95319fc340867317a9529e91991fca94b1fbc41554a38cb214aaa50c0cd019642f2a4fc0d9019e3d6aa4ec36f1d89526e26784e0a9330a8c09654978846107c6885495a92a302c3418d2ea92b19d433b8bd6a927504437348138d264b1c9558812a923197c335846aa4cb0dd4932548f829204b2a46c0df01851cd6087872b0e69522e30286f2a913065c7af54878ed60a12a42c2712861520e1f28c92a90319c43735441883e5102a3fc67b242951f623a84eea8ab1784a2a547b8d161bd2a3cc47f08ea34aaa3bc5e50dd151d60818128a8e708aca16520990a2210c9045471823e0a6aa37c23123cd51b63459450a8d71f8c3f0931310a24802a34c1cf0d0214b2a33c3010de9480617c9200a8cb0c0430286f6a8c71a34410546184ee07d2a2fc2f50462486aa2ec15d05d1516e0e78282a86b1794a1a54598bbe179c5785457884212baa2ac32d0a5d514e1c8860707c11c460f292f68b6b02ec1c582570e2216d2a28c6eb0ebe1bd2a27c6ad0cd90476342811ca89b16bc256544b8f761f12653c5e5194d512634f8702a88f025401954458d42158aa21c6032475510608f943f88f2112aa1ec479087150ee34e86911a8950e634d869d1a8150de0a38126a86b179c55554338d364c460f2936d26220a62119c697046550c628c869b10411fb63f686f4a523181c94843c38786174aa17c22d261550b605d860704a541560c5818f20a950ae338867b1a5550a63f78838a84f09d497b541b81120214254538b8176181c9c5540ba836112aa03c11f0d3a4b0e20f92c2a7bf19c49eb53ad87220e3463c53a18846108468152e3823e1a749715381872202ec30383dca6d309d41725359a48a0b92995c14d02594ca62118231105d4b2e10b81f884cf4d6413352c180fe106a8fac149024d47ce3958716a0bf01fc2544c4f8bde0cf261bc22d04e60ba2615c397099e131a13ec7bd0fe6208421d827d0d79199633283fc8e331a2c338871892af027c06240b992ae02e49d08c4f183713348ec4233884208ca3d6c3970f590476350811c964f177c3764957a80e02e49d6881d899e4762402c66d0fef0c8419c47b58d4e183437f4719a3ea12b42d285ab03d908ce33d8f7f23ea12b442582328a9b063c27743e9a596112a1a4c7e90fce1c2c8f291f284ab479425682338b561bc2117c15d095d06f619685e10cfe107c21c87bf0f72270c3da852b089206862b283430ab904762bd881c817306f4615854d0fee31b405c8547023a316426a866f0a8e047462c8c4525f2212c385871910a21cec42687f3263a213c3ad86950caa193c301895312ae30dc20f83e918d611e435c86bd0892112c2b2821106860d241a2855d0ac217140ef84c7164e056c18080bb04ae068412a822f0466035c91543e9988a30dc20f86950cde1a145d18c5f0a2e505208ec11d186d07b69f786f0823b19bc301895312ae0474635868b0de2213442588510fe61c2c38786eb0bbe417a08ec66f0d0a317c2ef9380817315349ef8c2b0fee31b430181ed18d61a2c378884b0e1621343f9931d0f7a213c9ad81bd0ce202e49b48c5e817331ac26a8c45185630dc29386710a8e254c4ab8479083e1ae435e844908960d9c9958211069204742ba88050fca1cac3c8871d01724b0460d838b07d20f72960c52707420cc421e9329021d20762ae85610b6e4b0440e53df98561fdc63681ed18d606f462c86030d161bc4428870f109a1fcc2a393df12a6255c2938c3720bf19c424186b909de13b435e81a703520fac108871d0fca15d20f6c1ed037a1a8461587f718da1534370852109ca109c336905f27bd4fbe3af86e4a7bf317c33c85df0c064e06375883923ca4f7a82fc6a10af61b4c22a855d0ac216dc96093988977070c0ea41ed8fee31b42a684d5188a1a54615860327de153426a8c45186e107c33d81bd0d42502c3fb8c6d0d2a1b84290895912aa21343de931d2702317c28b882104de19b425b842d085e12ec986833d025e07b460d832d0872417c223919e83db1a84a0581b503da1b5c2898409247907b6350849d09f60f241e380b1016616dc019808b03da158a9c0c6a10af61b4c36a847305ba11241a1855d0ac216dc40ec1f3037e14fa3fbc54d09b6311426b8c59037a4c7c40e938118d611fc3378c2b28321fdc60d53d984e64fa23fbcc6b09ae) (ReplayFast.packedGroup 6 0xe1c25255dd86f60d52aedc31f06ea0ce2aecc37f0941575e06a83a50159575604880acaba7161c2f5862eaba353e409442b185560ac433655cf86f20d52ae6c0fb0251572e10f9258ab931aac38155c78706141c25354d1809a5342ae2c0190042022aae1c1c304f5570600b801f011553cea798114ab7f53e4ad948df8706237a04dc04d063a078204cc0990136174aadec4592b7153261c094c8ab77084cab15343806e4d0aadcc14d28e956de01e80e501150ece07483b3013602d2adac0f704fe043aad9c14d08b204a2ad8c04b0eff1c743bf82c883d31d240f4445f88be041c09455af82064a3aad6c35b06ba020c918c02b01811e4e0419230800b1e4c9758005069956ae20c84132b5317b41e7542586ea509291cc0ef2471569e0fa8029018156962238df2ab47027495355a19c0613ac700559f80a2014ca5d554188425502acec4eb1d15562e6e1813f1c4d34762b58d1c99671484659958b065a32e465ac567196932ce2b7856919660cb469255978a3e14845fc8bfd0ad62fea76cd5971db23932acdc14302763742accc51f0a4a52caac4d5891805565e10582051c69565606880d91b15564e1e2833e9ccf3b142758ed29ca7394c73c82011ccd394e10782051ca53b4676184eb1da156466e884eb1b9d563e3159408ab1b03dc3e7558b8a3e14846958d279a42159c69355898ace301aa58c51f0a4a52c2ac3d5871aca15bc6b655878ad215ac6b34e839d123a0c1d28d889c3b14a470e4de7809a01246f3558581ae4ea2ac1c65b0cce1484291835708d956067748ed70d6e3a5aabfce2b2afb3b042758eceaaf716cc25955798a3e149410f81d88f83178419687c0aaef3abc21b8ed6aaeb387421b8e26aae7147c291833caae31f9438e556f9dae3b242758e30aadb0edc1be833aaad70a4c6ef55698ace55967268dd704fe3a52ab0c37d067953c613f8e48a9cb147c290807500e6166299bc0e929c949e69ff8260a4cb03a4209525d8b2218b2929c65b0ca60e1499b4a338d0214a414149db9c32383c13f8dc2939b147c2908923810e02142cc42e58fc64c4c1724911870a18ac2adc0ef083114ee0b0815f006514de0848162855b01241568f48864b49e424442ad80963df42ad82a51f1a0ab40268fab24fa3cdc29b8fb7029a116c1bc84a50e121a143658fa303ae0c947e04537a4fa3cdc0258f7d0ab60a947c682ad009a3eac29b84371f460dd429d453780963df447e827f1ee6075c29b86851f821adc4ed453ba4fa3cdc156804d1f561c2418f85cb0a6a14ec7e048df81da104a2e5c31f0679156e0268fab11be156c043812c8ab7156c7db804d1f56012c7be925d1f82172c095814702963cdc7c686db0d6e276c21b94251f45172e156804d1f5600bc01680fb06b23cdc2e5853b855a012c7be94f11f1a1adc4ed8923086e09fc7d18f730a760cf22e5c04d1f56012c7be85590c9e1c2434295611f463dcc21b85291399156e0268fab00963df492e8fc1055a05341bc812b094a03ec38486cf0d0a3cdc7d18f8d03ae0c967b9827f0a522442156c04b1efa01347d58dbf1b7a0c940a6845b06f21294156812b005e53e42ad8358855b014415982ad054a1b542ab85ca864b0c940268fab11bf118c7df43259f6e012c7be804d1f560c942ab855b2aca3f0451982af054a3e6c98f8f8d0d6e237c1808a56946736f46df89efa9f204ba192cfb700963df40268fab1b7e36f49328fa32ad20c94929925d1ee6150c7e08529139a27bc23c8a32864b0acc156866d064a0d72ab4d56b24ba55a40a586daaad70acc15286d6aad304ac92e802d0db6559e10b81f6aacb155c2ad86d2a4fb051c93e5563837e0752ab0c1d903ae087c2af48018ac620042ae555f8a8a087c912555d87ea0fbc596550f8ce6543aaadc0df27c9556631486230ba5555e1cb84cb0989555621184b4aaa714440db81b92a9e1644aa8c63506321b6aaa7d23d0116164c36d554d824e11a2982c6970de520ae982882aaa970e5c26055498d4a0ae2aa3d5470db6126c24e8637a65e18d631b85b70c69551e20784fb081a48f436d55458bda101c31648278a32209aaa1c6eb250a4f02aa0c7d9278154fe37594110d7154f61f783910bf2176437588411072210c9ad92d70e1e0f749e784b0a7bb1f842ec93dc8e0f136c38353898bf214642b59388aa77052c09647c38f8620e2a9cc841100e1862a9bc42708cd39de6dc8e7698cb46c463291d4aa6b15fc4785533909a1fcc35c527389aa49caa98c1f5056d54be26a87aca41f483c37944358ed61fcc4108285086a1af2a96c5790c1218b2a95c60b25b954a64068810aa4f124c36b552593861f7a90ec34107024872a91c4d70dfd548610f81dcaa3f0e041a0551da6b60f62a8dc63f0c7218f43378771263a0a6c22582c108e61b5aa8cc34b1069545e11682e2aa2b1abc3365513837e07caa88c15b2405543e2b7852aaa1b19c433e8b14aa1717bc1e383cf244a03a42c7858d0115542633e86e4aa0f15248ed5505884e30aa9ccc5852732158aa81d4ff029a04a49478453055653f2756c5231d5954062c9806d01153ab61af851f1d6e0cf41b08eaca9ff041408394fd8d961b1433641d184fe0742a7dc12b29f3041c082866ca9ef16dc2e283caa88b1664a22859e87a30f442de83c8a9eb043c16494f38efe)) (q (ReplayFast.packedGroup 6 0x5dc0b983cc885311ac234842906ad5c761a19702ae370e5c2679608ae331aa426d8702ae2f43a47db819120e55c5623c8aceae27101419e571189b64b72b87c6ab0e015bf65ed8bc117e2107c23c868f2df95c3623c8bdaae172dac9b28b449f6b02ec7da57099f2a415c0c890d2ae0f0df41a057058bca32922cfd639070e167ab81c60d0ab9529634794a523e15c061bf8340adff010c0208544a77f10849df442f885e30aab7ec34b089150fe20f943eadf7132cb7cc39707995bde28c85ff07222032a31c51928c55bd62398438ad530f34b5483ceade7172433656d984ea19ecb6c56f18cf65bbe20f96b4addb16c432482e2adb3107cb6c56eb89261a8ca5556e9810e1052b73c11903be0afab72c6852abd41a62b39068adc70cb4b0b54718d3a51c2b70c6a10ab95b7e1c5880cadbb065c7dc56db8c0e2032b6cc69d246d543e35c84332a1d5b5e02980550ac53a7e3488e9eadab02240fa4435886a5b4e41f86e6a50f108494344358d2209c421a56d18bea15ac3468550875f00ec01a83ae9d1b09c474656cf81ee043ab66c037007610fab65c56b0d1a1aea3e5c5ef0a811c7e34c851907220d2c3e5871ead6b1464b5a4e8d9d1a10d2b64c5190bfe2032b63c4270cd95b1626a9536ad8717fc40456c180620cd4aaf56bf84f200ca8f8c67523e11586a128560ad7b16cc173568d8cea5a32a1ec41f28795aee19e83d0a3e31a3c8f856b9810e167e042859ead6f52b40c444b38f0a12cc2d78820ad6b1a64410529d84a24a742a856b383be0b0415b569f884217ec11885db2d325a7c32086492d5d5ac630686a70abd5abe3ee87e310424c4c2d882ea886b19d421a56ad86fe0ce223dc34b08f6209ab4fc38d2d3d59feb3f8162ad57077c2af56a786425a9aa1fc68f287d5aa6201833cad4f0e0419c56a5805e058ab51d4c702c5497e2f6925ead430e2c1d640e781ce02d2b4fd2952d315a762f4880ca55f17e4957569b8a321a6c0f29636ad3310841c684b2ad2f16dcb4ac5c5078d5a4e1bf833ca97f557ca5f8338ad231334939568f8a7e150c1ba831f0bde0ce2b46c68f08f21af2b45c151022d5a2610b81f4ad0f0534094566bacd61302b42c56b1ae95a0e21084b2a97f557c0448381297d5a062ff834b08f6154ab3fc02b086159f633a93888f971f2c227555f8a8a557c0ea567ba61e154ab3cc1e505320944b3bc75b0ee559d61788c3aace709d40ae842324664da2934d30d24d2131ab38c2590c6914b62ef86790a5959be266966d0a76130c262842f073a00cab36c42d07361302b35c6670ba5493e204924e8fdb05743f656698dca4c04985566784564e42b32c69f0e01598e2b4936cacc34fbc728c8390b5a3942993c15d0dee1bd42d685ab0c864c9ab2fc6810ade592aa97c4272a5d4fee1c693faacbb16dc3278700acb7181411882f7101a1e1c3ef82eb2cb3192c25956578ea621129f7d3ef0de54d5620693548f031e04a84551784e6545a68ec56f1a39592e16186910d7516d630385b4a457012491555018b225402a85c6852a154d3628c934cac5f1764b25448f8086123a04dc361013500160268004a9eb04f4a7a53998cbe4e62424c5db109148a634b9228aa2b0514b1754e79e4254528e3c68b238d52e61c394e68b5316a4a5c54418d3a51029dfc67f277d4d5e0439356ac9b1834b2653058bee4c12197c373065d56d609e95b4abd70864af54111827604420e8c20903a1535611294d4acab0dfc25255c782aa571aae6c1472b99237e28388deaa1f175ca875653829e045a413c5ff104d54b62f5952ca97b0e04a5e40bd819202f2a50c0cf2941527e06d949ea933052ca4c54358bb250d2a2cc5d928b1544e10a81f48427084ca8942ad808e0ab22e5c3750b9559461bf95728ecb1a9c3b2564f86ee0c8a328c5bb0ca149d61ba9274a4530bcc9149292ac9b1a9c400564ba7de4c12b24d313108a1b9a2c4c69f25bd0cde2c48336ac8f0e5c26784c4ac8b179c56156438f160ba2b20c4170de558fe2d085a7296d58f62c3868511e158ee3578562ac730e1c2545637903e1dbc14c55f9867257e419e563586de036c38a563387061292b18c37706b558be35b82ceac5b1a1429f54cf81c64f923c7c49308d1123e203840f299e0ce2197c1450d6e123a005c03b0f1e36e4005832ea847508c2ca562b804a0cf2b14c5392a41589e3b18742ac4b1a8c2385239844648e2b11c0a50146174ab10c0ef044618ac136561f81c6104ab0ec5e5071a0ea23c1c2750f060a72b0dc6a91d95586607080beac2f0e2c1d456158caa197436b481988d21a8c40c8466ac270ddc1ab42538bf6094ab08c5190bea2022b07c4c5098e109c272560d8afe1b6a1e4c3c9079a17bc2e5560b88be51d42635609884e136c260560587de5812b03c6570571581605d8fb0a7131a6423c9388ac071764a8451c78ce207b28dccfb5238e0f548dc54c582665312b00c14b0546049aaffc7212ba957f62f5853ea98f042ca6355fb811e032405655f98bde14faafbc03b06d24baaafac379011557ce0268e76abe318442084e938122035474995d6abdf009c06055eda8221afaadbc3872b6d1cde090873706a156de0aa95b6aa2b00b40f981f504f25452af5c55503e957a61bd8356abcf0e0419e55e586f60d62af1c37706a957860ab86d12bbf) (q (ReplayFast.packedGroup 6 0xb8a957c5db255d5eb628886a908d20ddc21457ab863e0ceaabdd205256255eabd4c565275d5e9e301969c853b012c024829cadbf1794b6f57a5880e54b2bd1c5c5079d5e0e33982750586073ca8b97830f09592e33b964aaf430fd45d4579f894a5a562f68407070e0dfcb4a9544882f105cbcc56aba40a5aaabcec7db240e4c9a8f9c6912f39044e8f98112af3b19c42d6579b84622992bccc6030de55e5e0a881888b5b09d4179963f0dca16b49495795af1e055c28657938b7a17143175791810201fc170578f8a1a58cc287578d880e18d2bc5c519299a4db2bc4c4d1080e143aa39c25d28e53536058839907992c860a3812a90373534746881b16420bb4549937b1739514e05d9452ae635cc4b885293ac7e4fba2d6c8390b5a48b4949578784625c52977c75b25dd5e16115825d047d513e290944eaefb4fe47dd84b91f7d5dae30486ad0af21572b07c397099e583ab9fc0212ef916be13a85aeae2b4924171570d8c125c52746d76d04ea206c74682ed2ed55aae0ad87f8a883207c3e29440aa1f176433a86eb2eea210441f89c30fe6543a746ce8d0cea5cfc2ec86e5107248b4985942f0462299ab08c5f72c5d582630686a72d5510be09792cd085d3a3640d83070d220bb46a686752c121b9c41f8e8d099e5e142f296d92c213a36359849f23a63a34b8657838ed60a0ab04c2ed2c125e149eb883923ca5e1cb969782af0f5d44bc35609899e0e5cb048304af075e0c5765787af062acabc2caa72f0709d4bb4573bae7620e2746c69105863a32b1bc51903ca0becb1b577f8b6e5dfabc0c5d90dd55dfea6f83cf06fa1062bbec071022d5dde17d85192eed5dee03f826caeeb145ca14d42926d55dce11d8f26a90f521c41f544f884e513a914c22d24515dc642686f283430e2c30c81a107b1206e40d8d4d2edf0bc417a8b20ae8b0bc417c8c5aacf759ec3e45635802a58d2ba1c7f9268e4db240dc81b2edd5c562f59742a60b0e14209481baee2206c359971490375decbb8977310365da45748aed260a1764425870b2e89206e34886751d4e5dd4304976910355dd6bb484272ee95deebb886b32e325c5624f91912ed25c52bbcc2312e4d206e576881b27ae20e48f286f30c062aca40dc4270dc22bb45538ab31856497c301815b0452206abbbc1e50b695dd65768ae708de2bb45738aa7258e30ac425815b240a1fe4533576faee25da4bb986912ede2b6abb9d7711a9a5da4549577184ea35341398b9caaf755ec175576f884219d491b576d8d2219d4b57544d907e20e441092d728995daebb48adaaa1f19d42b7950eaed308b4a3f930105c508be2ec86eb10724b5c210822ead3b0e2cb4e576783ca5b42b57c2f104ea10842d7c15d2d5e12d42d985af2466486ab57c2f104ea0574b5757658ad6153a970c68b25c14a962fb92a4a94b19d420f94a4aec70bd48fe57618a421654774575f8bae0974a34975da66a4e42badc27305115d6612c82c106355d5e17c9516ace30f8cb3854b785ee181411894b69d4319d420f84790fde3a82956c60525591fc691687f089670574a2f96af09655d0e2bc862eae4f181c1c58808a4835c9ca3f51e782ba479c3c493130fc2211492056db87225b6ab30c6ab28d7137c3814d51884251aa6a6cd511a9a5d5c176868b0cea598458686050de6212c3859742aeaf2fdc5bf973d0bce2bb2baac4cf2a955d362f59224873719acb5f839b09913546ba68d510d1619d4baa82f908f21acc6a8849f1a9a13948c75755acc22f6aba9c335064d0e760b0839d09915d4630186f09aa33544ba6867505f21a2cba885e528a15d463459661084e2ec417c974faa2230aaba6c6751a9a2fdc373883915da48b4ba59516ad871464b61574b85ea2dfaba4c56928d14f4e2fe8552a6e708b42f39372a4834904b414d519a9a19d49e98d5117c61a2cb30c2f904e658fcb309508a7a705749e99456ae8f3a743ee571d9d3a20fa6a6c3031a995bf61cb96089d3b1a3c23c841f263a1fcc22481a123e135366a697190d563b2c74e973f0bb25d1441f931d0fe6584420f84790d1e47c422485652e3958465ed973d16c53a763558ecb2e7e1764ba28841107e20e49878807263a1acc24f86752c225bf420f84790d1e09cc41094631d3a0bd45bc5745aa125d0ea3f8a7cac2333445678d3b0bf208b4346856b2c2218641e9854eae8309cca149508ae774b5c9b25737a48a51bab85d28528ad35361818d4ca69748b4a2e4d4dae6e5cd4355931f0cea5cfc2ec86eb1a9a20e416092d7056e5c2c137934a9a9b176433a86eb107e20e43f992d72d9635349b28ce8a69748b4118934aae6f5cd40ef931f0cea5cdcb9f85d90dd6210441c930f245a5ceab9fcae917e62dec2f3973d85ea1e02b9bcadb2e6e2f8c3e19216ae775cecb68946f16f15ceea378b7aae7308b417a825d28595cde6a796d11a995cd635583031d9551be17a946eae5f5cbc5d856bf84ee5afab99d6090b8a5c42b98c5c52e455cbe5f983e717815cb626d952aae571aa43365729845a59a2b93d30126595c96260817709915c8e21384db09911c1e3548706a55b4ab4735546b82ba51ac2575721a01e474c21b91ae942f1abc50b571fa1d241cc0c590a6a41f17dc2ec93ee882f105c9e045a98b5219344109313109a483a2d4c5b10b515926b2491fc88d7) (ReplayFast.packedGroup 6 0x1f744e187a5101a1ef43ff83ad075217f421f820b06e2035409f8576acf759ec22757d7899a5f560da850eafa717dc37b425384560974129540b883e11d4a0557d18842550abe7c4cf09bd5f361f786ed25fa489aa05c275023e1a74a0557cb823e068a23dc69908f55a660ae96988b5b1a5c2d657c9a5ae48b441e56b3907e1fcc420930f0d1a19bc32b864f0aa25acc35d57c78bb21bb2be2d2fd0dcd5a66b4c928525895f0e0ef8824888300dc01d8440ae175c2c37657bd83ca0bec89657bb81b21dfabdcd41125895ede3059522af671764b6887c38f861baab20d6412611349e2fc85fb169d347e68f8d2b0ad2349268ecd1d1a4d5eb604380850b321b6abcfc69f05ae0c0c36b84f5289114f6342853caae3161c31a453d8c161a7c29e4577aae215dabcece6b2a4a3a32bccc1951f755e262ec81eca5430de41ac5209a542482437a87e10c86211a98bc3032cc114f62f585872ba64e4c29e862d262e1b52b51d6232d455d8608f9076ae93040cba3c09d02c55ca61ea9070ae07101c1e856eb86065722b69cfbf032241ea2bac7930ae95b061f785d92d1f13b497e86eaacc70b5c35286d68de31a2c378561789265eb2ad8c3972e45551610a81c503e554569ad83e0aa1f04b409386a329f1535636784530cd9524e86d90e9086e3f5a089c13f01ee044aa34c02b005252faa2ac47f2831513e21193c0a89b14b432c936a886b17b421a544181ea4d0aa0bc38d10194f4e17c979ca75f178cba4530b8a3e5d8292fc5ef2d8147ae370925e9d9b0844a8a4ea18d2a5e6274fc6e1289d3a3633f94549c531a4c9e94deb89aa5baa3ffc67f0ffd354e2f194689a6f0e1ca6a427d8cee09f256fc0392b611db62f19469039e1db256cc5ed0c5d20262f097be8fcb135c2db85bd0f2b548c32e84c08ec30bb49694731af522ab2394c5c509810d4e2f5857906a515765529783175d0d4e35686090c5e18b42ae826b06a6104a2bac383082515ce210944d0dd6168c2d288210fba47aa28ec6a72e05146e20383cd07a2537c1ca95e72a89142617896d8886b101c31942c7880e1344bc48509035e5e7a049c4d72ea9005674f841f058e108400a8bd9012619d435984331d1a127c24191d3099e2eb4a0c8bbc8867133426b91d885d7021c6a942c79d3e191c33a82c308690b16109968e853b1a9cba34093a3e60054162841f053a19d428d841f012619d42398483086615cc40d8c97036a13349eb85e50a26210466c83e30f4a585a162c29d0c2219d434882752eea1ca4a49851d0b6214642d186eb107e20e43de87f3245a10ec21c86bd0d720db416285750fca0b1c398810f01ee0baa28ec6910a3a19d413a8729104220fc9eb96628e5319d434882750a3a00548f98479192e4f5c41f883910420fde91683f68a3b0a7400a86750d221acc13a85730a3a1ca4274849f0f2a133c3b047958cea524c33a91f32f6e2fb23b0cecd28811ca600a86910d6609d440d840709a206d48e991cd1dbe43b4b4a84a501b25294750813b02ae05340d58371006e45e483b8741058a01246dc451da3e6005414e851d0ae711cc241881b0663101c2689416853b47cc00a8331083e0a7474684830a3b19d428dd49317c10cc63598015053a127c74686750d2209d419888212da50cc62418ed4853b005433a91f3053a5ecc41f8839245a0cc433a869104ea20841fbc5b126150bae17882ea853b06d4bdc84cd002a19d48f9828b085e0a74198c41f1a8e1764b948ad8853b19d434882750dce20fc41c8821245a16c47148deb04ea0bc43b040938842107c69b401595be5ef4b9697bd15be136c3da86752f863a3424194932f7a2b7c34882752f761764a8786ed107e1fcc9d786bd0ae615c42b582c709b6109c1ce975505e217643768839245a20fc3b887bd04ea5da414e8a6b046217ec3fc815b2e46031420883891012191c28d851d087610e4b6680f7021e1ca439780150f2a4bac049833107ee36c2bddd7c31d1a0bc456f97bd09b6109cbaa86750906524c6008b130c022c4c5e18c01176a08c4bdd57bdaf7a5f0e56f97c189aa306abdfc32d256d5ef674684830cea47cc13a9493150e0bc4bb457a98bce5ca2bb6c5790a81598e8f9949317714bb603f8412a0bf020c82f52b787ca585a6a9c07f082933762fc83ef0c312b7e33a827505165ee4354976d15be182cbd88e8d0906524c76582ed2a565da458592ed09a6474c22a8d532f52598c0f28cdd226e17ac0fc9251256d5ea6bb58adcacc73274a0c8cde9aa71a44293936b2f7a20fc6a987f32f525c0a976d7b11d1a182c34885ed27aa120c41f88430fe61c3c9d792ed09d93376241966316da337464d82310c0e5eee0f283e52f75598e33a86910ad24ebc41989c3261e1ffcb318b329aa7354c5b78cdf193a145c11886070bc24e2c1c592e695bf5db433a8adf1d1a120ca4997bf0bb21bac421870f09da0fbc5df57bf8cea2b7c746848329265db45f457bda6d61f0cb3157bb817613b412b87550fcd2b7ebdc976d0d5219d413a84d90f6a1c0c17697692f7617643758841261e2b7cbb38a64af7709d4bb48ae0a9271a4416194930d795ee6bb691f32f695ede34885aeaf6b5ed4a3f8ae4af6b20e4916942f15c916be17885aea67f09d499f4e9f8cea0bc474f57b38dd64f5c2ec8cbaaf631364a9557af8462))))) (q (q (q (ReplayFast.packedGroup 6 0x393c74b827f1bb15f2e10c8f20aefb147c2909773810602042cc55e98a42148caf45685a61635e62908d78a22714ec8894d799af215bc2b38d7e9af3147c29096851af15afe30b8e7a8e3f108c38f4db78b92147c2dc852306fa36be1e6833e9afb1b5c1c393c29a8f14846be865b0cd2147c32996bf0b2a0b5c5c796350dae0aec1c385990102030c6db81251a8e36bc67d4db7ab6633ec05d8db6ad7f147c6bb85211afa5afc16b83eb296230242b48e4d2ebf073c57f55a38206568ab5fc51f1aee14846be865b0ca61b541f585691dd15af610a831aacef0bd45c756358cb6147c29086530b2a0864afac6d72b970e1c2cc55b19b763a8c1268e789b5f148429180bb06960d746d7554ba0be54ce1c18418aa4f08acbaf5487870a6022a3ccc0b17fe15a4602543b8b7e171c317543789b21c0a999c383266538a697d92ab1c514c6685a8f070476430a977c81b15d54a2687691d309d64732887d14d221e08ec79141f1806207c41ab52818d9e49ba915d1172ee6454a911d7e10d7947bea4386eaa3975afc91151bd88461c6278bc5e50ce215aca9c93d69e2b16442c9808a9e17472c7dc83d5237937ae8e791c107aa3efa6c0c4272a952bf6354842715f935ee34595330de3180c3784d5f8c1a1a9cb6b4d45a73a43ca695c57f2dc133e62f391ee99730104ae54c6b9e163c5c78a82a1042e07ca5c6c1191bd60faa57ec05100aa11c2525c9af135a00ca524c6a32a4d1f2635882770cd90b16342857b05891d7617c9467240e4c8225ac44720f5120607d9436889b0154afa4425841a56121f5cd2b303620e48f281e31b020be4c0e43dfa5ee59dc12b4393ae461714383438f84ea5f2a0f1cb8d03c633e405d83ea83c70f7c3c2931d0ee21e1c9ad875b05ea08c425a8a4b149235142128cf90c0e02eca16825703be078c6bd860d263e158c1a1838f28760c0c635438f9a8a1e1498e839283c7080405d86070d320d2c0f1838e884b1aac3538c6b1af60794a1343df87be4cfc63543df87be5f9c6bd43df85ea08c425a84e90a8e33e405d875d03be0fac6a283df0f924c3c413849f28f23edcad6928087d712d457e8d5f19f213a426d97112512171465c84112e460f949fc8fae87bf33e46a2869906960e4e25a8d2b28f24a321c7c3df07c20fac1f88393071e48ac227844d084a1204b1a528995fa4a246af475d95fa357c67c80bb096a180412b87590eba4a6c98c8bf52716351465c9289aefa56c2603c14b28e92bf657e8c07242e20e491692d7045a5ff28f0d6bd249512d625a8aeb23c24f4c6af44b599f22bac6c0928918d60bc48f08d5f02ba12d46a284d925ba2e343da85f3046202ec3fc8d7b25de1e1a25acaeb23c2357c1c88d81251231ac13a82f102ba108c25a87e32626486c1168afca5130c0c94442518c020942c11c22d05ee60663029282a76b1e242d293b4a3ef4b5c32393c0a3c313348f08d8123ee13546a28cf905f22bf4c068c06a3ef60640ad91e11b020be4c0e884b240a1c2c8fb5819a3c2360493995571a8a34ac65c8cf90d2a5d44425936f8e164b128f0d36f19f2171426b95232e661ed432e86ab1a8a35ec8f084c318d60d2c9669067823e419a9b7c4d72cda4dbc2628d450f6a33e46bd835d06962e3467c93f9281d4a2637786ab25121f7c9ad98191a8a33e43818701263e2e3426b85f31af6357c1a580bb07220f82c0cc4d93031509e1789426acdf135cb375821831a3e5ac0fd48f0635607696a8cf8b03751fc57e58198eca35ec38195c9171a1aa46358cf91a8a605e0f28bf50ff6481499f52899b024a2438184d702ba357a944cd810e06136426b8d451abe4a2467c57dfafbe213ac0ac37706b1604e13998118cfa5c52b79c6950de54a6631f86e49a33047c3c14bf58d324a625bec6e12de61322575caeb1a322df45fa980f84e65da2c06d517240e3a82924d24905d1602e323863b0c82192491b57d984625f62c04c5210a3e166ac03d2c50cb23a32a5ac9c31aa54a0e94198070c7e52d2c03c6f30c724a0ac02d31f03e9456631f82e884a30bbc99f81e522b20942c01c5d90f01600611282e08c874b5c8f284b1095e16ac32186f2a53317fc94c423984722032b63c391096158fe37096c69ca358fc9498e510dc92df617a8b7ca6034c0417442c58d4e183428e82c50abd5ffe7c690530322432abfec15d28ba192c257542188465082bfdc15d07225b6c3c387df2cb35964a2f57dd85ea05741c887392fba1e1c3ef97faafbb069c05d860707220bd411885170eb64d6cb6d97dd285a095c9c085d704020facac2473982ba0e4491f873925624814bfdc4b50c964c82991c68f26455f7628b97dc8eff069c0d4877eafe35fc41e357f98bbe5f42bfbc5ed080e5fd61cb84cb078d5fce11d9584afe3061c1e557ef90724b5cbf6d36519f55fae266936eafd350449d857e786064c7abf2c2fd27dd5f8e12180d30479095696b8254afc3120c40d57df93861ffabeec5e325210c361868634a5d305040d592e905915f6e29d8c2aa4230be490846f78ebe1bdabecc2f505cd47be11591eeadcf5b9c22756db84625b6a9f8c40727e15e7634e96aea77f166c31a4577883e15da983c84f28c91cd607a81330e6915de23a8438875b180c1c5880d0f0e213c98343a9871a10842f0832d0a2e5e7473593bf0fbe) (ReplayFast.packedGroup 6 0x1f0c54e822b04b21484634851f18c6280432d8653039e4e443a787970a5a4ebc2b286d518dd1f0e079852b05da148429281fb2ace2caa295cafb2ad614ac500865b0ca61b5c36a80f30a4231a428f8c630b8216e42ef867912c618cc6178c1f0f862b7a617c0f30cb6194c50086d50a3e318c33c85df0aca3a6461d4adf8aca25942058c2f2a02209c24c8c4892c703cc28f8afb18c619e42ef852b0cb6194c50086d50aca17242dc852318da258c61d95e71d325fc460f496381e6148463485f50a3e318c2ef856507c654e49b5452b81e6148457d8c690a3e318c637856926163a9c18580f315f631bcab585c10b7218446bc86331afe521c0fe821f251603cc28f8c630ce61484634856912be258c5008e7b1d2e393c7348e311dae035c0a085df26d621044e1852b06d62b7c0e793a8a51703cc2908afb18d21a3428f8c630ce615a423986b9251620b257dcafb2ad70c247534d7d8cb6147c29086531afa1b5270cc5210a4a08540fb4d759aea38626d0cddf032e3682ab4c03f0a4a148c04e80fd00654d660ae9358aacb55a46b5547984ea291257dcafb14de147c5c285c10b722c5c3f885650c5e55926bfc5210a4a08640fb4d75aad6384257dcafb04ea148428f97af0f0e4c4c987884526da4dac6ba4afb8a42149407981fb1cd2196c3298a010aca1b5457d80f30a3e14840f28d7f1aea5e0ca3c4a0194023ba407992a7060e0c4c5008e792aca559e734959f1d4d559628f852117162e3c2b38b849aff35fc63781e517215396a728eb2a57b4af4710549da93a0dcc1b88ebea93b527476955138a3e148cab654e59d8a152472f52bd9c2215247174e619cc23ba2953c5210a4a559a755c5210a460d5a720ceab0a523902730ce690a923aea72bd5751b8536b67748eaf0a52393a500d5130da2147c2908a0128120e1472b831529ca5df411289cd257a144c0c281871b5937f6ac68dfc948f35dcbaf8c0894032804ab292a69403544c2c886d10a4203cc292822503ee57a4abb80f30a4201444b28a4711ce560c0f28a011cc2378c2238e5aaaef544c16f8e570b8216e4319840f2a0155a63f88aecaacb147c29083852b1d395e29080f30a4a08940fb83072af2395cab495772aca56c475355658a3e2e14ab28e4eab63147c2908385281218acacfc2491cf555de29080f30a4a08940fb8e689caf03cc2908d6f16fe316c0f282ef1cad55a6a8986d1062a55baab2cb17039e29baa89c52101e6089428f859b010e0b82a78cc1f191a005465e47f19aa61fc4a8b54bb912e226478a533b870e38fa756c225290d38fe111980895f7147c2908afb15e9096e7228d87074a38fa079c25b1d5a089407982d7290e4a9e2e085b9062618ca945c70b26d53ab612d80f31cf317042dc933a9bbb17042dc86329b6f147c2919573067e13446db4dad8b9216e41e58ec91b2a3abc6d68dd7aaee37626d6c3a5191936aebf486ba9b3f37746cf81911bf1369610c81f484b7567c079865b0cd2096c6d5830b05720adc0a48da49b57196c334832b06220ada6d2c5c10a3e16e429086330c5e0e1407682192a02166a12dd28b04b603cc6eb831b05da19f42f38273148b08b4b8a4515a45a3a4212dd28b1d5a291412d433b8412083471b432b8a421494953425b84b62c5c334865b056e03cc7908269043239e472695b1047602546c9425b845a24a449389250a3e2ffc2f3959f01e6170433385b90a4a148c17683091af218cc58b838504b62fdc1958bb9178e5f74bed8bec8657147c5ff86791d322f5a12dcb170a3e2ffc2f380f305161454291840727722f1c19d8bb9017616d46d68da11b5636946d482030656050412d8adea5172a1c079865b0cd21484292928b05da0adc18d92a784d207d2945c51f15ea177c731c78114dd396632d86530dad3876290852308b60d62704ce350a5239626a3c4b909c529166a38a4501e6375e32d866904d23c8418482b69af317042dc862e95f72c042b48afa9a8f0c4c522c5650b7203cc2e0862e8593148429295132975045670e8e0e81e703cc16b85210a3e1654b4240f39a8e0a2c29285232b3e60b47318a451af23a546eb813d1d5a55947268209059253d43bc80f301ee1c8439592a71c12045429d8097013a2fb46c98dbb2d3257ea756c51f0a4a076a6bccd471af2194c73188f09d2309cca8b822d031e0ba2522c51f0a4201044938a392ad22912731c51f0a42398c03e807b0b31398ec169579304e5df44e685210a3e16542b28d470516196c29186530dae58d41c38599278607f4af38e911d5a579425081292b7206d401380b5031213d47314eadab3e199c2498459024a4a9c1ce928b09a6374ca788e8e9d23148c28f982d2bce14846a3865b3052165432986d7070e16640fe9579304e27342b2959f0bb20a2c2e485b93066049495380b107960f8c945867d2a721baa731cead1baa3a447258e751cc6364409e827f01a62b7ac19c667025256e40798c2b09ce37547488e4b306309fca7a528b8bb2172428f85b90a422ffc6028bd71d7a17d43768bb9108202c41e5880725155a166a386532d0960be01c82091ced60b66a3865324fa609cb42c8f12d0932e610f8cb930570e1ca2251138a4a148c8894e4784fe391a974c0d725d160a62fa85f919ed609ebe594bab04b09cc141581d9c9e39ec11d8d94b037)) (q (ReplayFast.packedGroup 6 0x28493696d506ad0b26308804b2082011c7a38261842a07a6070826c83a307443a295b4822b092c130410d841a4ba2034c69b2f15019e181943680cb46a41ea91a0802300440c1801100ca05cc0be8c6d0a5637e2032c011021a00f429285231afd00466368d9501a6004470a81811ce500463e684891a8630bc63680010652147c290833f059200441458e190632377c7138e2f257a38842238d3f2b320452008cafb05921f3419f84891a8630bc636806500d2019c000852d0632389c70892bd1c420c7422383510e6e1e7c00881e88a5b0b2463683191bbd0b263e6848918da14b41648e190cb60cfc32986d91a8630bcacc95810a3e14846308c67188e31a4600452d859238646ba852d1bea0a4c734452d85923864188852c9a87196c3338d8308d91f363e68d948913365406a8ec90912365406980c9018e0e0c6a181551b0e36a402784191b16362400b80c09b1705542544d898b8216e478a862e9b0f0c5c6a1cc6d1c6112266ca8c6d09121f3428384fb1c591f3606a8ec88913365406a865b0cce122423687d71d9112266ca8c6d1a86361c3e68d890912377c2828dec9b13389c2828ece8f9b000419485c90b720f3c2828e30891313a40698c6d00ca01a4000851f0a42362470a8e21067e2bec18e8447257a0d446488d3f0f320cb43e684889b1314147704d879b2a03546368e251d8213e47614d8386ee560a6a1c5210a460d72636cc6d01a2032c6c193b92b2931b606580951b7931a600083291c82152470447d78a42148cb09433f870a4eba087c20f0422082c6348e6c80033abcb28800081230d8c97540019d5e3a64000810f040a02446d7833f0002043c105809103fa4a2c3eb4c69a96238da3ebd2a7054236bc73f8e3b0326378219fc33f1ca6378c0c58dfb03224f9c6d3433fa51652c476c410f80020244a588daf1db24a9c15082a51d46064c6f940019dae3abc63695131b5e0694ab78000811b57fc38b40019d5e147c291956d1d5e31b4a898daf0a3e148c00095932b2900066368eaf2a265274048808d288e00042458daf02860b0419f810f0fae365438b806b0e421edcaea8c691b9605c46ff4c69aa2631a40b88e0a98d3373c6e0840107aa185c6cc93e71b8d043e0878eae867f31b47579513293a0244a23848b1b5e050c01b8db90e8206ac6d74001891636bc0a182c11d5e544c021851f0a4655cc19f8075078a56543eb871700d61c843db83fb1d66362caea8e01015a57ec0008db3088e568c6f447d7807200d46c3448b9cb64a2c6f3408d9d5e148493a8daf1d5e31b4a898ec501b2050ca4e851f0a463ae4026848b1b2600d438b87212ae60cfc04183a1015a57ec04680c11b75122e7578c6d021f147c291959281233abc636851f0a46043c048848b2b26364a2e5c0f72685122e7578c6d021e024432d86530db236bca89851f0a460cfc1e28d8d1b16362435b84eb09a22baa087c51f0a4a07f408782110416076471c410f83fa147c2928e95041207647264091812236bc72a8eaf18da544ca4e810f1b5e034401a8eaf0a3e172caf98eb8821f3abc6369513021e02446d780d1006a3954a4e8e032be63a12087c0911b5e034401a865b0ca61b6472a8eaf18da147c291810f0916374419f85cb07423ad4a68872318d1122e35b8aeb1d5e147c29184d1067d043e0488daf0152196c32986d91caa3abc6369513293a380c08786b71b6e2baa087c10f1d6902466d78e551d5e31b4a89949d0a3e399c6da959101223a2c08785cb1d69043e1088daf01a200d4757804d29a21c8c01a87170e56147c29285232ae60cfc04483a1015a003408781d91c8d02466d78eaf18da544c7338ed109d2034401a865b0ca61b6472a949d0086199c29084eb1d121adc10880910972511c759804d29a201ac39187d7091611d4a8095731b6601d404495a31e4211b4a728d428917122c22184dea88f3abc701c51f0b9502466d78eaf18da544c06885212b4255a404880350a3e148ca6887232ada02b26dacdaf01a200d472a8eaf18da544c28f8523067e172c1d081712b42024405687231b6a534475a84eb1d6536d6a2382112b3931a605695fb012236d46348e029b0f361ca588d88a88f08441058e8929623912636ceaf0a3e148caf38c6ca72f06acb1382609da701341b28e7698db3abca238c6c9cb701340258e5a98db36bcabe81a50b8216e4289939715d618b46368ee89cff147c29281d89cab050c0a08e8a98033b4cad28eb88a5b39542968e7e8e9f1484acb956b0e9e15bc600556d87420cfa086c6670cd205cc086556b8a425624acb4e3f8b82147c2dc85210b2a38fc31953758bc64dd2ab4d2751d6536be7578daf288e3b22a80c51f0a460cfc76083a1078a57ec6c55441826651029d7c51f0a424ebaa23c37d2ae54ebe31593c2a5170a949534daf9b5e38c274cc51f0a46579a6d7cdaf1d5d10fe20f843e9b5f0f8c0be81810b92147c2dc85231b5d387630885989bcb3ba4b5f8ec89b430de470e4d9d80a201542364d7f809e511a6bcc383094d31b628f85212b0d31a60279568985f1484291981495f708547904adf8182009c093432b8b8216e419597cb0c5d280610c948692c70b5c95347c38cb6194cb1a86d48e9f15a42b383ea8a5736840c5818d1b3903ce29582f101e514b614b8de481e703cc5d380f31656) (q (ReplayFast.packedGroup 6 0x3e44938077002e006c03d880b018223d4244806703ea245405d88eb03ca3df2432c06d1236227407c8927003601ec03e86a70d3e1aac0fa8915124216749cd88ea9017240c44e80f9124e01dc00b801d00fa030447a848906aa202c48a45698d3e01f400e848906ae01e400c806709b2124caa644898036007403e97e71b765932036c0f900f201dc021807b00fa2194244888300da17b42b49735112e4ce44c58dab13c115a624488650ad22184436937710fa09c46e0456980f6006c0f9936100da17b402188830ad222c44e889cb12d637446f445698ad24c94176806d0baa3744c09456981f223944b0827126f23702244c86501f21224b9a867d04e6378c44b44898ad2219407c80790082010c03d82e1121e12244a5895d12c217ac60085412e5a09cc49b894f0aca24ec28c94a48913243c1388dbd0586291434880f900f201f42f596ff0912250432797b709525f848b9490f921e37c46dec8dd14624cfc9a38dbc9be309c41618691002a25060208043139622c42f58c010a820bbc4e885652621243e07c894b12ba25844a085eb18025bfc33e8273126e253c32784210d1a3b2c17692368ad315a448788650bbe5cf2487c0f911ca5cd4450456990ca1a0400d807b051609c40f9890f11ba0b0c2b4876d10c115a607c88e50aca15a4b5888ce921f21942ef88fb84620bbcc09486581f2249cb9a8865124223ac00a88fa90cb03e4493973511d6010c441890f0cf25ea44324de98c0207326f1c0f911ca08ac2f382f52e29275635583030e010946118825083c7078c4aa801513a925de6e789769bc31a04a2d4dd1846208b4430406580ca3e826e7c56f0ad228f26ddc7b509b20d526c3c273296d1f2e02080430f9503e66dd8d8701f217649b8886101f2372e2ec85f7045a0be49414d878cde19ec33c8d87139536ee6dd88a5113a0be445892c5107248b4a8b88609b7703e42ec88889b6f1a2c9f7488985ee22224ecc3f5239921c638586e881f303e448d867d1b9d07362f28517039e07348fd921710821d446e5880c839b1e5c41f921681f307342f280f90082010c4388db7110617ac2a08dbb11f62764458887d0a8a15944e892170d1618149f782ed05fa5acc49b4dcb8746090a6dbc0f9116221f49ba89ca839b03e40e6887c9a5718246954889846260620e6c1cd01f222224c3d1e528cd22264449217107247944ec8de111612226444937311392226338867d1241073607c81cd10e319f447d41cd9b9601b42f681cc81f319ec6db8dd1130e01b42f680f910e207369b988a481f3261c0218883007e378c16b80f910ca2224c03832d1ffa09fc8b140f9930e010c4418de305ae19ec07c9373119503e6962883f0f7a19ec01f8043300e0cb475e8dab039a3ff48b1856529ea1b6c07c96f49bc7252c4368dab11d5284633d97d0930f37a46f1868b0d2623744908a411422261c9628839245a377a600c5eb1b75284633d85ed1b7626cc51897f9180228426f4c84b0e164f526f1c2f929161bcc30188aa9bc31a2ca334ddf85ee47f26e8c67b1b9f22446e5d37311a93706118867b00da1754b8a4dbd8082010c2f585411b7615949b68a409b770104021976c9b6f19ec2d648718bda21c2445c271111536d63af97809b135e0441c91e51b1136be2fb82ff2c5d36ae1968d749b531a146c34da7a7aa20e46ccd22d23ca48426c9c2f9301d36367ea900709d6402a6c4c2f92fa5361e02080431b0717bc2a2461b8bee186a6bfc2f328f135d690b865923f50ea633f83a89a87077c9b04c6980925102617c67d03d9300601e8043072e133cad44a45939600544a54a338bee5e22141c2c304e20a0a517c03d00863cac8d983a523a1289e0e7944c930328cc8fd49778ad6289a449c67104fe36aa445c517269d21ce2ec86e88f9b4bfc2d997fc8f8317949fd479f832e40ca257d081291240aa172c2e5095d1cde2ec97cc8db305047f545598d5252aa298c34b237514b61a5928c891325844f0801514a90ee62f38a4486eb19fc3e0433f8082010c2f7833e869b5d746a9433fadfe1504342859c863f5ee48f842c984e61a0c2f293e884c30b5c18d421385f209cc94941f1863a01ac3d094c1069907a6025804729d241047a381f106ea3bf40f485ed0bde075c244903720f20984824823b1126222c164852920da0ee483041e983e253a40f485eb04260c7c836804b208207c40f485eb03ae40dc1ba8efd074a21cc4bb823b0a5241243139078863f012c82081f103d217ac0eb903706ea3bf4a7483770c521894bd5904920f2418411d8529111507a60238f4729d207a483680e324e107a61ba8efd29d207a483c82c913020cfc18f41e98a5a0dd477e81f1008e3d1c0259041043214c42999061206e0e94439823b03d2412218fc3751dfa53a44c083a520c20c7c19c452d86ea3bf4025904129d2075c244903720f20b2451789810a520cfcbd59060891308641bd85570b310dd60c39074867f0ddc1ba906d074a4182109d06106ea5eaa0f8c0471e8e0cfc071906d01ba3bf407090490102012c82094e903e207e410985590aae40dc83c863104760b2444941f1808e3d1c19f80810106012c82094e91be207c402389571e8d07c60f881f524da028605080c4867f011c7a3804b208253a46f8833e85930b2430b9048867f03040158029013e) (ReplayFast.packedGroup 6 0x26ea3d6c7ad1127013c4498fba822b08049ff81148f97193c32a846c8f5b1eb43e589a490d3064427848619e0a43841d290d88f971f2c425870b164e26423d6c7ad11ee1f2c425870b242e21ea3e5d46511591eb644e88610f96013c3d684e5112e01541f788a1123a5dac47f89170cf64bec425870b242a21a2450c3ef0c06015433e88a113065dac4be86930425228621385ef2df205cc910489d90c2013c1f288979f5a224e02a91cd07aa46fa43cc05500a2109c44948618f96267c43084e510f2271a449c6a308d922460a181410d7921e6213887925de009403a8973067222441968a191106227450f489180aa013c8d38f9f07aa467a43cd221110e056c17c924090c301540278dea9017015402884272c491ff60ca81931e8d1f2e27191d88f5b01540278f0a8f2f1eb4aab952f284a4c341bb837907a2059c285470d9cd654943ff46f9845a456437242ab855619b20e8c1bb03a1172e22c932a854f052c22f82a7024e04b423294f88ad3005c93b92a88a83005c91e4489806a02321edc369007603640a0871687b300d40648714874f153c3fe83d887470ad4a3082b8867f1a2c3498d5a850319c433d8d0e848f19c4122c67d25b1078e06895d483c30da41b891a2834300dc01a8ef281f317e4403935b07ce068203ec7f30ee21a44161964b05321594b04407b871617e41ec4079849a092c895406d9f063de41248f948087348c2f180431aa61e5c41f95088087348c2f189e32a1201061168273039e1a042f18841107e20e44e187510ed648b48fd823d2fc6609414482e906da083409e85ca807f3d7485b824b217500f62f585872c59007633d86f92d05006e01583991a9a55841e7401980760e941b481e0802f091407c880b007e01040f18019263e01b400d801d002e229446785d9007a237434690131126446a00dc0410086150cb2e8540802f01b400d807b01f2006498f81f500ee005a036c0f900324c7c036801b008601ec03e85990b3a59942db96e480ef466c127913a803b03e400c931f03c609140368977003a00f45208567146100f600c80f900da00f200ec97b0ace25d200bc019002e01dc0608f99003601ec07c8019263e07d400b80770182202c01f80411ef63dc479a824904fe3e1c1898f8a8033078c2ec8019048e23ec405401980f601e407c8303003a0b84405824704e2006409382ed03c6005c03b80c111ba54342ec82c327d23e340cb9052803b202c123827101f20c0c03c8019024e0bb40f1801700ee0304036807d003a106414088ab118619f42ec83ef20e24fa40cb8fb08503078c436880a803b091c07c830300f2006409381e3091215a4140807d003a0d5c122806d00f622ac45288cf117236a41a5811f11961664834428190ca202a123c0f90606078c405886d1141078e07c806d03c60c0c19f895483c701b412381e3145a03e42b282811b9e0fac122897f007b01dc01e804300fa5124b3285b70b8a53dc1e784f708310cfe03688d501f2091c2b28281147a079434d81e3145a177c00d801700320074525880b05da08c4150c70d23f90a0600d807b263e5ac418181f2848f01b40f182471459078e122806d12fe03e403d807d1b520cfc98f830303c5091e036880b289a073c4484245848a01b44d6824707ea267403b807d0742105407c807b0912269c14082a1136616742b58a2e8543202c07c8489134e146433e801b00861a7cb7285690b6e264c38095230d320bb418189992ce624c2140c245134e01b44d6807700fa0e8420a807b0b32268c2b38a2e848f091443c8245115601b44d685fb0bca202c33e807700fa0e8420a803d008601ec115825d04da3c3c8a48e6f07464aea122c07700fa01b41d08415007a010403d824511aa0f9c136910f10c1091612285e904560a841c580f9101601b412383e7242e2104b6487b51479091e03b806d00f609b403e83a1082a005c060880b007a0a04123823b074e3bba140c5e9045601dc036807b04da181c03e83a1082a202c01f80411fca43e473782812d3a210437242a187b602ec150424580da091444843db81f2202c03683e707ca287433e84d909ae27dc3d58a0c874f00fc01e801b00823be47848f0f04fe09341258c6a854301dc0368607071601f41d08415002e0304405803f007a01040218f9d1dde3db479783dd074e0a049fb424780da01dc03e83a1082a005c060804101763db2122c5db101619f437283e70bb6181c1c5807700fa01b41d0841501f2005c060880b003601ec420883926b6201c30e86190aca091c1ed8db106865c9c28e824503ea3dda123c3e70bb600fc00d804100f60934123824b2e4e397474d8dcd1c8607cc150827f1d0d03e6405806d01f2293c4dc867d0f9628841f780f90bb223942fd97811082201c44b861c90fb0974b3347cb81f201b452789b910fa210440387cb116213444c548b181f222c447247cb81f201b452789b900ee01f43e5898b082a22761f391cc8f9703e40368a4f137221f44208807101622743e58a5500f201dc020804300f601f46d4933911d746bc29491168f9703e447285650ade28e43e5898b1163225c957489d81f219f447285fb29a6225e12e889690fb03e40368a4f0bb25424405486d8bb25cf2432c5d911f5202e405890900da246c44e8077002e01f406084192c0a23d2405c865113a)))) (q (q (ReplayFast.packedGroup 6 0xd2c0f28fde866f1a6428c803b006e19ec20f843d0f721fbc19b8275125d0cde01b834b2005018e1d589a1119227244f6867b083e1a641a580630db6243416082d7129209c4b1b405f8136090c2b2805f146e0eac4f6833713910eae4648067121a21944a443378cf6268441387fb0ed22234486405f8aca090c2fa868500be26dc4ef867b007600dc19b87fb261e1eec3b483ab12be0b5c35286d708e6124c21e841f13fd0eae33d85190d3608fc4088287083e29244ff4337904e27fc24986a30dae0b5c4af869b047e153c14383430ece26cc96b936514250a1e01c80370582249433e8286847f09c4492405f8b1a1a142ec82430bea00ec000823f06b60cdc26b805f1152265c4c7867b0cb21efc3a8899d10ed017e26b869f0d0a15943cb86d705ae0b0429c83ab104e11ec3fd893f0ed2017a1d5c93905f60eaa3cbc4d70aca11cc28c85390f2e0d2c23d8835083e27023cbd7fb13cd14e645b847b11790cde34f86df0d0a15942ec944906060cdc9958539116e22a444f834b20cd14e601d8001007200dc2a9874b0f2e0d2c7ed85391ff51e5e497886511e51d2e49c88651201154e07f968a866f512418182ed0d3e1b5c160830f0a224ee43a58553125e0cdc479474b806e227c44d867d04e247ba2a9c0bb07560d2c7d443ab9272240419bc271286508fe34f86df0aa5026e12185190076000411f86df0d3e026c2b283370d0a16342c389ab11a602ec1d585538926019c26c84292706543a1d5c9ab048600d41ad89f5069611ec50584d71e3e02547d44337934228acbd897b713da11ec502409b8d3e090c04d8a2b13925ec4bdb973513da28144a4869911e9026e34f82430d0a23c436986d5093a126c249932b05ba4b2c1ad8337110617ac305809b0c590cde4d588d301724d8c4fa423f806a00e401d8a3710be29342c38337112a26dc47189890bce08ac1c597270e961e8c11f96710755132e29c90b480bb090c02e86930bfa132a19bc6850b0e5e3419b894f093a268a265c4cb0cfa23ca265c21311e51106268850e80bf00e401b82c10882241202ec0030a5e090c02e84cb00be2524a21884d13921a4c33d80630bfa1a4c01c80370ed64a6c2a785650db60b04489890c8997017c4a486930a320d0c1a589ed092626cc4868a050cfa09c44e4843f8842504c9b2405f939219ec21f8343069627b424989b300be281221fc2d7139219ec2fe869300c61b6c2b2890d0a9e1fec3b4888c80c700ec01b8473092627b420f928d289610f202ec2430bfa1a4c001868500ba0d2c97c884f261e153c2b288f100c624d442687bd087d018e121800300ba0d2c34992f9109a38a40308063115d110633e891280c74c7420f80632de10a5616086da80c70a54227406185fa249a02ec05d0bfa1a4c03189f500c22402031c05d137a19ec6da92fa80c319f4b1e89391102179cbf288b680bb124c35193930d0a1b5c16082d700ba4bec6da867b0cfa23e202ec039006e254c48c867d04e20a1c3b391e52885000e12184cb13f601740018a5280bf19649de936480bb146403397b1119626c44ad88db07d60bb40f285d92ff608c450785b52a5e2612001c9d70d26000c3dc91e52ea226c2001c67b0bfa1a4c4fd84e90006017402f806300c21964507952f130a17949eb86e30882210441c848d0f4a4c3c8f287d50fa6269c3a480050aa6519c17f81e68997090c4eb867b13620d2c2658a5325f221343b5888d123d132e4d8843f0f721ef496b883f26ca4b14507898509ae132c3cb91c0887f19ec01d8037087d26ce35196c4922709c4143488d807200dcbad465988425b32121c913111a179c01a8039242e21043a8822d048514be2ef936b0cb214ba4d6d3df0f4e4e2a4d3c03500765a824d1c2df0db514be01c803b0cf214ba4cec03500725e1200bc0172665266600b91129327005c78a498b802e59ba226c0170899260e00b91ca8a7b005c29e4637802e18da1cdc017073525fe00b924e92f7005c9aa453b802e14ea4bbc0172aa525d600b923892e7005caa7496b802e551a4b0c0172a15029e00b80a692bb005c9c242d9802e0b624aac0171cc903ae00b80ea9063005c418494f802e4cba4a5c01724c5250600b92588067005c019408b802e022a49dc60511fd24de59c8b2d08f62cca493c1e5124d07c61b081f0814b02941cf49318dbe5caa493cbf525563a82490c1f92596086436d491b8cce1974331865513dd1bde37b9780922f005c1c19314922b4eac0ce819520690e3e178838e921f1a8ca6a471f8bfe1c7a048c04d01211c4617d87108df3179c37c49098bce35fa39cc2f50e71240e2f096e291ff1a54b2048f789b2585a47ac67b2d5d239633c977480f70f9c03d40678d52019a1a6c22d0699237633e98248f9314943e448d58cea50f223dc5ff08f5233e33897b28ab3136c2ac48cb8d5250da461c5f71a4d07a602481e89173136c57e44b385ea12ca28dc5ed0a3522c62e2977e8fdb19ec8f3476d85f21fb21e0c4430781123e340876c844719f4b2440ad8dc259aa04dc40d091d006601d809a801f32cc000400b802e0e1c1119344800f0e940058723015a001c00780188123036404848aba1e246640ca8fbe914b1c2c90282732a12169c17148a1a5f6490c4a8489da0ee3eec0c890ec912f06347a248938d5a5b5a3d6c7ad1126) (ReplayFast.packedGroup 6 0x293c7ad80c91e012ad655a8ac501aa033c7754ac59e0603247b14ab581a203640658eee952b422c7b58197206929fe0c88f8494d33ec40c8907094ab050409a8fc481bb013c06e808a94a75284a4f8f80949f03440658eec835f06bc0d9808a902b17643388814949b3e248618191209529262dd85cd079929169b58679294529060e890b89473429451c90e485a304f4a7982d0920b1844aae8905166928f60668f629473062c8384a37808e3d0a518c0cd01a63baa090c027016903d607a81209457035c5154a2fa0fa06447e04a2d832241e2515c0cd1ed52886081812a87b71cac1ed4a1f8d0a489250ec1552bb1284e17982f7163d283e1b48e92941b16e42e483ca94170aac0934a05940a44f410390fe940b082410690fa93ff27fc502820f0402449a502c9ff223a081489f49ff84060844106912093f744a4100914093ef0504c17405d8d2a01723e7c30105fe2c62247c3eb07ea0fbc63d434d84e60d34bac848e8f3f406484081911e9d1c96392819b031e066479d4725895e06340c58f3e8557114c155401380261e7c0c58f46802742243cf8f68801b1f3c21b800d00261c924facc7919124d9464f49ef8402083481d49edad4e19b24f3d1cd1e4e0e948d749e38412083487e400786d2001a4f0cf371f96065c7e347d988fe1f64a2743df83ca0d2c1ef49df8bce08ac1c8860713be20343ef8841278218f490a49df8c8e18ecaa14817902e33724ebc5ff2a31274630185e5045a128c37486412f4e21024e5c4232802513a4e4c22d0bce4a6417149c18d3a16be21185ae83a7074c206840f10621504134831a937b19f4237431f8ad60c7a4dcd457250a51fa3cac22d25051dce2f398228ba317442e384d70f290f7e05d860725ee0f7c3b985b32a29005e0278016936f07040ea413f827e050c0a28fce93630554250479f831a1e7a4d5c0852ef5269e7a6907f0322405a4d1ca7704ba2c224d0c02d004e08da4cec5170a320d0c3508ae6932f073c9c893351d19207e1a5881f0f8a4a32493c029124d263e08c937f031606447aa498984e609d45d3498187ca2ae24b9c2310f2d257e34b86930d2a310a4adc4eb2149254e13a8b9291e70fd4479493f89d6402249cd0cb22e613ac8b74935ac424d4a497c05100a60ad2493c02704f524960298219011501a61388068915f200ca5f8339115d247e0ee952105ba1b6a0e1c1c303b5246657087f11aa9244e2fd85f90bea2d22486c67f0d062ffa3c6c78d239d24165bd83e7168924061798ba291e70f9c55948e38106022413648dba122429430b90ae80872f5c0218acc91930bc460f48b78d2e0a62457c1c30a8922a618386d6913f159414a489b84e61fc4a8b85650f0e1e1436d89c30ed60b044c0489594ba1ffc530488d84964fd2401c02f006209ea3fcc089010a12823acc7590a523fc23accff704fe457a3a2c2f5162d1c4633e85ac86870d0c57a8a7f14d206e617b8222836f06e40db87111326126c28386368e2306e40db897313261034aa841d3881e10342a086db0c560c6a0ddc1bb03fe074c3a294c4868729a455a834315de1c4456e8759152a1dd605d888c8e231d6454a81e50d3618043fc84db15a22ad408f8bf5069659ec401864b0eea1c421a1c759152a1fe4118827511360d0c44f8add09b6225455a8ad103be02ec08f96b106f60d54015802f018a04bc7a4489f8eb22a5413a823105f6486c3c3935b28a62ad244dc759152a09d4118860d0d4e59342b18029005a077c44a8add02c6057455a884901763d6244ac759152a0bec3fc84db156a2b4430380bb07bd22360f2860105f608c413a93a52435212606280c3005220ce04081f28eb30c0c98f8aef2e6a2bc43ac8af30b2a15ac53482f523351d6635583030e0217043fc86df05ae1d640ef82b7056a195cadf86d68eb31aac1818701156a17cc98f8aef14d208c43fc82f50176095c3ac875725364ac45fa8ad109b62b749b28ac48ff31fe4b758a948ff31ed45778a690c0207944198af30d3e512437f82ed156a171405d823104ea095c1ef875715a248143fc921b02b65c8c56e483394d21ed457781e50c0220cca9592d315a20bb41188275109120ce53487b515de2bc42b59767261e20ccb258a7e909321241ef488189b24b7243bc20d1ced219611882f705cd217e27892fd0dd1212605d8ab4906b54743ef44458d1e4a6c3f994630a9e111435c48118cea488a3f7c69f1d964c7cafa86d48fab021c96047bf8cfa1eaa1c0d4a917fa1a0c690432187020c8419e4101898e040408b47bb81ee60c23d1c0d52ba91e5e28c834b10911c96aeb83a50e491da628f86850cd91d9e0a895d88d431a842bd874b8d0a1b5232cc391003a4a1c2d396428a7306bc0ac4099813202d20f7c1ef0b02285a297c38508350f1601a8039007600dc7ee8ef5078a3f62285c1b1035a264a21ec5870c590fa6351849327250eae88d910b0a9243da19bc69f0dad0a1e175850a847f103ca0f409b8d3e5eda031c67b0cb1017e1a5940e80bb047c1f4923a8007000c297805d0136090c02f8063146e1a1411f896f13fd08fe34288f112be08fc34d851913be107c33d803b006e1fbc3b387b9050e4f8421e4063848600ec00086df0d3e018c34288f10da61b54239849b09264b2c1ad8553066e1d2c45b4337806e0cdc4c788af126a)) (q (ReplayFast.packedGroup 6 0x60ca6f42159dde313c27e8095042a0c0c6f942159dde039c0598c4f09ea13f404a84fb1d2a0c4c74d84af042a56cc99581051c113a56627931f1dde025427d84fd0c220c6c69b8e949d3712bcad9814d26565714355837f1d353bbe62784f509fa0622627c6110f2654cc24f869f0f26394c0738c4f0a820dfcbe79697060e1c0274dd6970e01313e24f87f9189e039c34f80951dde3a6c7454eef8ff2394c24f95b702fe1b5432a922109bd3bb61cb84de989f039c62784de9dd704cc09e9052989f133c91083d12df210b41bf8c4e8ae719ec2b94ed7a1b63c1c861908b1b62283a6cfc30b0311029e32986690cce029a295c52b1b3d28c606b8a309da304d40a090529d8b185c8cd47258b6e5e8a055c72501553b0e14b829322c13ae682e9043051e414a751c2d7060636ea74dc69f2b664cac016810505ae0c0c74d4dbd91b6098466eccdd0c2e41f40cb8fc094ab26c41c384b389a6349a130cfb1214a065c83841e3884612ca08bce8911b6062c51c8cb30c2e41f2073c26101ce078c08b849e8e7f3abc84590350332435a0f1c0e702a218441308e991d4613a427e84f52bbe57340a884a506fe060c74488db158a078c390873f035629541838dbc83c73ae44f381e29d733c4c79586171e453abe757909d03264092757c18f278d039e07384f51d47098424f4e9bb00a0ada749c6df263e1a9c92a856329ce071a073ce93062e039a749c61104c23a6424f84fd1c8e18440c480951d2a390c98f83031d2602d274ace891d2a3a6c30b939c9d4302540c44a5594aa3a2274cc38309f61f563ea84a69c0306347cd4df3a6563a2a52ac8db1be629540c786172315098613081851c023a6408bd5cd09fa0c240a88117004e4bcc2574e9984c2061470086110ff21e4c1364e018c22380427d84109c03098470084fd2b9a054408b80271b653806130815109420e1c6934db3818a3a2a693d1cd22a6185c8ed4c7b9ec2349c0c6818b1e81098613084f509fa31ec073c189295a039c0139687061212ba63dc261093a13d427d84fd0d3e1b7c0c480951b8256cc995845f005e04143b495cf18f63a54a7f8db31c4a06347004e959d12236c0c68fb098f713ec27e84e90dbe3a5437e82af1bfe3a6463d8617273a4e7ca7f82010002376409d8d2298f73a646ff861118f604ec74d94ff305600040fe8d229d374e8c46d4e999d1238c4a7f4e958dbe59942e094ff1d12236c0c6818f1f3537060c489ef812a3a2a4d3cdc10311106e1c1841a84c31e4c3fc861104da269c0c0879301863a2c995830304c127b66fd818b13de3bfc5079062934f18443c987f904da137c4f6861108221e4c4d38189016a009cb438a38934f030c0c480b5004e5a1c30a89a693db1a7c4d8838706160c5436a87010caa171426348afa43a22bc4f64e93805600a4ae7964c9c07443470190049d1b087c25d4e8b952a395672a8f590322409272ac18d03163d224d3c9a71caa06340c58f3c9cab3d6c0cb90269c770c2c380498f8ac65dca44bce3b131e225c9bf4585811657142cc802304f61da203cc585011501b603c806d1caa450a744d25721853a1e854818b20e93a16818819d1ecd295652a909b0316416a73ec0371ced28b65168fbc812f025c05a43c3aca20f0a737d6511cc909de25c84d2838b09dc0e294ae9ccf01248324e658b7217241e34e5d8b7217241e74e55849e447a590c0fb1641394e03a8071094128de0248a369c8302247204e4d80ea01c42524e47810601fc2524e43870e1674720c085094938ee4c7901e9c6f59b46e74a21829a2882717d53307950b860ab82e095eb40c48698199210d29560c78193204501e603c806c83ef0abc0fb456f8ade15ac65546c394aa2bd21bcc37906b51b0636086390d852bceae28af29c5305743e04e21974a5cf45944e1986da0d9c8ce4e098d560ada701c27f22d50aaea7c82ab251d37fe026804b008e3dd26fdc037007600d477b4de385ea2412562cac51bc528de0268a3695eb2bd47e181371f9d37ce6f9818f0316411a6f9d08f0326405a6f8c6112e5e0fbcbd04de989b6058a6decdbd026a0504822861720a12b1606b8ac49bc72b1406d80d31e05374601b8039006a3bd26e7c02b2d49071e0e382a904f537368a291970c2e46220f0c36303c1082e1058209042244526e0c095095d1e7e1488297224912be3cf84ae95fb2bf411b46158c2a241412e88f32e7a29ca6dec135028241326ddc6ab074536c61068201216d349e7a881912035348e01d80d91a4d294e0248d228e4b035c52944af895e1c947a5819d202902ae0558a529b53062c0c9909894ff035c9cb4a558276295251eca7f209102ae06d8a3c811f011c04780351b7202f4391825d015500ceb1180328387070c0ed85250cd935fe0fe956313fd349e1b48e768e4f082413f82d087b3249c0b140bd87b21c9c05e4d23809a012c81e420ba1fe082c8bb4cb399664242247c611091e2baa66ecf892122065c8254cb3a186062c8254c7b9f9a3f240c68f2c98d74ecc621c9151f36435c0c8905c8db304fc36c4c01a03a064c84a4bfd80522bf6016816295eb04f409d813320512bceae0816295e339f473d866c8f3f1c943cf819503263ce2577c1b108312b761788b2a859b0a4c1664ad1836206d4a994ac5958a034406c8f0e958b3c0406a90bc949f) (q (ReplayFast.packedGroup 6 0x6246e794d90d461b5434281dd2d2648ac475490f9d8a462a14fc6cf0932243c14f950e99bb236c66e91cc92c32584011955e9b031264028950f08a6260a259d63909520e0c1bf83d1096532d66c08410995f1844a714c4f809a011c7d34a81a27a09fc87d4a4f809a399a51ed6511cb928c6342858f0da928b61c18aee92ff19c4bc048af9c6637dc0c88dbe8fab038ca99428f85220a3c81f474ba39e536c8aa456f95da09745bf40358ade00d230bcaa504ba2cca2ebc13b1fd915c601b937c8a7f175c2ee834282e33be480241679d0e43aa07fd3c921e100d665a8cae8023004401a80ff093e054429f978f02e257340b380ff006a054424f96330c2200443da8e430a7e5e3c0b895cd022d03fe07f80110612512207fc035030600d40c2803502de00d400893e30b8217142db869f0dbe15c41e6872507063bd407f8e088ae314fc00893e30b8200d436f869f0b8a1314ae68ef5189e143c9dc80128a7f05e401ac03526560044b754167a52e004a01ac035012a059c260c1731d15059e0088167062251243ea416780221ed426095c7006a02543088167036a52e46de44c180220c2ca244107819e036c7c4403580221844083853f006a053499586ab0dfe12941bf8a3c806b041c29f8e99002214fc083849f12fe22bc3da8379146e5e3c098979509d239043088e43006a26ac10a874b060607e44ff8a4d0c2e5ffc87886131cee15c41b384c092ff0554ae38e94915f4ee42874035806e00d477d453f802214fcb75932a8a7f041c308853f1c82391c13647d5836a127a29fc0110f6a041c308849f1c8e390c06187d5115e14fc29948afaf1e5ba428747d58022041c24f86110f6a390cae38a8089831304710474bab920b8418d4617945a43ba2c2d17d0c2e45ba29fc3830a021f52172c42105c913067819130820f0044a248309002218449f184c1115e041c9fc80c3149e0622083c0110f6a130430893e3115e28f4a248107060e0c0c1bf85c50b6e244c176869f0dbe11cc71783b71e12062424e840902b638dcb54874b0d0a14fc2b2858f12fe161420e8a311e0224f4499951912a13c069b48787261e3c0445688bb104e2342780c25d26da223a717c61100224f8c26088af147a041c50e94de8e975a4ca64874a949f13443c94a3d8b8a16dc39283cb0a023c22518ca3d218128760bb8e8a842b28c452741078d3e1b7c0a68129005e041c0828214915f17142db88af0f26287471748af8a06141ca6f44c18022512418484c102ee22ba260c011115e56e49fc84c11def3bdc8754ed786da0d9c8d244c189820e1c0da89b08983004446f88af27c61714a24869f061e1b5432a81b502d6130425948af8022512418488ae94ab04ec0a08fee915f2954457801127c6171432a84c90d9651246278303265606242808116989f184420884b294ab00449f185c5115e195426486cb28920c4446f8a551503140c69348af802251241848c4f03123b5c28080110f6a127424d93e30b8216dca24869f0dbe1844181830729f61b544578a811c313b5e0089449060e313c3c9869f0daa0e1c250814d1c33030c7454c4f802251240da869f13620e1c6274013802642b2540c0f12ee6031401496e48be31b0c76b89ed2126427c1068d2283c32a043c08a6a81cf19ecbce401181ce05bc073817301ce07840088e4727c907860f0801101ce184474c8e190be213ec24f45f19c861a9c30685210dbe0f4475994250be13ace1e885ef0a6a5be4b514e9989a2127a70cc01101ce56f424f84fd09f6310c1848532945f28bc87945f1870e508a0f0c0e70be2135c5fe8dcf2b9e13f4274861100223a64ade93f9156a28dc72096ad1bf63acc37d86fd060e0c0c18486c3100207d472189ff1d1239dc0f08fb11c3206448374eb389fa310a6f3c309188517c624f801181ce05cc00845339d1228bc526861714d108563b496928023085407384fd002256f418385328023085427e80e72b7a004437e8533a7f2310a008c0110d0a194c10a84f509f6135c07386df0c22373cb4983d1014a17c4b118afd0ba5004634f86d5042a13f407395bd0d86127424d84f509f6135c27486df0c22373cae781d71ba214cc28f8de700221f0cc1581fd21da000473b8d2306c23aca299c2152cca039c34f86d509ae1b7ca638f0129fa0c0c1ec41d7843e2bccbbe96a30a66075cc154215842a1844784c7932a65032e06580d11de123ae47583429e070a4c83548eb91d6476a77ec16906350856073817301ce085425c84de842b085436f8611070e12844e680e70d3e1b2ca6389b11dfa3c04a7e83030dfa1fe41ec84bf1e065be41e4939924d53c0e30880e7042a0e1c4d884a113561e4c9f295bd1d373a6c5344f01897a59fa77ec6d113560c6a77cd16b0e4e443277bcfbb1de7064483b4e9b8c2a293210ac4df01ce12e410a8e6f8612349a6f9c3070da9085607395bd0f264f9410a8c4287bf0bec1ef4a6994d24392627c30f0da908560b480e781ce313c27e84fb09ea08546f986fb1cde57340a884a506fe27bc1e84e6f8dbe126c7378ef3012a3a6c77ac6cb0aa53a6e73780ff1d353bceae68e8a9ddf432c81a829321713a6e1e88e09867a00bcb4540ff8d0a03fcb2986d49be7313c10a815109ea13ec27e80e71be6382404a8e95acaa0f42704d5cd095d37ce27a84fb2cca) (ReplayFast.packedGroup 6 0x384c6d8813d06c22232172d20d0c1e174c229866314aa204c5788e0d1b2e3ac41b082e50911114e5c78c0926f62bfa1e5c3c928b21ba441c91e5264e24645f443c9981235dc3f88afe8437086c25d4395872a0f321ccc3990a8e0fbc63e4395872a5aea1e1c4272e4902be0c79198813f02bc94b809e83a312bc2e285b708d502be057845903a10ed62ec871286a31aa438141d1813e043e18b8de6815f027c18483171155027e057809f0302043c0bb8e0b1c62062c6fa410f813e07446f280af03021844000803b2ca2110c6d0818508220e8473d8ee91c62376475d80d7021e3b5c09d83508737196c33386690ca62df41cd84d283a302bc0bb81d08737196c2e486670b7211c43eb97f083a31844057809f0a4227341c3977d124a147c2e08cb91a6e06140c38e971cd2393c7058dd9303a074204fc0af0302027a1ccc3f50a8d0b6e16d8249049a3df21b3c367073206640cd8f4887333d640ce902486cf3e6c82e81972139027e05781770792027cb1c814d20be3862172c20d13f5027e057817707921b2c17280af08b2114c04f849909a6014435186e12c7e0e6ca8742e5813e1844208809f14721854659409f813e0f24365849905ca005c1b3809f05ca02bc0bb8499002e184472a87d485cb027c0f8c61129b1035606280f0813f0f2436586d1013e116477384990d46035204fc0af079207c42678177013e18441c380ff08aa11442cc86cb09c6183474941f1879207c422c86a30d961b4424c8ee701ab035418d41f1815e05dc74583c90432087c0578187158a05dc0c2809f0da2126451c80ff08aa07c47eb90cb211642d498c8a4083e3087c1e2821903fa02041c381f12462579a0f8ca5319661b0c4f685f12142427c1f781f08557057417241a1897658fa04fc3c90b1e1b2c24c809f002e0d9c1e484990d96163c057809f0bde0edc2a28017115e14cc259409f815e133c0bb8187030a17bc1e4857b0b1e1b2c36884990d460e1c30881a100a2114c22c845b01161ddc07882ab1dce114c24c86a301aa543c6c087c9013e183c2b442ab88b20aaa0d0c3a10da206841cc8e8a83431b0c0d090e521863f5c8658f07211640d43d1820d00921c8c507872d21b656d426543998bde0ed41e5839901890ed61da8eaf01fe255c27186df0dfa0f0a155c2ab0e050d9e22c845d1dce0d9a1e4c59f079202bc0bb81811479167e05781810b3e116438a90f086a3013438b806b0f221e841a841f1809a07c238ac611100610443088497015e200c99b859f08b611640c2844307420edc8e0879923ba455476b87148f3304ec52a8ddb053d1c5610780d7009a37ec38a87170f321e448d88351863a535c1a84803815e05dc51e459f815e05dc308859f1d121f563ea8a948b3f184451e859f031606443ea8f588b3f1844812818d0faa3d221cdc39d0735128e34984a2815f3b8405743ed80020ca4a718e5d082102be05783ed070e362c2cf817310060fb40579639029a03fa401c59f02e611644f746ada7ca12ca2cfc611015e0fb4aa5838720be58e42cf808502a205342ce81890d5a200c9f28e9a90072924a6f8eb28a6712ec93744b3ada643c21f6c80307da05f40b98a3c87db200c51b88030e96200c057905f08a214cc0aa816909660fb42634533900602bc82f811727ca14ca401c0af07931844aa5436781aa22aa057c49709320f2405786cb0da20c6c401805102f205a40d8808b03fa087c771950f05160d9a401c3c9015e1b4418d8169232a41dc0cc90aa8adf465483b819d1f7502be0578d2687db4d9c66e43c9815e1a8c24b86b3060e0c2c52286cb1b821b8421397332c7e540c2a98df702e6057c0e383c9061602bc9fc8e9a87932b1436186e10aca0bb4308839729be0f441e48eb32c52158c5299693288a3744bb9880303fa4f9414597ff149a29a493d83f907da0d8c2b7881319d137de91096b71d15370652286cb06161a8c6e08ee32a06531cba3889c9b831a8c52286cb1bee370422c8ee72a0537061858dc09bef3b8c2a94a45861602bc51b8a3d27f214ca51ec117146f11643a542ab8d521b7c1554a0ba146063c8c440d5a9f2282a003c0d5000d1bde2fb86f6803702c400d46d982761b624d9c5df148923ae34c968081eb04cc07a4777872a5d4a3a3c4931365087610e81d48ad324bc2b4411580960452089c03702250e9e2ff83a68913034424442138cfa084a399c5f51e2d151e67683e7195102be24b8611015e1044a718a3c86cf45e480790ab0f76445a0f5cfbb21da063485540af892e1acc308844308221f54a71841929b228b447586e1084e5bf465a83972442115422c816f02c2057c05786850d961b3c0ee831b1ba21b0c51b8215149a5ffc1068a2f060a0a2c167927b0eee0d9c399906b01ea400a057c45908aa49bc0578307188502be35186b306361b540e386c300de08541d08611149a5ffc1068dbf060a0a2c4c182cf2ea61ddc3bc97730e8e1c842a381eb04ba092c0578ef09b7f42e482181911ef923ae3088411145a125ca7187d50d46126447586df1b7e4b74381872506062274a87928f0d0a00bcb494dbf88b222721ecd26f298e0f62475c8eb09c63b72475c4e30c221f5451688eb1b7b0c1c45548eb89c618443ea8a2d11d605bc93e801291d7184451687d5063623aca81889c91d7184424b94e3145a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35433386a30a3e198432981c309c60e6e06a8edb01aa125cab9809f030a06040bb818707363684000803b1cea392c6ea8eb71c5a3644103813b009a0d84bf9445389b616220e8c163002506868df9507226d03560d086a303a23b2c18480d483a3068406a86a3092e0c5c1848453252e1c041a8855b08b207420d0c1a101aa14ce24b849909970c5c184894f00a2013c62143e58bca0f9442f44bb8cfa2f32251c5ed0b0e264c20580b3072912262f6840b016653dc319427ba6d6177cb6d884081ab1a8c06a827b08a6182c76597352ba65c44176846b88d6128c6408bcb09122d4a251c83702ba5cdc53044898bca1e02235c67b08d611c41e583b92f3511c613a8273173511aeb4c88370fda08c452e4453813e10e621c8451ae6605dcb984439a86a0f6421c8b5b199210febfd82f5301510e6a1a867b0dd620e496b8e6b13e90f665f4973d16e109ee06a86df09321a8c24b83d90c164b7cb9a85ed15b21144319859329fa102c4c995c5004609ea1ecc0d5013e5c6c1ec8b5b1592343417a883687b30354b8d86df0d46027c21c8351087e116418a86cf05ae4a041ec8927018a12ba21fc701063616dc2e2818102fa28b41e644398cf60bb418180b904ea0ee49ac8ae087970ee4b8a82158bbe0d0a0dccb3f1d7a2e120afcd9315d1035624c849708e6057c0d086352ae2159436880d5042a0c6c17681b90c6a1b4418d82ed092e126406a857f079610e45508a77137a2b1a21cc5e7045a1e542fe981317a10f2e31a86d106360bb490993d48373010c0dc8aad06eb3af41a1421583021eb428541b9921a179c11683b93026192c5dc837517fd0356ab886350bda18cc2e297f105ca0cf40d880b3005603520d0c1b90342071e04f8da719122b244e88cc8834306e404f8d71181234b457f8cbb1b5650d41168d77242e210441c87a519f64b5c34286a307164adc9b296c30652358490686a10af60b740d08542837306e404f81c71592179c4448b5a838f369c0dcc09f1a5a2bfc10a947f02b620e496b95052fda35820afc15f082206e432883e30d46125c209808101c6071c1e58439179a2b0c6418cc31a2608b430181cc887310e45598aa70686240c951936a887310e4a3f884110721e94916843f1782240c5f7443f9b56377c5bb443997623294923922d1bbe2cd21e5c473055a0f2c21c8aa1155e4fb4a3b44398bce222459789d128ee33145dd804190820104a5a43cb88e60c869e693d4853f180c2f4822d2a2e0eb49898641272906e60af84110ca20f8c35184970826237c932808101c6071c02181b9157a2ab4576834326d64a8c40441b9808651fc42087a503722ee45e3890317fd06e6021947f107248b411685e70d46604c0dc82ed02ee0c6c14f84ae838f00f43428883097620120dcc22d0bce09ccc0982e905da056c18d81890d9e154a0afc3e309321a8c24b81c70bda194420581b9084e133c1cb8c2b02b605cc0b4815f079e10e419e80250a823bf419082ed24050c86190804324820f2a21cc03d0ed258f4ae1432185da114c18d42e58b0e58ac4c941b98bda4d7c239832105ca2b642f981b908722dac56d8be305ee4dea21cc43915662b9c5618a7d0a321a4c33d8273087d10e62f3822d087234546618b550d265bdc17b884f0de510e65088b451782095617b87808373095421c8a65037229ea21cc77309462dba172c5650b0e264c17283bb9432267c4e38a03110e178c50842e584aa281c4838a271109095627682e50fce18f431c8254864317b49af847306420bb4229831b07762b6436a933d0cde1a14194804308722fb45728d751aad10e621084390f721ef496b883f26ca4dac67943bb8b0e264ca5d804313760eec50a445385ae150447382ef12c90c86190845288bb2dfc5fb937b15d9114e22986d50a8222644dd8a1507762792229c66f0d0a0f2c2f3822d242a604c4208bc7180a5bdc5f643cb868629bc54385df0f010eee2f38a10864315942c98587132652ec99c87f11255071e516809f038e109c615815b042a480c176831b05ae087617880b8842b30246968aff045a09cc980947e838f071c1f1809f08e6075c10a82d7043a240433e82e505e63162172d7c509d90876239809f07c6071c0eb821505ae0c1c10e8bf315d2316433e8908843b1b3c1f186a308e63aa42a982e50bde287cb1683b7077608745fe818885cb5164b47867d0cf22fea10ac6a30daa0c6c337868505da5164b478bf315d208b4c0941d79ac230246968aff2fde485a0e3c4990d46125c3658215038e087cb149521097607542f7857b2c7e008c016896101165a2c2e685c50766593c07681d70311071e51682150da21b2c24b809f06360bb40e382e50af6497c90683210dc2109c61581610832056c037898301720f2c963884b240a4da21e5cd2d24822bfa190c3bb0a320c846b08d2d15fe33ec1c893650bce08b42ff9294879309cc2b9432185da4b1c793911722a6212c11d92b115922ae49b28ae085cb15941e483cb06425d3a0e3c6cb1b060bb436585650d46125c04f83cb084e32d422a86e1185658fca718419298e071c392898e842b1b443658565074212643518497013e0ef41d883b702ee06140c38181099e37ec18d82ed079628c42bd925f0a8a005c25d95bb136e08541ab8dff0c1e0b942e98e171b8a368c7118e1f1c36) (ReplayFast.packedGroup 6 0x368e3058d7e9b433c74882823b228d32561cb8c949b2f54b46bf466587aa19926c9c1271d1527be30585ed12ae028214bd18b09d64642148ceb905220a5a40ac60b1029160e1b78582933326644f749fb8dc249824f6c9ed13f53646125912891e723cc0ca818f1eb1028605085d2857f0afc15c4d8b8d6e476a4adc95b214d360e8968ec320b936060a4874e877f0efc9324d7f8c6a53b43194d7d86c20dac75a455b874a156a6bbc5ed2df135d63198d378c6a18242cd40bdae2602f2696c09f0021344e26f961b09c5337618281f50d620aea662c9b7253e07723a7c129025a00b4082953087f7420c1fd4297852e44a2065d30b30361d3a064c0cb01923c1a128ca9b14da094457c42db85b6451c891824f1f1125964b28f2499731a8cb0a846c8dbb124c36e4cb581aa1b72653d101228608ec78c4c958b1e4c14bc9479f86ca0dac8d245d78aae3692147c79f051e413a09ec13d0282175a09ed0c7027a3f4a639c66b08d930060008dd31c0a56347674bf586c20d948d546d995922faa09fc6d9027e2fd25fdca77150a00545384bf5a18a2df609e81411fa1160e1b2836b23390fee1b783fb26822df224bc499092e022a03cc58300f12e865758bf723e62e725c7c21f03a92df61b7848c822b033408a4afd82ae1282296c6990a59205e94d85a5102d2916335841d06961a6498e929b14892bd657a8c7307ea335257ac3ef29052bc65e8801517412b265e5801517352a9e11696c2933311d44cc434d869a1fc254ac68b0ce228ca332c3630cc91c5e38b8acc887b17ac21e4a7f8a321804a0b435980620d6217ec69505f9294e338867d17bd222e34e888a902b17ac31942fd8c0a0bf413894312ee120362f39290888b0d2c4208445107d1d7e61e8cff002a34d21a6c2ed06991d266b1801518a51c7668791f3186109062ee825d04560902378cce3002a308a30ccabb23e62a2a2a7c6710d710fce0a594fa87a71b6cb10831a868f107c1a343adb0160eb21a3c2730d06529a192c6f10ebe520211ac6850da5079e28c85d90ce215ac3469781102a210441f930f100e1fccb68854f0c325b2c35c8201068e0fcc1e981450e3a20341928749046208d400a81e68e670f9c3994a498a2e09ea222d30f263a291203ec27100f90a36b65828d08892916b738bf494330bdc50c4a418cbe1b5a2edc391252a513a15fd689057d03e62ed80f8874f0d2c1d34a3d913e5a6a51bc41f299928b633e9740897719ec25d48218d3a09d44104a19a916481c43240bd872e56a2023c047017928362de85c50c59243e32a865d0da922be48791468f231e4445790d493eb381c0c58dee93df32fc2418cd693db080c10691228193032c0648f6a93a300041948a0c938f431c7e9827f21612666665847f197d240648089988f33021c3cc40a381462bf24cccc7f090632524c7c98f090611d45ef498f979211fc5ea488d911a42148688199205d256e4ad908a92cb3c1c2758f228f1b1e3487841c1838252ca415c82b12ca4342057c0af21e12596415908503363d924b0c04d008e3ea23c8c8af0f2124d62bf8da492571a9436b865705751c5638a918c857b007c011823705792496492818f3041249684c81951ead22be4578da9204124662ec8ca6921b1b34363866c920716fc2e38630920311fc23a8c8a91e7422c7b5819b21ad22be0c7818b20b12266aac8410911b4154600482b905642540c68f929057063c0ca8f52902746640c9907a90132f045ed806117e120167cb905903224352401c20d14fd10e621c8e852e111fbe55388f315d11f5636d86d70d0a547a3e4c5df2e09199e2b282c10ccd1ee633d86f68f4719f413992488f3301fc20c4791a1120664819408981120204209477785e22a72396c67d0cf62f5a1d1c6a507451c8e17c967682e347148d38171086e401238bc25d16bd1c567d9819521cd1c4e07480968de71bcc241847516cd1bce5ae847f16a11b0e33d86790cfa2f3a10ac5e7042919a616a82d30115199e33b86388cc719c4a3646398d1620ac35d452faee614ba30ad2050e162722307c6550cba1b4a2f8c9930da5173620584050115172604392ec8b3f03a404c42e58b220b92251c591094516667b4819d2065163e2de85c50c6515ce181931f1b765af415a45699e6e092c7f145478c12151a2adc27f047629ca2a3c1c3277d151683a96dd2151150e835907d0a92410a299d1c123ba152489c403397fa373c081803288d7179c116924887db0fb457a44398872064c0c88f948873415c0ca8f4487db0fb40c9818b212d0fb680f818f20ad0e6e1b18369233d034606890bf01a63c12068c0d701a23c42105cd7f0415071e1c1961e83870e1c1c1863481e70bd411140d581e603540e3832b0b8216e424c84970386114c26586330d46035432986d5092e55cc2e486690786116415d8305063624d40be81812b55070e07986a301aa194c0e386d50b26147c24c849703861fbc2c4973505da0c2418584590b72170431980172ae6147c235848915e614aa0e3c6d11cf1070e27180d501e614cc33386a30a3e198432981c3073503ce21c80d50b92125c1e184db01e60fb43d6899881e7035421c85c90786136c07984cf038d10e606a8439062635f221cc49701aa55cc2e085c90b72194c351809f0a86599418384390daa5fc4bbe95328a87)) (q (ReplayFast.packedGroup 6 0x35845f6886d16e901a61388a3d00d10ed6268865913b60ed46a88c88876b05741da49ef85ae1b6a4edc5e5071a057417c924a8cb3196426889db13de32ec2ec85b3977200760ae867b04e61bac00e88390b664d2a4f7d69913b732340ae89db292a4f5c41c92d72d8e33324edc6a505ae1b5c34280428cb313444ed8c8d183e09d40ae865918f9276eb4c8c3b2cea09d49ac47c18f8232323dfcc8d17ae1efc68349d18bc217a41a149cd96a25fec65f46498462517c324941693072d7c00a8b2a92c71a641d3493b84521652133c20d04ce0b3a498c10327664f2c9ab4925a99e12ca356c6ad01fd24360ae924a800300044fd48f3800253ba467c001198922de00089ee8143000405043f380020fca15ec0010579226600088989007000448642b180020ac22cfc0010b3d00ce00080328faf0004ae847c3800253ea04cc0010131154e0008552854f000415347bb800224c23dbc00113051e56000950e8dbb0004b5146bb8002588a336c00123d5198600096188cb70004adf46538002531a318c00129f1174e00095028b830004a7e40bf800202fa2dcc00124dd165600085d28ab70004336452b8bce179455645239842148c6644525969a2c6c00a8b408a4732fc665828d198d0a569b681e50aca0a5445b45218402561228fc12f025a009c03f80c08a0b00ac6d9448b84ea068a200c15d12750f6e2f5863086d74b34621433b84e20f7a146c6712f0220fc3f985f50ad60a34467432ba7ba5b1a166c5f52ec9096e23c91c884130bd45c841d9848e5e020e9c68b0d75071e0e389252112066c7b441c7924a43520bcc20d29a5044e32b8a4081b70bb447940d58dba32d2065c1b703a5002e09b800a806b05145be400f8282200a006c5e70f29002e10182cc800f08243dd40019dc206040008177061238c4705818f1d4d00060c2800d000e00040c3800b12c6506c73f400d800e002c000838728366022000c5c10b720004317800c8003002c2e0851f0b7214842ca86330fae061c0c080db0016148428f85951bb617042dc8633290e087c0fe8a010c22000401d8d7d1cb639ecc0e93a8800f061400380350a021414274851f0a4a003c3eb8d7d180209a419581d91bb605e201ac185000e1404282800b000200ec2e085b91bb6003c206862f1b52602450087d703fa087c6be8e5b030e036c6dc8741000e14043eb8d7d0a0a13a46ed81770356044a007c5010019001e0c389d10b82001c00580010a3e16e429080cb267618b47748ec91b2a003c1d280348197061c2e080070b7253ac00585210a3e165429281db12c5001e0da8185000d003600580010652375c006930a800f061c274800b0b8216e40e395990626032c6ed836b0016000428f85211c7e16541bd86110656300406a8e251b0a37546f7800681ab00041948c6d01aa096c4fb8e82819718b406541c7830e147c29281db0016170428f85b90a4218cc2ca89628227276c089400d8016147c2908d1d001905e6000803b1c62379c6368e76806b00d465640d581aa37bc0d587430f3a10046dd40d5800200ec0358e770f6e1004712400d8016147c2908d1e80170f6c053848b001601d400689b109fa3b6a005c00d07b60554053800b0a0e0e0c250400b8cb6194c00581c70da9002e1ed800d0da2002c06a848b02f205f419d448b830200321edc1c71cb10cee00083291cca39cc7478e491d82363c2ad8dd2838f0c5400640d58cb6170428f85b90a42194c3198dc50da9003677081850019029e24980d4801b003419d850101aa122c32d85c10ca61b5405393e302ee0f6c0e39735265614aa0e3c5012f9e071a053c00d0676140406a818702ee0e0c28084a1014e053429189f51c59148e280949b038d0f6e280851f0a421fe4ae5433b8676196c329848b0da90cee00683db02ee0cea1edc5c10a3e16e42909599043e18ccae5433b8916003419d85210a4636c406a92a118020f6a053c65b0cc21284729814d014d0f6e0008e311d92393c6ec8e0b1d2e08241ed95b48677122c00683870b8216e4319833b139a1f0c06a84a08f87122c3e1800d0a42148c24992a11cb6061c507448b82ee122a4b1c0010652147c6d6448b801a122c280838301aa2bf2245c00d0da252c429085231b620354950848b030e258c57d8ed9141f000401d8e311d9237647058d950276283a4b1c00d0da217042dc862d0002147c2908de51c9e3ba42948d7312c639826d8c00d09ea3b92600cafb1cb5044e7138dc31bf2375447e8112801b194c32d86d7001a05bc0068c0124fa38ac702818b1bd930060c2800d9dc252c44b1800d1bb6196c28f85210ca6061c18383130da6494ca0486111cd2012c73d8db101b6000401d8eab1afa559c9fa40db98da38540698d84801b0dac06d957f180205cc0064c0181b61acc60040db82ee0c4c06d8ddd06d61acc32d86530da655bc11289cd2efa258c4a094b1091637046e340db98da389406d8e149afb35f40004def9c1e07fc7084de79c9e07fc7344dc79bb61acc000803b25d639dc3e98e271baa4d226e0c0011b6239c46fe8dc68677370419d82071c710dae000836906d63afa6edd59b2b15003635980011d9e3b046e9800d1b1d375600083291cad371610f95ca9b830cec7364dbb9cbe07fc7224db1840e080471a4dad9b5a60741a14da98b8216e43178ead0c65) (q (ReplayFast.packedGroup 6 0x15941f180cb042a0bb40f680430c920dd20f6c6c3042a1bac41c922d03da08763ed821c83db1b0c10a86eb107248b43ed82f2838b039c26684d1038a0ed40f6833f89a2091c19f862d02ba1f02316c68b0ed90cfe7148c8a83db0a046888d0b19020cfc2fe85e503d90c968de8325197d186664587ab1a090ed61da86c3042a087402186eb05f220e40ae8642838b039c07c84d1099a071430c84b188420c7c38c84b108421c6417b862d1bbe4ed43c0462d906e2a1230cc4cd09a20ea62848254838b184435983b505ae27bc00181130aca0854179831f038a0bb400e883714b2219c1a18a7304620ea20e2c2d7063618840e245b388420c7c38c82f9096218140ae883711fe2b5a18fc52b063d12c6b4c8b3c84ab09541ba83d985f2198a1bacbed2e7a2dd2186c2f70cc509566b18beb04aa2dca0e2c2d70ca219eca57831b126a189c37581c50b2a20e41c493ba85e70f6410a867b06ea08c417a92150772604c41c8645130e2fb207cc0e700d20bcc12384d1061a12c471480f9165e0bec60744b1899a16ca186c4d109620c3427b92df0d1223d4b4c8c0d1512277c58c430daf620c3410a8618861b182c2f5952d0c5a15941869699181a304423d8c18861b5a6418688f489635ec426684d1096213dc207840d0f6a030c1ad875f0de20a347da80bb08f23ea41a58d5a8963091cbd886f70db212c46098c4b1b562a4237bc60b0bd62054a96862d252e538437b8c3d18a2308c6268b1f08f20d2c05d8fa48def091c25842f381ce01a426684d10b1213dc179430d8d3a1a6c64842f38a7a1b0c99282ed0b125ec41868565042a0bcc10e8e2901f10bce10a82f30c335a6437b42f388e20ee41ba406985e61864034949518765ea456646198c320bcc03484d12d3253c230cc4cd05e601a43a48d10875b17ac49d42f380d2133426886190e3a1ccc61c82f307591cce8f98c0f256a30821d6cacb1996322c2f3822d0759186603484cd09a21ccc17c84210cf61f3c41b86188e6719ec28487330d160be4a2847cf882e1c64322869707722a6a399cc5112122b8a324c64918fa2cfc658980b04f519262f292c510821e94b0e832d170a33ccc0596da8c8f17942ef8c9a852b463c8c084371fe901a607384cd09a201a414a461b860e032a1bac375154916ce6188523af522b0214ac2950a1211c418280cb12ee087433d83b507b2284c3c083b914f50ed61f484e6852b3444bda8c5281f320dc550406981ce0c1403480cb0a2101a626884f700d258342bf83130c6901a603480f9084219ecb4c87cf076a20dc55440f985f220dc5508ac7052a2982034c52b01f2108433d9699119201a459f44298ca21a8c214852302961b6c40c964f11e514262f385e515490f665998b6d14ca36ac585430d861a25aa1dac693258e105c4268c0d290a2ea2034cc1f196e01a45dc42958c0a0e3428c92c7109e2134425930f0ee24ac467c8847151a192c14a431fad3216ca12dc983172103e661d8b5f11f62f5a073c0e7076a03e412d84d1099a327c2f283d884b7176426684d100ce5bacbf389cd09ee087412d8d35191e333c3998d3084b7096c6508c752cfa327212dc31f07ce096c5b989731ab50c7e671831f19bd08765a9973d179503e607380f9017213442668c9f0bca2fa447d8b7081f3039c1da84d10c361334268821d01f112c600a84adaf522b8a07cc4d1099a03e4258828d0de212b46098015194112b605d838b07ce0f749b787a8851b2c7c00a8b7281f30a046408d0f186233fc14697811a162104353860d01f2330210ec5d9043a12b42848647175e23ec60946478a1217e4238867b0bb20e2c17a82310f022e6c5ec83df083e1a745f39529058a145c5f24509963e14245b044ad98462d0c47d8bbe843b30c45a988fb1795039e1da84d101ce0874323806713aa4eb49d085f3095a1f7c3f193130c925a645da80f3167519266448b5b0bca1922323c4d10172186ca1583eb002a2704681421d81ce0ed426885d9043a019cbf382470c8e5a6400e8bad176e2ecc9c48ba88c8f176432388f7965e5cf45d54647848e38a210ec3b509a2087430dc4d90d521ed428882eb0a474e9c1bb9613276e10a210ec21d045f19ec11744b18bf217ec292421d876a039c268821d18fe303c9948b2e843b0e3410e931f05da057425887df0fc64d6c989861b0c7e19c49908b5c843b0e3429183e702ba12c43ef935b0c364e043388b5c81cf0ed426889cd11ee191c05c821d1912039c649421d843a02e42f289db0bca19ec00e979d17b9276e5ad878117a523de34f84d90f6a144447b82eb024e4e9c0179612939b0b5c4f797e706065e7c18d86598d0a238c9e146478bb2134432386590bb21bde33d801d17265e745d646599756303c47d8b2e8c8f0ed434f96990bb219643d492b1108e4e3432389cc8cb3186c32c863d0fba211a32cc61b0cfa2e5c5e4811f05e2546a30dc38d0c360f9c2fc83dd01762c744e08b508c3730844e08cbe876b0ed4266861b1a1a134464f85e50cb20be437b866307d51bde37b86a505ae27bc36b85650d0a3af46aa46f78cf602e4bd48ae08c3719641da84cd0c360a046c4461b8bb227d433d97811082201c4ed82d713de159430d825906360bb437b49dbaf0220e48f28daf05f2276a4fac5f705f2003456049dba5aa308a32cc4cd076a) (ReplayFast.packedGroup 6 0x1c2440c40fb8302454a06cc0d9034a29349fc8cb281b3455418c82d9032a118c8a584650442063c8a39601037e036493e8fe881b306347c4914f01b213ac0fb40d9a29e03ec06c81f7a77245320dfd14103fa27b410889e3037e07dc15791570aaa200206cc0d9006e3b4a0cac195229a4ee47c4818d063342440bb9152832b0884094807f0632451c0c7819521224f947c4431985b2453c1b784eb044204a40a595cd025e03ec157912313da012c06c8e7d1fd10886081822085ff133428942d9a2aa56f4ad98221a122009c0c680c51f1103ee0a08135027645048258fe901f6594a0e2c93f201906be275917082a70f8c91340eb89ea03e2072c62b0a25032e0cb96c680bb124c351805d12de19546ce86db0196186c31a40cb8196124c02e86db04421a8c4b786551b3a27bc16f80f912f6206a065c49300ba1b6c18c849300ba1b6c0a986352876103420784ff12961bc49b082d908510176072805d0afe16442c997b1092600f432881af038a08fc28985410c4a187c0658113013203ac65c835705cb00c466e41c58b2601742c881af0afe0712075d27d00660622072c5910afe1d1c19197ea80bb00f41f48565092621e4bd8805d00a21a8c02a846d0cd610742bf80e512ce25f44b88693082e0bb417f902d12590396249803d2f620fa42b2887900ba0144351805508da10742bf80e505da03ac42387df0fc2270c42892c713a61ffc51440eb940e28244e297df258d039624981b510f20144038806f009e16442c98af3095d037634d87d680bb26344f28a150e1a28ea01ec33101d600f420385ed093a0174bfa80b305c90176075803d0b260174059895480bb0f1c075803d0b26164424e80dd092611cc072840709ce20f44dd89331336264402e8994907b01546f543c78d3e182c1e38eca905f0144745451b8d3e0c2476540e581ca03ae01e858709a2146a072c03d0b0e101c07280eb004a13449f884932bc25a4c4979697078f0c2421a40eb81ca00f42c98407016613444ae40e5807a16442c980e5035d01960328f33086e46e2072c4d1007a01c4075843501ca101c172969681d71a9401e85910b260f1c075882f09265784188892e905f1a941e383190dad0f1e01e85910b261b2c36681af00a2014c495403d807a06dc2038a0d09a217b41e38075004a20bcb16833c905f008c03981d4807b101c50684d10bda0f1c289882f00e60094011969303aa00f2417d78d080e1344289849d0936253a38fc22b0e3d206e36d83190a250d1e34e83468fb713643b647d78c02079494e47cf9efa0a4c7a447c19236131a3dfd3b91d151ad614d86b508951e5e013812e8c7b09d4118882f0c7a0574be4932110721e2437587e10b4a4bfa3bdc15d072259623bac49300211db607c850c8e93079484647338e362baa38ed72d085d1c6e40d82cc8def4e0c3eb423d8bce4854b2b823c8de301449c746318c6204ba25dc3dd26b64c1a166cbcd2c8a542441c91e5059a346c17c86f0859b5914a848839245a12ec37b8273158608b4a1792491866056c16646f784e65914684815d097649241168ac2859b0c0c1c997351a2e1aac1818d01262e4c7c5aa8bcd1a2a330c34c834b059a056c11882f50f2e320c61591fd148a1e12166ccc316aa02ec181931f1a2a2f34b9a8d170dee08c417a827303464f6c08c87870ae64c3c16b82cd15d51bde6618b55034a08c417a923f249a4f6a378d2d51985047634286a30af6047422a86d28d870bdc14f46638722179c553883924291926338868b241d18de5d68637192e190e17c86419b32229441c920a8c6f18dc5d69735192621b4598463798222eb433e97a9154502864ab80a08c33146434c8a37104d16ce118869903ca34622b6d0e9214e12c60c68fb6892b0fd41f78c74892309d458144019f7243ac0c690a88753124424a894e867f13342688179075212c419f43b58f2215b40e343758ce254fa12ac37504aa5cd4b75832589ea039a18fd5ef2d0d02be05790ac84ab1334268817904aa0ea42d98325048e16cc30c42558a56095418f87be86eb03e427a81791c8e4cac35642b78386368a0ebc6792f5105e615b80e7076a0b5c27a96eb0516124c28084e909a213340bc81d70f7e34420ebc2b701ce0ed427a96eb05ae134426684e90a02124c145817903ae176426684d109ea5bac1ba8401003a2c5a200c15d0cf6176417a87812d3e2ee20bcc6b3080217dc87891cf22f603640a081ab0e821dec16582cf0cfa08440bc44018e4618dc6868d0308022d6a31bc6371a66324c5b2815d0bca0e3495686412cb518de34a863728ce212c958920523fa20f45f446378cf62dc43d58b3a8b5708c48f1405d883e4b8c02e87c50b5650121dac4cd056e039c24984f5076a1ed400880b90c5a18dc5ad8cc90eea349231bd43911e918b66998ce11ab2605c5b843b5856e039c249932b09ea0c140bb879085e70bd456e42b7838a15fc17989ef038a15fc17982b70a02103c20682d90db50bce0e2857f01f2140415bc49b093a18da10ec657056d07b61a589ca838b071427a849d0936124c280894f0c6e1594368831b05da55c426884cd0d8608543758839245a16240f6821d008507b610a86c303da0c7c3758841261e0bcc75e8be50f022db2179cc75193a209c64741c581f21a949c984cd09a25cd40e289ef0e36)))) (q (q (ReplayFast.packedGroup 6 0x6d41d689bb009e01440da8e8b02b624541d697d310964814996887a80d700e40298d5f02da01acb7589a9115a24cc0f2913880d726bc0358d5f00a6008400f804f1352002c0ce819700ee24cc08f89951bd21d244564077809e002c6af89a900a6014403980751d460c0c456859d136a15ac03b419d80a241740ce8303126506766af89a900a6014482181e5115905b601c806b00aa013c005866b075a19b42ab80bb061e0c0c9ae85328267015402980512386475c223854281f7015402884d90f1d01ae6af8055009e01cc03a806b0d66167417a88d911a215ac00591c323a20f54456406b9abe014403982f511c20bc475188a2807310f40ce803900d63b2c355893305f622b2035c9bb060222b201cc43d033a00e4b0d932525a607fc0b68ecb0d56197432f86df0c2201c402a8053008a013c028800b20ba462c8969187019e0d8c03583fd1ff21ecc01b813301f636e48cd8203085245820ffc07100ea135c4ca89b5133e129c23f919082db0e84992961b073e265201cc19d137610f48c58055230e013c00580cf00a644b4028905d033a1844022802300e600e4a96973f1ff200dc099816d0cca07fc0ea910482db014482e804f001646640cb909d2412465425c8a09137a241a035c0cf07fa1ec439081972bf642740b68f1c8073009403a90cd220a00e419e91828073014c89681ff007201548c3804f0016014482e8045063a01acb9f8ff880d70d8c067813318d201ac332867b0f4211bc1a7466d809e002c02a80510cd9067621e8055009e01440058557033a19b6b94906a8aaf462c1ea9186898b145c28c8a28887b131431d855705da19b4305843d0cd6013c00597350612036412588cd1146075c431466d8c1610f44d285df0cf25cd449988ad04ea5e1a335c04f00160154029913107aa44ca2abc4c50aae18ee4dd804f001602ec473455780e601d46af83091b450eb602780550f36002c0288a6903220f54835439f803e00941cf804f00160eb4290c99b017623021d6c60b1abe1b7c3e387ab271a26d4521863b0cf21f7c2ff96df075a28d2262c4c50a42155c02786058176002a2abc2ed0c0600344314533a2de0f548b4452185da26d4a3d884b0e164dac4d2952d135221ec2fe82ed00191316176805500a6013c69584c51bd618144d4884b0a661c2c2c3936b1349131602a8d2b0dde0bb4290803d0c0a212c262861b0dde00f426280551a560bb4302884b256219ac2ab89c48cd74d9495985e710fd186e4cd8f7f1321148602a8d2b05da1814428870f10961c2c377852100ba186c273455580aa155230dc05d00aa34ac176860510961c2c0128075099a0ce44418555a6d646fc4f8935114511486377852105da4dac27280551a561bbc012807510f20ce423988830aaa25e48fc89a48c0b4bec96a89a88aaf1c2c33d8f7f242a22122aaca2514360b343e4867b0dc5148626987ac89ff0154028865f18e513f640584a8898b133c3d641d1809e0144010801f03a112ee24889dd08fe26fa248d7e108ea27f2232c05500a61824b1d44299006600220bd3cd0dd110462bc96b081d303a405a43f184e612421f4c8452c050f9e34196ee87bb135c26284c30b8a1974a9143c78c1619b21bdc6052de50dbe2fc838b07ce0f721acc603017612ea18cc37929c21b4a0ecc0bb0c0e50b42908256814302841b78beb03b2135cb7587b5162a2e94601823105ea180413a81e5178a02ec1ef825717be1d5cb55973083b3302c5e282f90c060762050c0a1162907660068a84814302841f5831903b2210457583eb176e0fd42fd8231178a104476396de86332a141b78beb15d602841f587730632302a050cb1506de2fac05083591815028637091ff0c165cd4b888ba517be047c1788b15178a028405d8f9b1e920c2438e812d0b9218ca1b7cb1504624f4c60582f506de2e941819735178a3a941f585d92ff50dbe0ae91ed0f121f84a2b8bd486b31dcc542433190e620e496b922d0f990c6626796fd17be2f5439b8bc485b30504167c0d710ed0ad63588d9d0f6d088617c82f283fb0a5c86b413786160d9a083d0d71c024272048c10323e9002e00580911f1903d6187836681230c547b5800b1f1a01447a4830703263e6a005c05300a23d243e7800b01225cfc07a8f368123008c03982d90121002e0288f4900aa3eac03880750886111c7db8fbf03fa002a048c1d51ee5002e00580511e9201547d584471f6e110c02987cf1efa080c09b807100ea02443be84a50d660b3a005c0511e9201547d584471f6e110c7268221001601441608053004a1acc35282bb2e7e195c79b86d504fe0c647b994c91f45002e110800b020d024602a8fab1f620d8c02980510f9e215c7a48fbf088e3edc7be8203026e0ab404892eb1ed613f44a383f11265041e02980510f9e23ba005c0511e9201547d584471f6e110c7d88e4d00aa3eac1b1805100a60b0415a8f491efa080c09b82ad0d66002c3be8855020e4baa18ccfb100a2014c16082b51e9201547d58f7d040604dc156803b0632002c3be95f7020f024408383111ed50c6602882c100a60aec16c8e8d1ee50b6613f973f1e6d088602a8fab00a23d242238fb700ea01c42218fbf03fb13ec25040f58e6a03d20fbd05f014e1e4a07dc04b27f9036606c80fb218506fe1bd85d70aae0d620cac6a30dae) (ReplayFast.packedGroup 6 0x19f429142038c862f2a100cd99248d07fe03b8d7e83cf118c27241d181c602fa075c26b0195002e00580ea8383002c3b641b780161f6a0d7c00b067d01a600580688343002c1d440f9801603e20cec00b04a905e6005817880f3002c03c417f8016125a0bdc00b0be105b600585cc8267002c3344033801600ca08dc00b0945045600581b681f7002c28540cd8016245a065c00b132502b6005898a811f002c3db408b801614f203bc00b12f501d6005853a80e7002c4ba4071801625aa037c00b12b901ae005895480ab002c41840538016022a028c00b0a81013e0d7916c8073463c2759188804b41cc81a84eb20e1008ea9c93b0804317e40f3401fa08644c422391348017002c0da80228017002c00f8021004a27a2010d3d300410096010800b004a00e4035801f0dde015426e808f2381002e00582cd004a002c33d801f13d6107c010803900d6286c2fe85190d2a5054485400b803e00843778e5300161394029400b804a00e4035801f00420f8c037804f00a201d44f986930826133c4df800b0cf60d2477984f0804b009401086ef003e1392012c01f0e6612ec03880391af2475200fc051003e013c01281b50965009602a8051003e11a4038807509fa0094010803900ee4bec9218a1b00e6251a03bc0251406212c7bf82cc804b00e403780750832008401287e90fce4ac48f292fb00ee182444940779412487c4d4402580720154028801f08d211cc1f1804f2da613ca00fc0210dde008c0da84e3003e11cc01181b5034a008401c83e300ee056c01284f30fd21f9c90291e5240100964cf82f90c060034443401f80421bbc01181b500aa01443e584ff015a069401c83e3003e009406586e1084e21e415a88a110a21ccc38784f0819700843778023036a138a056ce9f09c5008e011815b2606008203bc03900de01d4a82841280a70154028805323a901ce037807508ca1062035c06f00aa01d4695841880c71c2ca40404585de18f2010c045004218ea023c4cd07b900860da806b0042026c039807100ea01bc5798023809e20ba010c06b00a2357c0398ea3036a00e40378075082a134402380fb1abe01c40378021003e008c012807300ea2bcc26b850d0eea28fc4fc89591496605c46c404780ea00e4037841509a201440da804f002612bc37e804700c501ae03b860b2e6a5ec401c84071abe0f8c065806b09ae5edc26685d10fca4b4c056868907ba18bc176838902b6159406689a913e6223c4a888d10176047c116848a819b0334ba188bb074e22b2066c933074e24f2035cd5f019a357c08a897d0c6e21d44b3806b114e179c38f41158bca046c0998115115a265453f87df2719045628c85e50bfe176c08a9777127904ce0278051135227cc4a888d1023e181c05d8d9b0bb5046e08d88ad045621ea08dc04f0c0a045645d87c711c103365048885133625c42848943118208acbbb40cb80ee182c01c84070dbe01bc00f8023004a01d4314830925a61ebc11b859480ef01bc039826d00ea00e4037841509a206d403880770a1a032c45c9632819706d40e8407780ea01bc0da8071009e014403984d715e601dc18384ae80ef01cc26b807100ea01bc0da8039082a134457986df06361bf415e8063ae7e0622029c4b52381011e36f82bd0071011601c806f009e01d4005863b0dbe011420c84130c1617b426783b1076e165411480470a42357c03780750832220c262805313a626444e7936b0bfe0e442ef92b880a701bc03a841911060eec1f180770d3e013c0058053134a186c2ef87e9279e5c2a029c3e300aa01449b295410fba1f8496b84730f3e12143de88430fce1f2c27886d3122203640d2804f0016014c028867b00c6485408a8dbe80ef182c26f93e2808f01bc01c8075082610642f6860b0dbe01141d8859504520edc26783bf1abe0f8c0388733095201dc48880d90196033402389bf13221f644ee40478072013c00583e300aa014c028849120e644d48dd9541235a3c94125820106c2265408d8046819b01544e28a0913d2266c23a8530819701c403a84a91abe013c005805500a21aa4236841d0a42032c30d8991136a1fa49e840cb809e002c02a805300a24f043ef87e125ae210c3f384f109da06940a1879f019a274c42c80cb2ded03360d2804f0016014c02893d110ba1bb4065cdbf0bce045203bc06f00ea104c20c85ed0c161b7c1d88595076e357c1f1802315b24c6c0e080770612586a03bc077141227cc52187d9135101de03880750952015402991d700ee12444df407780aa014c8eb912f02660eac23f85291ad101ae31b811f12590116027800b008a267c05d88c6808b357c01c806b00ee394c4df91d3090a124434f8055237e474c1b28053226e27cc2a4854b0342146442d804f001601bc022807508322654488861127260f5c06c89f10aaa0334125820104c6177ca268239108101de027800b07c622e4290805120ee013c00580770fd221a203bd2b10196186a035c44300d601da047ca090696266a03bc04f0016264405d88b480d711d472991d2807300e4035807714a2190c48e407780d6013c02880770f5a023c2598d471d15023e03580770f5a013c005805300a205ac0bd817f06ce0984187831113da278406c8eeb02da013c00580cf00a6267c45683f90496023c786416d81760fbc463407780d6)) (q (ReplayFast.packedGroup 6 0x2cb4606812118ed01d603a82792e6a01acb96808900ea09e4b9a808b037e02f45a381d7163506fe67781d7185102f603a806b2e5a022c30080bd0242075c66940bd845a01d4b9a808b184e07345ca408994be2ac45458121156d01d605e827900d61a7c96f84d7037e01d42b28ebd059901d613c81bf017a5cd4035972d0d3e4b7c26b801b01164c94032863528765e4c9dc85c9025a5c1c044963104f607e40ee8df30cae0724166832d00ea31ea13dc42d064d09e6b9a806b2e5a1a7c96f84d70036182c032857f2dc24d8431a837706aa104c0188832837f02f42f08517037e0e2c035972d0cf21bac420883926b648b413c8aa70b2e298a13cd735164a50bc53540bd811602f41a141bf871608c49c5860725cd02f6b9a806b2e5a1a7c96f84d7264a0bb4045822d0bd202f462a8d3916ee5ddc08f83b71a86359205ec5e9045a022c99282ed3016604c587838b2716181c67c87a880d7006c99282ed2e6a01ac0ae80bd248a5f649b48b1880d7080c00d808b0c8e01ac34f92df0cf61bac42088390f4a48b40df8b6116da13645a18b6b2f7e2cca0dfc01b0116191c99282ed2e6a1e0499f8b9a80d7006c99282ed2e6a022c03585e5017a080cb6c8b1f0f022e6a05ec5e5071a2432035c06b163216ac609406b80d62cdc5998679138101ae08f82310242478c1db8d431939006e032860b0bda18cc2058ad90b22014434f859302da15949af803d25be4c9417697350116006c26d8499075619bc035817f017a2c345ce8bf102ba5d0a05ec0bd059905fe56d8be31136352a035c06b02fe06fc53d84711616179c1159714837f0aac2d583f082ff23f410188f917762c24bee8bce80d701ac05ec0bd04e608c41e540bd87e20aac5b6889b14c901ae1018069106e2982034c2150f01006e30585ed01161a7c01e865125be22dcb9a8eed09be1654267842f003608dc01884c10179019628d8269062e09ac032831300d205fc03584e5060a030c0bb81c682571b8413d412185f616ca081c5bf074d03ae33b828281cb0c741c040cd84f200b408182be817f1a6422240bd817a35da039c3111b2d01ae035831302fe019413580bf019a053403981210255033605f8317061205cc1f640738bda09a4265807306fe5a5c92e40bf80d605fc03280bf062e0624510830904d64f9462140bf861201ac18b826b04d20194189806902fe2c840a8876701d601cc2268a0d1a56060cad49251051e279c60f8b191726257c6c3406b862e09ac1348065062601a436d862b25125d1431380cb0c4205fc18496150ca201ac0ac80bf259a0d4c0e3406b861205bc066406980d601a407286da82ff0c4c134826b02fe1a8c9c980650ca20c5c36d960d0c42032c31586270b220c240df80bf02e62ad409886a308861acc0b781770442056494483950faa0a5423182a703561d043e887150b061232153cab521a2433c43083fa852b206471b8356837f0c24134826b02fe1b6c31386210ca20c5c0df80bf038d06fe18b830904d60194134817f0db6189c31586210ca2198436d80cb02621a8c02e84430ca218443598d132a0a1f5404c8ab5095e118c110882b03fa160c24687d30fa21e743a081ab219e420c1ff406586120b5c18b86a52c7a09a413582a7019618ac2c8857f07464e0c0918147029a08740df95a71b4a00c419e826309ca1e34166829500ca0be467642a785ae1a94134826b11e21b6c153814d014e1134695874e85270be43a24007a15a40448bd8007223103361a9919280e701cc06686da85230a446c1428f851e0a4a1e0d16123221adc8cd421d8c9e0872104c2f904110efe8bc8d8b23a50eee2c686da876f1a743c14105824e04b421581050f750eb60a89654852744ac14790570526456a1d5c6a3014e1b5a1d4c65302c50d96073850c85b301341b282d8874f171c04c439f8706141c4d843898706530a1a9c4df098e1714b3284e484f7109c13d9536869f04b4745433f9dfe3bc40c88f068677057419f833b28ad0d26203803d1a6e10d219fc52700850cee3f0884326d50c7633a86770ce62f3a188c58707b5002e27c800a857b19c4a2a42b5883e146434c881e854f193cb03427b854e11b2027c04f219109b610985d911ed098e0ce851284ab0be40064213965e09b46458263191a0954643868d0c02084a131c255190e2cbc64482632e6a5ec46078c7f04ea0f7c638426d84c609546438519191209b4646808b01363214597820304f631c2131c2630406134c64493d302ba32348559735056a4b34607976118fd098e12a8c871912098c63f8bab0c863234b9a8c0f165e0cec63842639912098c2298c8d04db095464385fd0d26084e1098baa84c709b413182b59912182cb9a961b2e22303c17682030c7a2cba136c2cd191231fc24f890104c23234b9a8c0f023e0f0483990e9025e04b4966802700fe429c06084b084ab322412a8263991a09863218baa84ab0954304896912da5ec416683532e222cbc6388c852fba080a12ac261191a5cd45508261191a1a9c5d582551916303c76582ed06125c34bc18c8484c331fc5d58c7125f2212c38592171541095669595db110632145d585df12da54240208aa0847b045431a851304d609a40354239845a08f2101c2031a222f2c11c8c312e6a3434b018839245a0954a8b8ac084ab0bd45a942399796) (q (ReplayFast.packedGroup 6 0x47ec9c897e31bc20a241b6820d0ae10a769f28ef6850f09cc11682872a2d0a56a3a95cd0311046e094811a852313e4192428fae6a002a0f6c69903d90a1e0cc82e883e758c40df412f836a1102016c12d025e0214017802d03e6003a121c2f5069602ec7c740918122135c121428398de5ea4580427d89aa13349398263099a49cc0da84d5124a5f5a13dc5e50ce257b43754279852202e20d9c81321e1024626a84cd2faa024430884d52a5e09e40d9850724e211a213cd7eb23d2135425980918c22133426a952f24e60244ad782872765098e04895af038103b61c280ed00a509865a58b8707220d2c41a955480471764011424d813e127a11ac3f51301087e8ca824d1f7504ee64a84c8812704ec10f8c4b0126310411a972d18bd087e06583428127024c09dc21f18c5024e04984e9088608d462f8949129a30d423a841f0cf6006c630849f0d1e3b541a18215242a0dd441f88430f7a1fcc13e870f0aee10ec35e922709de0da409d82112f75024e62a823518be087c631809300363182049c261189608d462f821f18c6182ca91865d0126305c2f284d70e0a0bb45918781173d098661a84790d1e08d462f821f18c6182c61381ed26ca0a7462e42438022070211acb230bb25cf45cf421f8c862e7a109ca0b21c5080610f8052820f036c08341f783223dca0f7d12f0485079e0dc86da83bb18443cc41d78b121ed4bb941d19fce3f841258f30839b4fe477b41c980ca0c6a01cc03921a906fe073851283730454092840f081a01420bfc11500ba0b7c16e817f00ee5784092417f85be01dc11e41298a0605e2092c5130237001c07c40d5833a143a065c22d02ba49143e682e90fc218fc421921480eb0574a408069a48a20e496b87cc80831a7c11a403586122052007c5632bba157a003c2d700360194b1e800700820bb40078035007a032c0348b1716222c2458292c9258901a601e805d05da11cc32886a500ea4c4c03497af03be09bc15d85d32d0e18d4016805503b6089a03ac84510a601ac1bd8bc9258a18da035cbd7258a2ee2034c2312dda5ebcbec864b0c8a01ac0348bb90a5616d45e3406b846218dc10a85b5177901a61bd884d104a4c740cb844a806b0104176800f000e01940e18473006a006c16b86a517ee2c340538bdb00d60dec34a884d10964c7490297af10ca192c137844b0576065cbe1404180ca001c0e182d70636029c08a89b0801f001c05380410aca003c00380650c6a0e7c03a400f80821594032863505ae001c01a963d022a01c42808215302643ac8ba91510f0208b40074041800e01940348041019715fc0f780550c6901a60928041800e00d4b1e801b008201a45bb87f114cd01a601e806901964b1c427884b13864814bab88950685032e5ac8b3914d636ac5c04041814e006c8fe931310a6010401e80d500d10106020837b2ac9010656787f11a71001eb1e806500360b5cb3186db2c1a19bc2b280fb06360bb4003805d007a010403480cb01ab377c6c387870d261a544e18d3f1aa62b4a065c27301aa032c5ab889b14c1035659b889b14b9032e75e83b9068501a610a80430f0206e2020c03d00ba006c13183e30082010c5e48bd104c2032c5dd404180d201045f08bc71772032e1c5896280d32fe475e8bb280834b1c427884b261e1c2c9628637104e2ea2003c2d700ca1b6c07d831b05da006c2c985652c2a583401a963d0d4a0b34020806917ee2fc406a82310fda001c0bf84e5099e4d34091811a817b1a4c6c3404196ee299c01bc89b161900d603280d9003601040df812909d21944b1e861105ae0a2c35980bd0db6044c48f859301f60c6c01a86250c3e001c0e882ad0392278c0e681d719720abc93e81230ad205b4065803705a2547ca4981c5018e295493d41d7ac26079c17241cd803613920e4d7ff1f1a0abc6c841c58f3e46b41b091ba806b0364944893902ee06140c380350596256c562877904ce1cac98c96cf038902f6032801b0386029c0fb89b10942053405e41bf808258f410a973c825313a4092c06505ae15fc304960d0c6a2b640538574808358f403282d7025215fca9a935f2c1a18d433785d508e60f8c09286eb064222cc5ab804114c104a6092963d003604a43218b848253049400d8643171629bc0948b690d322d7c0cac5170cfa09cc20f942882530b5c05386db0aca289a092d63d00362c5c1008b0e81ab2ec475e8bee800f0b5c03a86db0b225854032800701aa065440c8123024a25042448357064600acb9280c502c6134c200400785ae01d436d85912c2a58f40ee8065037e01fc00381c9039a04a4407802f08020cf424484d2839b0b5c49581f50052031400941c9a8ea2ff40fa892a800f0e74062800728ea05dc77b40078516001c26141bf8186048416b828b0802001e0c28006824305dc8ec407580ca006c0e180a700d601d403f80bd8186022627284b280eb029c03281c3094101ae0a684a08037006c07d860b00ca2b6400d9325061e019431a88df0db5006eb9a869f25be022c308801b00d6135cb9680750c6e022458c8b37166a19e428b940b04250226044801b2e6a01acb9680750c6e09e434f92df09ae4c94176808b017a305c60c8c150d320d2c9b5883f263a48bc13640bd84624cfc090811f0f0a32aca8d85df2cd1022600d973500d65cb403a863704f2) (ReplayFast.packedGroup 6 0x5343fc874e86c3310cade810684870c2498f831315d64a5c1b080a71a5a0de469e8b7b1ada090c6754361a63e0d4e19b86590db50a561a9829506120c5c0d99475015d0d4e03f8309062e02bc9f288aa852b0c5c18480af052a0c2418b83532e9222aa1a9c309062e06ca14ac42706120c5c14a4155836a05542508169036a127c1c3830b062a0604487835323b10d5618581b5062a127c4d89449070e243c0c0816906a50cce270874a85ef2d945c38b4b056a2d6a175cd2f0cf62c042f3822d242a20e491680a12a2e1e8c0da82ed02b6028400e873f020e358c93e84cd1d4106e636881b8810f1a7c18182d7010e0c6a172c4db2dd65cc43da893084031b6c48f83bb04010a561ce92f31155075e0eb86da84c35cec9ea405f95722bdc02f8ad4848b16341998a1e8437288c17b88c484332c345fb877314f9075601481d4840b145c17241f3892606d426c83648163039c0588a6c82c7058c635810682c726ac9f380e115be1cfa09cc30901b1039e07385dd02275cf405040e7819e372c5c840cf8bba033c0428aeb01620284b01883925ae48b411687a302b61f345b98393169a033439b8b5c819f0c2418180d904ba2ca412297a8819b2b5c0668d4904aa03346a4860319ad03365b380b107d65cd46238ad714a65ea2058c86d0141021646580850c165c3c1b5880f27f2523439f4085819a021498f88cb01ce033c1b08d3316e235641a580bb02265234058411382260de40f941139f56437c40793f91d5d033e46580ce81cf033404288cb19c20d84067c0e70a060672066c085019a2d2c17a919905224652066c8cb263e02141c880cd170e234c5b288d702ba17fc23d8699084609841a588eb28420dc410287df0fba1f8c3f0935b263a4c4c42183e10892113c37c80b7019e04e408c927918860c5c06c40cd81760bd40ae8f9b27f24272058cb7119c20bd405d8f94810f0b5c4f796630226552410e82191b0102164658011263e1b7c1ac80e706c20da4355970f036a144c0838c43019a301ca3a8087010a0bac6e78bfd02c660140588829043a0a54392835504361674afc4369919600441ac836886d7232c1b4c1b506750d8626b87030e0a197439440e786b2232c14880e72b9205ac1964359812252340734355836a039c18d80911886301c0834345a1da5e648ca42958dee0a5460386852f5906de0da81b6867b249407f433b86d6041a196c107291e0d9a195cbed01e62dd20d7c1b5035d0c9e3059330864b0e1c0ab805285c33d7c7c884eb1f250b1e300869b2cf10af68c6917f086e3fca0bdc0e3002e05ea10bc21705c10a0e5b88b5b2d322cea131c80f27f21e420ccc21104e6107c34182630d1e005415e828303320afcc0842bd8b4e16c45164283a4920ba42d192328333098c00a8211057e542441f931d033250fa131c2630e660844139841f0d060a0c15e84d70f6a0b1c34e83252a1228b41fb8838864b176491a876107d50b1e20f844318ce146434c8a2d0bca176460e82c707d50af615e8c5127aa20e496b936518590af634184ad0d3a0f22141c21104e6107c341828318de1a5417c85a88507084434187110505098e10893d5107e4c74a0382730d060af413182bf8bce00d2131d3d510861c3c1319249045a00d215ec2732ed200d2131c18f28f9084619282bd064a0c9c05080151732098c38d868f11da23a4338883f10861ef43f9870f0aee4c8c408836d04221dfca3e426381420c9400a8b95057e098c195832717320cb419d86d92f6e135c3538af106f24b6a19dc4790f8e50740f68b9301265e94578432d81420c941938015173211e48ea800b23a50cae19280a1064e00545cc8479057e098c5d180110bb20cac5ce8b951422475426b86d886571cdc5ca432781420c9419397e10e6619c400a832b17465b045ca432b81420afc131832b2e5a1b62195c07501410c9e05082bf04c60c94338827d2f621b6400a815d172a0cac5d1432581422e5c33897a917f50afe050868b0ce20be4a2885e717f50af6a3f8bfa84c72e9c00a8bd683b31aacbdb41538722485c420883923ee2032048d3b9291a144a045d4cf2ab6144a01ac327006a2a4c0da808b15325ec40ce80911522135c02382630399024601a8a9301162a64bd88a8f15160afc347867110d621bc0ae96c70fbe1f743ad935b0fe6296c11882f50e72514c448834503b1022e01a8a93036a17640488a91151610fc52d4035857a00d452d8a8b01760c9c36f82bf135a3eec45b8a88806b2a3419684cf15222a2c19381530d5228441928f7f042a2a643f4808b15364f441f180351d950cb619381530d5213a426984db064a4b7c54c4327953a190c538415382a60af61928a9882a70af45488153057d0af63058a8f15160afc1c8847f151a07b454b86a72805054e547815315120af454541539516054c267832682a7182c54786a702a6024c546971d164d054e35383c70c162a3c2bc8411151a551474e89030fd6054a193ca8f057e0af454485ed08fe1acc2748a9710460d2c24f91b6864b296c4368a7086470e2c1ac432186762ffa18ec04d0092113a188c41f059908d63f78235153e0fbc555430f829a1f0a172c41f0cfe2082168c6cb0cb50b2e5538838857f006c54d428985121fc2153cc4327f21cfa144c1cf0bc61a0411682730f0e1e144e187510ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x485c57f41238172010413e80e31ac23384a21884b240a1fd4570410f81c608cc67d40e3808207cc1f580e3002a02e2071c0670081037e07f82a322f5010607180df0e660c0c02040e38cf62dec62c82ef04ea0ee457440df9ae2057c5f940cd84620c043ae81a30d162e32043c36322ca441c13f8ffe80cb033c0438065062e101c26881a10a25021e03d80650bda09ac1848317019e101c09784d10a263534b4a80c10996053427396fb02e612ba03dc30900f5020e345869501990196032830904d60c5c061810680cb033c0bb816f00ca0684adc93e7021d019618480cf010a0c4c13483170a1a144c3158077081a056403286e109ce2ff46e7812325ea0ce41108e810782372415e87271c79019606783170a1a0c4c134851300ee056420686230c5218ac184808504b21aec01984d500024b3411489b7046e499c018821d067257f403283c105ea0be45378b8516be2cfc4cb874480cb019418480a104120af488287591a41016e1b9927a80b307dc81c404b807607ba00fc085263e4c94025801f00b600441aa8b651a82013c16b8c4500b25ef202dc69f00f6020c0259449010a51ac01c82a7291a0cb425c856e8083010403d808280b31fe40fc404180960102027c0cf0635007e025801f00830d54a2480850f26030c1b0401f80b2013c025869f263e1b7c020807b01b2020c49082db291a0c6c366801f07e6092402d408380964c7c043401f8d9a0b5c1f98921003d010636d931f0082013c4f782df05ba248403d80d905b6020c02980df01c607f41249135226613ac85c40838106030a03dc085019d0166027804b264a4c7cad6835d06b6538401886db2d12238c16d404180961a7c38085b7264a4c7c04280411ada004402c835d06b6538418c82450cde35941668bf1083e5e0441f89ef1116315a02cc04f03da012c042931f264a01046b6801119d2013c05d82f523223e6c223880f20b90106027804b0d3e1c042f99325263e0214020919500b215940a4834b237e56b41ae83791f7600c436d824f2d1244da02cc69923b653848df834b19d6176403d85510492534c33e8bc0808302140208059059901ee43887fa8083021499281711232012c34f856502920d2c0f480110ace01043698ca50cde4fdc03d41e9810a4c9402581490aca013c0fa831103d107d61a5931f06f207b617a918682e3012c9928085059a107c02c8565029205c40f4847303da133c6a741e98d321a7c992808500821b4c6b3865726d6239405f8bf304e231620b8c085264a012c16680590292159433d841f002217642b380412a86133c6a541498aca33ac00885670082339a02cc67b009e012c34f87010be65124992931f010a1b7c02c8ceb00225e04a69884104b24c3c9b680871849016633d882708f61fec385936b0c325e041378d4f1ace12dc3b4404f80964c7c042804f002201645bc8b450bb2052441387fb0e161bb416641498aca159c0208b7680b3012c0278011263e01640b881490aca159c020873716ad05c639b8b5882930fbc4b18817104d0166027931f16920164583405ba7e6461a02cc6990a321764516841f1681015e8df96312399013e9928b4b263e2e1c0428b7b16b611d433d82b504e62c4a025c04b009e0c54153404f810a033c025831b291a05a41b3404d99b600745e0404b810a033c026818102ee0c6c16b804b2795013604280cf2892116493e97190d3e1c04992931f0d6601340be8315029206c41d586db040222c4342852f0faa05c411a8ca71bc60bd4141404d86360b5c9e5940d0097009c0628106807354ecc0f4009809607a442482af018a00a4061808103ea1d9440793b9291a0024239804d0072013c23091850a22086a027c04b03d2212415780c50052030c04081f50eca4ee4a4693f904260acc145880f00b200242399297012a119c2eb81d5009e015a01cc04b03d2212415780c50052030c04081f50eca4ee4a4693f90426203c02c800908e60134275803921ba07540274059809607a415288488013012c0f4823905160a94128927d0012116c4074009809a40048b3804d0096002402d94f504fe0162128c1e924fa012c0f48239054a45c4145800900b6402ca7a827f2b76444211cc84900950166add91088097012c89c405780ae01648a2915d231e3c6c88191971b9a08ec35b8266809f07a422d85110436013c93e82391b1a42cc13f84eb222108e617c892882c71a3c34e8c1c81df20e4421922d0e1e153417440cf81de09e4067830904b252540b1823901e629ba11cc273062e09442354163950e1d1458b822d0c2a1d5ca168bc681df0c5c1848313039209e406782591356058c14a93c501de0bd486b9105148e08c417a8239108220e42fd875b245a4bc417342958d4a1a843428a3107460eac3a7427986120c5c17c920304a3056c94b810681df2c5c53780ef1709090e28b93910ea6193211cd36b2c062ffa077c67901dd073e05386da81df073c11c40cf8612090c128929713aa0c5c14a80cf0d660c241b080ef0e650946184831702c726ac0b140cf8612033c121d61b2e6a09ac18b833b27ce03043cb873e819f0c2498f8259048609e41f580cf1a5a03bc4ea825081df1b7c18483170b8e171494b810702e605dc94480ef1162226213cc309263e0c4c18b8353014e34b41b2857324a209e21b2c69f263e) (ReplayFast.packedGroup 6 0xbb40f782d10c6e0c2409181a304ae058cb268937048e04ec0f18c9b19421574609413b84e6254a07ec0e509f603d6032811481cb098404d835503824cac07280f501fa5d1c25940f586aa0704072815104c24cac3da824f03de004c03281c306a607fa072c0e504c20d540e0932b00261ed4127808500ca02546cf8e410a020ada072c26106aa070499581770399026e07281b501ca135c03287b50136076413081ef0382070c9958e41058a14049dc8ef681cb0d6c09d84db01ca12e412b801b259a1ccc0b49289299e2272072c0e501ea092432e8c2a81eb04ec12b84db01ca01940f781e902464ee4185842f1d15039612b80650276136c1ad81ef01ea03940d180b90696046c2e4821501da0d3a07ac06501ea0924027865d03620604263827d260a0a92072c01b0d0e1ccc12b86df0df618c40b5899912021bcc072938b0f4e4f5a07ac13b09b6095ca9d819701ea3a2a0cbc01b04ae5e44061416bae3e41cc853948d032e3eda09dc1ef02d604ec111830303de5c440f7816b0276088cb2382a70026246c09684c90b9216f417042a78276093c399835b27721e32007c6a7001d088e38391df0f22147c0e3413b82d6088c032865d036204ea0b5c2a706b6093c399836323b205ac19e878c86c70d8c18192cc86c707bcb88435d8d0e156a1adc1ef2e22006c24f4349a52e0d221acceef263200d21aac6ab04450d4e04080c286974ee41704349a3d20a9219dc3090e950c9e27283270ffa1662193c4e510090c9662d97a915d90c662fa856b00450c06457811480d301a443942f795023f9a177cc7d178e08b42f487a28373159408a40638c22018a020c1b900810ba6b0d804080cb019402042e58c220d620f9c61103e50b86193804083b30764020417b82f6010216dcd750081038e071804082ff05fc02041c9839201020dfc611037d04960928040827704ec02041e783ce0102003c0070081006e00d804085a35c0c02040ef81de010205fc0bf00810b261a4804083ff07fc020403d807a010202ec05d00810ade15b8040858f23cc02040b981720102162cd7f008101ce0398040857b1844b5c42b98c222bba159ca0d00810a9e9698040854b163c020416d82da0102151c5470081070e0e18040852b184456842918c22106a147c611124503ee07d8040847f08fc0204283aae2010204dc09b008109f6bc9804084f3285c020426fae9a0102135d7f7008109a621a804084cf4fc40204261af62010212bd73500810946b86804080ef01dc020424f8b120102124cecb00810916a65804080e301c4020423da9d6010211cc61126ad08d69c9804084674d7c020405580aa0102114c6510081088e96f8040843b184492d421b8af2010210ac58b0081084e2c38040840b160402041fd8afe01020fcc62b008107de312804083eb187c02041ef8c1601020f6c609008107a62f68040834717ac02041a18b2601020c9c59100810646205804082e3101c020415f881e01020a4c405008105062068040824718cc020411b8c5e010208ac6350081039e0738a6c81bb037444f82c682070c0c081410f8d8a0b42081c0852cc1029625f80a481df08f4071c115023503362e78102817f0194bc640b980ca2052056c225064902761478290801300244b0405fa48a0b9c2d391e0808f0504212404180822d6c0798bd28083369c071804707d6007c18180b900be0104031c2e5014e1562020c041003e0bb40318b6504462f72031c67b280e502c3e285a30e161bb202fc04707d6007c18180b9003e0bb402f8b7101e62fa202fc01d0c7a2c4a023c04109d25f84023805f178609845f4405f808219ec00e82730dce20e49168ae1045a03bca8b4047808e005405c8303008213a4bf0867b084e136c1c993f900be2d2ca0c97551675017e07982f525a22f0a023c6b3008213a424f97e1002a02e43558303008e1d948c7804109d25f8433d82f516ca2d2c5c382f7083e09bc05f86e6808f005405c86b3008213a424f97e1008e4fac3f484ed09de01d46998af5099e2b548c685e7045a063c3d18bdc808f1aac02080630d1e13a4bf087c50fd220b496184ed09de5a3408c819107c606940c982c1111a0b848c682b9013a12e429b40418082038c02386950082038c17c86410dea212c30a8a82808f033402080e305f22b54c078bdc808305240918041019a011c5b880ad09ae00c43da835d170e4b6c5a540478246010402f815b008e2b840a4808505da03345f4951706061e1405c8015040a18b41f582c51aa9017e11881490082048c042805f19c202ec1c7810e80bf01040568029018a135c3da80cd00620d7404282ed2482017a0a4c0410246021417680cd1a66011c26b815b0f6a2d946a08cd50c0208c405d81490f0e1d6c12b81e5021d05269968ad482470334091801d17b9048e02080850cf65e74087c3030171038e604872304e65da457f40cd8082043c07180cd08420074604871907d6124cb318bc30d0a0be40ae8391042a492a00ec15d003a09cc2d385a505d21e2cb4140cd81c601040668d61181254bc3918123197503360a482f9019905260208be9099a1354b488b1327f24b3c5e140cd808209cc09181492a5e5a4463c8b3b02b602ec0664149b01e2b82091c2730cf60b241dc815b2d222b82087c1230172038c08793650fc2210c42894431812)) (q (ReplayFast.packedGroup 6 0xfcc189874b04ee045a025c157002e0e2400895e1099e0c4c1994017802e055c252837f2c66012c18980a28097055c00b84a506fe58cc24f95e11cde00344f383150a1e52b4025401782ae0c5416e80e50706005c25084fb1b79039618995e11a4d028e1e895e1062a3a2418381730602063c46d40698936014202fc9e70019011e8d88f29074a473a010c15b186d003e00f8066801b00840068433001e0214176830304da019c33d877503e604ec31b841f060e0cdc34282ab18262ccc30b8baf154a326c34e8231048500360068bb9001a19f4139804700ca017c0038cbd04da007465197c10c6e31f43478479056a32dc12881951961017e33e800d00bd011e006886d167d00860108047001a2ab45dc822d0bb2003465496030f4620e4421922d0e1e545c0c7839909e1011e023800d177219f4003805f8e62307a023c00d197a2ee4556800d195219c437388430e1e20e49168273186e0ee40c780e504d90086010815d00be18dc21183310036095c0b1806901964c243ee931d063a00d40ae93090fc61cf43ee931d0ee2032c032827505e2028c90c92e328e203644c2847d008d01a657580a31829017e010815d00d20ba4176802102ba017a010c1350272008400d82571942304c338814280432ebc0108c130cfa050ebd48aa480430c0c00f8020827304d464c863718ea137c09c87b5193a2cccc0b8257182504e6af88495239d04d6136809b0bb204d4399801f05da2cd43c08bb0826b19ec064809b2f8e210c38792270c6e109c03184db073a04d4b6095f1018a5f847d780bb167904d604d85d917525cf4596400d85f204e409a8641000e17dc0068a7282731904050947b109618545394135826a1c445d48603245229ca09ac6431725047e0f483cc82333dbc12590f4821f0e1465740ed83e203b2081c3851c39040637e801e819b123c54a839881930324b8d8101019a1ccc04d8011003e0c1cb0a40cd8202033425b809b00220f8c0649289096e05f432e94df1c750406064810102d230aa080c0c9099e0f8c615817329be275421793f911390336064975501920f8c26796470cba05cca6f86fe8193026c2ec89052e7a37c2041c0650635015e0bf81c880970d840df404989b20044007403f836a306c26a84cd0206573402482ff028208fc08f84e900ae041c0c4926929320334ae6813f0312041c15686e100ca04e407483b3145600ac08782c706720a2c1578d4504f227fc0e2804b2e4215b49fa8e77020200fa02bcc1b09aa040cae681190092047c02b84e902b64b346038173027e03240328007063604e404182ed055e1bd44f688510e76067c0d587430ec628641324103899a047c44e4049899a047c60d84d509f60124081889c823f13340328091036a306c04a84d50092390472381c327ca5e5c029410f8f823a2a081c14d094a582c1c382b2809306d48768c1b09aa13a427d849d01fa0d24b059077252e04d414181152e020104024408b848e1b9202bc057099a306c26a800f036a019408a827d0282057c27d81e7292a040c087815b0116047c7dd852b0dca050c41f883901764c749168b69172229bc58b8287287d050e1778abc823f09b45eb8acd16be17a4b9e410f831249f470c410382e6060c26386550fee09bcb90804282030cbc9728ecc81af28bcb8b86b72ffd015e60d84d500ae0e1c0da84cd00ca035c2528e47029a030c44e40d798361354af0838709f606d426686e109d2084c087834121da3b44024c0d921da47348bc9077235e08340248d2280af15940da84cd0a260f8c0fc81f70202036426681b50a2605041f1823f1836135427480d70d66014411991790006015c87682d923a5035e0da8c1b09aa003c06b8cbd0c6e2ee413984791daa529206bc4cd0a260f8c60d84d5001e13a496285e5108220fc41c90ed1dbe474c3d2876b0fe60ebc06b8cd92ef22da206bc14301ae47c423b8a57014239dc167820711b904062b28c1b09aa135c1368ccd1a0e0e2c4b18d2904a2010a07ec89d28ea07aa072d7e109dd02e6080818881470574211868f04ea16bc08f82f12af61dbc3e286b480cf02940338103040606643af4067816219c40528067014602141178cbf0d1e16bc1818c2080cf02c405286710bb2019c21f8a110e662d4404283030d1e16bc58e40a5816200840ae80a5010a0bb433885d927b20c0c10840a5804202c4051c73300cf05742ec86712a7a032cb858aae804300845df886d1685008605882030cea0084bf096c10e65008622184e9110218340338b6f117e22f401040678bb25cf40338ac8813b12cc9fc80fe81331e045c8400f836a0984042809b03de1b7c072809d0df6028c0078189012a019412b801b04d202642e58896813308fc05a80990056009c49381a308620d72007c2612b9a028c032800f0f7e0452007c01b04ae0194072809d04c207bc05280912772212406180c5038602e4040802b001e166a052c2612b9a3a2c051c16f01ca026c6e78261013a03f428995e3014614745fe8513028208fc130808503de019412b811b259a07ec0d1830703b6056411380528147039436f809b013a03f428982671b9e029405182c681fb026c04280e50df602740f786df09f605cc07e816b13ce05420b5cdcf297a091436e415181fa1594072809d02e6006c130809b1b9e573c27d8bfd010a) (q (ReplayFast.packedGroup 6 0x5c2fb825514f9005e007801117ee1ccc003886d16fd00460088016803709c416186910ed61dc40758285053606ec14c4017802e2bac00786710649005e0078ba1001e2bac345867104e65d1472840118022003c00d8bf715da005cbb7951726260fa200dc00f0036005c2fb801f0cfa5d14b08401fa45229f200dc035001e005c6e58c5a802f003c03281a304665d1400b802500362fdc5768b7f1ade33b42f3822b03ca1a6c150401b80ca08cc00d801f0bce1a5c03282330cfa00ac69d8b6319a208ac0f282a080570194119980d168a33a418882fc804b003cba28c5b006a309461f980d1739007e4048b0c80372b9c5598a6700c22b3a00bc6a3014e08d2008c00f012635ac3888bee801f003c00d801100ea003c04d820304ae0844079828c8023003c04d80110502003c04d8257095a3142008c00f0022095c61c804516b9004600e80a0801f01ec0078011002e021418193f9018a0b940138049251e03fa00bcd2d004a005c399869f003e1a144544017802e0094696807b002200ac575801f060e075c061402b804a1c6a00bc0250e66009403d8011016e007c08089d505da0c1c166801714fa012c00e84db15b5005e696801f060e005c342853f0cde0bb401b825310761d5a012cd2d00f6004400780950056007c183830327f24ee406180c50db621244ad807f0052009c5c78024805700ac01685d90116217c20b883929ba14544c7402d8192019a015c07b00220254696800f00560c1c18193f910924ee406180c512b6020403f802703aa0096093835903160092015d71901490086a8b819b186d00460078011010a013c6218107115600846034011860e00ac00881cf016200bc696927f09b6019a008c02b06060c1c176800f00221b6c06c80b1005a15ac309804d2d62077c4bf8839245a20fc3b8830305da016401a807d284e29e202cc25d045a0fc4171404d83c2097411686712cd22c92016ca2f259a3512015c02b005a00be2198066805b00ac399802b00ce1144064802b016215940168913004500b6064802b005e34b40588303001e1b7c30686a70f6a15f40168e8b14d25c5c0b984bf2be211fcbf088cf00b22afa017c2bd0606003c3438105143a2272015c56506060c1c176800f002e1a14365802b036e018c026802f02ee4a240ee93b3113900be1768565060e005c34286cb00560c0c0db8063009a247c34f800f01b2017c3c692891d1602ac49c895b020206140c384d308c6083409f83c501e20e84035812700f200bc49095e71bfe01a2035c939041a08e440080312bce0ab4034c965038a023202fc303060e005c365802b036e1a1400786df03ba57c40f8810f0206017c30683b1077a16544d08d92809b14fc166804d14222b6c01b8d4b2a4e2f8a015c02b060e005c342869f001e3a2c181812d051e1834016405f9b3e49f47454037806e2dda025c99d006a29f4567834714cd00ae183801702de003c18192cd270e05dc07e40178d3e0eac00886d6801f0c2ca4681690302005c0d6813708be00ac4ea85c5098e003a015c169002e0cb4010c4db001d005e0b4830b2dd60d44a46832c8027004cadc802102aa005c13181c6802f0bb400b4013805605540108013096603fc0d98ee72e8e0c2408581090b820084a67874a805700840aa8e470d5a127c010801302aa0534adc9633015e04bc01540218026004427340178026012c02f87b90405004e008801709ca005c02381550dc20084034806b019e013c3c9964700260a442e9874a80d7005c3c9831f00d6055403480fe80d7005c00884e480d3005c3c981610182005c0aa95b90022022202cc33f01b208ec02c93188043127c00bc01700d2008460d84fb09d205540088473052601ac050831b060a0a2c05185650152192404b40a9814220b4385897e81470364744810d0b0901a60108c1b09f605540088643002e1764b018839245a01a42b2806b06363a241768e911cc501ae184929706c101a60089603107e1fcc12385d908e602c435c973d0d1e2da2010c06b0c8601ac33e85d9002209cc0108a6f05ea5e1a010c06b04e6055402384cd002211cc01082f523fa1e1c3c287510eb621f4b9c8069199a336435083e719ed0086139867d16be2d3c5b48021056a2e143508b8a80d7055424e84cd0022028c5e38a87016a01ac1cb8b172e721d5c902874d2fb209040ad80a9017102d6420875b2e722c5a051c5f70146095453c40a38d2a4a94519884b0cf648143858a7705f2272204bcbe10d1e153a034ccf32e722e12010c34d1b561594923800d121e48b4010922080bf012c008832a8097055400884ab27a6012c24f819d09ce5e3c06a90f1029a5b4ca6793c880970044023804b02ba017c4dc8bd680bf05743968273186e00743c280431a0e1a84a4b96b51a51012e9e98a87003a2b32015c49f00561404025402b893e391c0ce806900be0eb401596ac80d3025c05a94ad004e5a1c745402b8056373c05a8d9e80bf0f4402f404782ae011c1c183890942012e27d91d8808f005caf080f4802f055c00b83890096127c74c965509ea00340348175008d01a6af0801702ae0e24025849f062a13d403482c101be02ba034c31509ea4cac19d81b28097055c00b8389062a578402584f500d21d2c18480e11155012e16b86cf0d92055c00b8389062a578402584d30dc2) (ReplayFast.packedGroup 6 0x3e002800f003602043389215107248b4116801300ca004403a809b00320b0418d82ed014a0b9c4d6815b002d0066002800f00360044032801900b1006e0028671242a20e4916883f0ed608b42f3806500261e8ca8b815b05da0c6c16088dd0396063c06d8095263100660028671242a20fc3f985e70906105c36083e30371003e00480a10012040c00785e700f1004e002801300ca03640d880c30616060410f40138022002400985e7034a032c0b4808b10723664064809707ca005e085800c802706c40618013002e02ec17a830b1f35005e0128a74802701ac3218a588013006418a80050012001c009810d2329004e18380188013001400c82dd05be019400484cf02da02a408a86d10025002600280090d46006416f80070452134c2138017032607f436886cd10061e54095949106ae09dc2824017800a002426980650032045413e83c304ee4ee418381068013001400c82dd05be0194023801b09a6007413e8009002e5c9200ec00500320b7c16e8047000e1b343638017000a04b4008878d02f6039409b401b899e02bc00940198032060400ac005002900668ec80190db6029c00b4019800a03ec00ac1c9000e0392009c00500221e348ec816d09a500263078047121d001600c80130086001400a8685001215ec4784009802a00640098045000a0b5c3428013001212ac00c88f12cc615941d58473009203cc4eb804a802b006400985d90039004e1178009800a002405380128013176400c800500120b5cb3189ef2c2a1a142b28043002a006c75e89b3001a0ca42678c2b02de5c8200ac019012e01a404d952700c1002600c8005002a00240da81792f8206fc072802107a60012004c019000a00b40d681b1062e036408480e500120c54c01817d04023684035402d802200640728109005a004426790d72be20a5a016d28901ca4ee41a240158032025c034825d002a033c06c40158032022404b82fb00d209741158005036a05e4286809b04e203740498015003202240028069012e0bec08e808500c251cc3aa92468047545c034402182120394a9d93b92e11007602c80f111f600da00cc02d0bee190c12a8a76802b06d400980b50a19002603d825d01490016123800505f236d4be980058012091c00280eb2f5201ea002c00901fa001409382472f0220fc41c931d245a00743f980ff006a005400c401da85e08b4143945d01125f04051943f01e100262ec800902260302004c6712f02210441c875b26b648b4004800d003a01ac05280c900420dba00ec5d92e7a0bd403d9473010100263389781107248b48f285d9000a0024011801d00b25cf401b40238bb2026cb9e8098803b0074a3780a48037018cb9e805e80135f0400980f509a219c4bc08841100e17640da8091037e0f8c20484030632008c30e81330036159412c81350d5e035c00495cd055e1584b90401b81c25cf403e4019acbe19dc00d40098636310c0998038800b0014017804f0152023c18a82b906fa46c401d831701b2077407691dd041e06c410e91c100120a548ea835f074245ec0a2817d1e52034c0468019215a0594632408d81a60232047c04f015200bc8788121215a06349dc8fbe809f013c002802f02160274a6784cf060e0d12027c0050dc2042c0b0809d103a005c04f84bd072e133c027817301ca033405885ef079e0cd40478535077d0336002809d009e0394017810b299e1b8440e84bd099e1a1c158889c813b0334002402f800a00bc04e80cd82d2042a04ec02f015206048ec402f8022001401784cf015209343c6402f805e4762002c011001a57c400289d8805f005c008809f251100160c0801101ce003406695f121ca00bc0d381a9019e49f40bb824d01b24024852878d239202c407b80172fc2121c23f8111013a118c09a872f0646097c00291b481cf004426780a921e209343c693b91f7e06340bb90ac813b003406695f121ca033c0bb824d01ce036485291c92fc2268c0c7803716820a7c530402f813a00bc51c409996e64b8404b400f801e0262066c00f019904de0078326826b003c38b412f801e096a093c00f05d5045e00781ae821f003c190410d801e0882085c00f2c1d042600782f2820b003c2954103801e0822080c00f292903fe00787768087003c02140fd801e262207ac00f118503ce007949681e3003c61d40eb801e2e9a072c00f060903860078b8a81bf003c5f040d5801e33da064c00f169d03060078b908173003c67e40b7801e358a05ac00f09cd02be00784e08153003c27140a5801e2c5a051c00f1891026e0078bec812f003c5ba4093801e3572044c00f18a502160078ce48103003c5e3407d801e301203dc00f150d01e60078b0080d7003c5374069801e2b92033c00f19e5018e0078b8480c3003c6ab405f801e2ffa02cc00f17ad01360078acc8097003c6664049801e341a022c00f1a5100de0078b5e805f003c6a3402d85f21ee2015c4b302d206042a24025801e190c55e401f801e2af2008c7330022001c00782190056007ca8b976314cd007e989801f004900ae00782f92e95007e42997d28023003cba2871b0022009400f8945173a00d41449756803f0b34008867f003d0096007845c803f003c2d68324802f003c272401180221ccc00385d9003e19f400b86e5107248b4444975714cd007e0088733000e)))) (q (q (ReplayFast.packedGroup 5 0x4c00e800f0436040400b80970cc6038200bc005001215940098001058208940da80770a2611cc00e800f0436040421f80b701261a3435f882d240a5d8a007c01d0032005c0078009036a15941a68069149201aa007c061001e018a00cc005001200041128077002606d42898065070e0b6c2ea801d003600641a1801f15c629245364019800a00240098001044a06d403b8513070e019416d85d50592003400d82c10aca0d3436180191705007e00280090026000411281b500ee144c1c3806505b6175400d86030ccd006e009801f0012004c0da856500360d343458cf0803f297c1868aba803b00240028013000208940da80770a2602b4be0801c803700240da85651b0e0d345a34017801206d42b2801f069a019a008c14d08b2582c05a40018012001400881b500ca0004268817104d207b4a6f9697012a060cb149275189e02ac09e83c5138e380c50280871ced00060028009007e001400481b5001a000410a89d10cfa1bac41c922d01060bb4a8b8005001206d40068001042a274433e86eb107248b4102808305da005c37181e0802f008c035843f003d00060048117001200040da8513070e005c029814d0012001400681b501060bb4061889702b619f42f293d8802f00140048065036a004c0418001002e006a00ec009036a006e7238512802f00240028513070e143cbe0845708b2039400b85b70b860a8c00d8657057657ac0148bfd018a225a00dd469018a0ea444b4017800a115c22a8073058a048c2b186870b760aa42dc4001800a00240da806502be07d40fb8077000208f427d814d053a059a000c009022e3b8c0048005036a01dc000814702de4ee444b4001801200140088065036a07dc0fa859f01a2143403b81310282057c04185391b3e4f9435d80332f8200044db92bf140a37444e382f7046e06ac01887432bba0ce43b18c4f04ca39dc0e8811917ea09fc8b24013800a00240da804100ba00f411480070342038c0e4801303ea07dc02a80770b3e4ee400b8539259a367a00bc009000a038c0da927d02de225a009c0050012004407180650082084ca908a050d6607f4001805d29c206840038229007a06d4092806f2a3e1b2c3628553061e031c09e8e03138e293c1cd8e76802313a4004400f80ce017c0a98342801300140328013001e00248f9801106360b0400c8565002e00342f283d8803319c40e98639105a168441d4017800a07a40328115023605240c885f302660afc8e34011801e0024176947b0c82212c95892050e1618549ef800d14ea29643bd8a7b2a22042a004c0090142190c007c00f00f60044989976300d5004642293d50099) (ReplayFast.packedGroup 4 0x740b8871301a2000c00891d8800700140048001001609e409e828b077e476c15691d322f2000c02d401d800a006c000811480370014032401780120014005800105aa0b4c03b8114801f001400780650027001400093b90229003e0028065001206d400280090002045401584f71139002e00280090002002c02e81e7008e03bc038800f2b5e533c015400f800a002402e81b502524cac0b3400b800a00240da8001017e019408a80e50106003c00980170012002c240818901d2009c9e54017801206d4072873f00270024002806501ca00040da8115001e020ca06816f000a0024005815f0025003e002800900ca06d407280830002045405f800d183607042808157042e0ed4a67806d0a4a04bc2f2800f256a284a007c67d0a4a04bc13983b90c0636dc536400180020c1c00481b50002003c0ab807f05aa052c0a780f90027269c9f28438801f002408b8009000a0194000822500ee0a940da8513070e02b400e800f043601cc2f98019001a005c2f280010582004c2b2867d003618e400f8d5b1712054c57c401f8d2630ba00dc013238e33d405e8b4c802f00140048001044a01dc03282a5036a144c0568019001a003c10d801308e60b042b28105002e02e406a868d04f5006600280b3023d005e00e801700d210fc0354017800a)) (q (ReplayFast.packedGroup 3 0x1dcc583400b80020014004801b001604540af814100a204cc108400b8002001400480070016003416085650082091c05081d328224f5a005c0030012006c00280bf09a205c413382a5003202b2003c00100b20004040800100060014004800b00ba001c071805701be03ac17696d88017000405082110012001400d80010016026cbe080df08f21a3c03d947f107e1ef498e88d50a5a0ca403e826b03da0944357800d037a017a005c01b000a0004087825100fa0e4403d947f0bce0b2a001c1b50011000600481170036005c007927d0012006c0da801303d6002400280010016003c0da8083055e006c105801304fa) (q (ReplayFast.packedGroup 1 0x540008005000e00448e380a0800b179400680010012003c0018007000a00f405f8267048e02842b284731af500460078603000d003e000800714ea) (ReplayFast.packedGroup 0 0xb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32395 : (runProg 6 (evenMask 217) (s32395,get4 s32395 0) p32395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h46 h47 h62 h64 h78 h87 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s32395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3791,(R Z7155 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4620,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2056,(R Z5408 u90 90),Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z6270,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4153 u86 86),Z7298,(R u68 Z169 68)⟩,⟨Z1308,(R (R Z5083 u86 86) u90 90),Z1308,Z1308⟩,⟨Z2249,(R Z5664 u106 106),Z2249,Z2249⟩,⟨(R u57 Z2955 57),Z6500,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4277 u90 90),(R Z7535 u46 46),(R u65 Z422 65)⟩,⟨(R u15 Z1573 15),(R Z5191 u86 86),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2491,(R Z5754 u106 106),Z2491,Z2491⟩,⟨(R Z3259 u128 128),Z6781,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4499,(R Z7773 u47 47),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u68 Z1860 68),(R Z5298 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z5870,Z2699,Z2699⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7185 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2089 57),(R (R Z5454 u103 103) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2892,Z6322,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z214 65),(R Z4194 u87 87),(R (R Z7382 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1372,(R (R Z5128 u86 86) u106 106),Z1372,Z1372⟩,⟨(R Z2290 u106 106),Z5684,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),(R Z6592 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z517,(R Z4302 u90 90),Z7576,Z517⟩,⟨(R u65 Z1694 65),(R Z5215 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5776 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R (R Z6868 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4529 u103 103),(R Z7800 u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1924,(R Z5322 u90 90),Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z6042,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,(R Z7013 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,(R Z7224 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),Z4698,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u46 46),Z5475,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2920 57),Z6374,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4224 u87 87),(R Z7431 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨Z1394,(R (R Z5149 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2342,(R (R Z5709 u103 103) u106 106),Z2342,Z2342⟩,⟨(R Z3077 u64 64),(R Z6658 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4338,(R (R Z7642 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5258 u87 87) u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,Z5807,Z2609,Z2609⟩,⟨Z3471,Z6909,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4557 u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z5366 u90 90) u103 103),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6106,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,(R (R Z7036 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4122 u86 86) u87 87),(R Z7269 u47 47),(R u4 Z150 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5063 u86 86) u87 87) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z5496,Z2230,Z2230⟩,⟨(R u121 Z2939 121),Z6430,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4244 u87 87),(R Z7475 u46 46),(R u68 Z366 68)⟩,⟨(R Z1444 u90 90),(R Z5168 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2450 u79 79),(R Z5728 u103 103),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4366,(R (R Z7704 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R u4 Z1822 4),(R Z5277 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z5834,Z2663,Z2663⟩,⟨Z3547,Z6938,Z3547,Z3547⟩⟩,⟨⟨Z924,(R Z4586 u106 106),Z924,Z924⟩,⟨(R Z2003 u47 47),(R Z5389 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2759 53),Z6178,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,(R Z7103 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R (R Z7162 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4632,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2071,(R Z5414 u90 90),Z2071,Z2071⟩,⟨(R u117 Z2833 117),Z6286,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4166 u86 86),(R Z7304 u47 47),(R u68 Z173 68)⟩,⟨(R Z1313 u30 30),(R Z5090 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2264,(R Z5668 u106 106),Z2264,Z2264⟩,⟨Z2999,Z6510,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R Z4286 u90 90),(R Z7549 u47 47),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5198 u87 87) u90 90) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2501 u128 128),(R Z5761 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3317,Z6800,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z700 78),Z4509,(R Z7784 u47 47),(R u78 Z700 78)⟩,⟨Z1871,(R Z5304 u87 87),Z1871,Z1871⟩,⟨Z2704,Z5986,Z2704,Z2704⟩,⟨Z3595,(R (R Z6981 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7191,(R u65 Z29 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5459 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R Z6333 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z228,(R (R Z4209 u87 87) u103 103),(R (R Z7392 u46 46) u47 47),Z228⟩,⟨Z1378,(R Z5133 u86 86),Z1378,Z1378⟩,⟨(R Z2294 u106 106),Z5692,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z6600 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4311 u90 90),(R (R Z7587 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1712,(R Z5219 u87 87),Z1712,Z1712⟩,⟨Z2576,(R Z5782 u106 106),Z2576,Z2576⟩,⟨Z3412,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R Z4536 u103 103),(R Z7805 u47 47),(R u15 Z767 15)⟩,⟨(R Z1945 u46 46),(R (R Z5352 u90 90) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),Z6054,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,(R Z7019 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R Z7235 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z4709,Z1134,Z1134⟩,⟨(R Z2210 u47 47),Z5480,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6386 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4229 u87 87),(R Z7441 u47 47),(R u4 Z335 4)⟩,⟨(R Z1415 u32 32),(R (R Z5153 u86 86) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,(R (R Z5713 u103 103) u106 106),Z2347,Z2347⟩,⟨Z3088,(R (R Z6670 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z577 68),Z4345,Z7661,(R u68 Z577 68)⟩,⟨Z1776,(R (R Z5263 u87 87) u103 103),Z1776,Z1776⟩,⟨Z2623,Z5815,Z2623,Z2623⟩,⟨Z3505,(R (R Z6916 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z859,(R Z4565 u106 106),(R (R Z7836 u64 64) u128 128),Z859⟩,⟨Z1972,(R (R Z5373 u90 90) u106 106),Z1972,Z1972⟩,⟨(R u117 Z2747 117),Z6136,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3721,Z7056,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4128 u86 86) u90 90),Z7276,(R u4 Z154 4)⟩,⟨(R u96 Z1226 96),(R (R Z5067 u86 86) u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2237,Z5502,Z2237,Z2237⟩,⟨(R u121 Z2943 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4253 u90 90),(R (R Z7482 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5174 u86 86),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2454,(R Z5733 u103 103),Z2454,Z2454⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6710 u64 64) u128 128),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4473 u106 106),(R (R Z7717 u64 64) u128 128),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u4 Z1831 4),(R Z5284 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z5840,Z2668,Z2668⟩,⟨Z3564,(R Z6943 u47 47),Z3564,Z3564⟩⟩,⟨⟨Z941,Z4592,Z941,Z941⟩,⟨Z2034,(R Z5393 u90 90),Z2034,Z2034⟩,⟨(R u53 Z2763 53),Z6210,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3759,(R (R Z7117 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z4638,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2077 u103 103),Z5445,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2859,Z6298,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),(R Z4174 u86 86),(R (R Z7342 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1347,(R Z5094 u86 86),Z1347,Z1347⟩,⟨Z2273,Z5675,Z2273,Z2273⟩,⟨(R u57 Z3003 57),(R Z6522 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4291 u90 90),(R Z7558 u47 47),(R Z462 u14 14)⟩,⟨(R u96 Z1640 96),(R (R Z5203 u87 87) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2505 u128 128),(R Z5767 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3339,(R Z6825 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4516 u103 103) u106 106),(R (R Z7790 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u53 Z1885 53),(R Z5311 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,(R Z6018 u47 47),Z2709,Z2709⟩,⟨Z3633,Z7003,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z7198 u46 46),(R u65 Z33 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z4682,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R Z2131 u106 106),(R Z5465 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2908,(R (R Z6346 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4214 u87 87) u106 106),(R Z7407 u46 46),(R u78 Z263 78)⟩,⟨Z1386,(R (R Z5139 u86 86) u103 103),Z1386,Z1386⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5697,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3041 121),(R (R Z6628 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z546,(R Z4326 u103 103),(R (R Z7617 u64 64) u128 128),Z546⟩,⟨Z1735,(R Z5249 u87 87),Z1735,Z1735⟩,⟨Z2598,Z5791,Z2598,Z2598⟩,⟨Z3418,(R Z6897 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4541 u103 103),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1952,(R Z5356 u90 90),Z1952,Z1952⟩,⟨(R u53 Z2732 53),Z6077,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R (R Z7026 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,Z7246,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z4720,Z1151,Z1151⟩,⟨Z2216,Z5485,Z2216,Z2216⟩,⟨(R u121 Z2931 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4236 u87 87),Z7456,(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R Z5159 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2389 78),(R Z5718 u103 103),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3098,(R Z6678 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z587 68),Z4352,(R (R Z7682 u46 46) u47 47),(R u68 Z587 68)⟩,⟨Z1789,(R (R Z5268 u87 87) u106 106),Z1789,Z1789⟩,⟨Z2635,Z5822,Z2635,Z2635⟩,⟨Z3531,Z6924,Z3531,Z3531⟩⟩,⟨⟨Z885,(R Z4570 u106 106),(R (R Z7842 u64 64) u128 128),Z885⟩,⟨Z1976,(R (R Z5377 u90 90) u106 106),Z1976,Z1976⟩,⟨(R u117 Z2751 117),Z6150,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3727,Z7077,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4142 u86 86),(R (R Z7282 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),(R (R Z5073 u86 86) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R (R Z5653 u103 103) u106 106),Z2241,Z2241⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6474,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z384,(R Z4266 u90 90),(R (R (R Z7487 u47 47) u64 64) u128 128),Z384⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5179 u86 86),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5740 u103 103),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4484,(R Z7724 u47 47),(R u78 Z685 78)⟩,⟨(R u4 Z1837 4),(R Z5288 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z5849,Z2683,Z2683⟩,⟨Z3575,Z6957,Z3575,Z3575⟩⟩,⟨⟨Z958,Z4600,Z958,Z958⟩,⟨Z2039,(R Z5398 u90 90),Z2039,Z2039⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6224 u47 47),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3775,Z7137,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7179,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z4652,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2081 u103 103),Z5449,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2880 u64 64),Z6306,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4188 u86 86),(R Z7367 u47 47),(R u65 Z207 65)⟩,⟨Z1363,(R Z5098 u86 86),Z1363,Z1363⟩,⟨Z2278,Z5680,Z2278,Z2278⟩,⟨(R u57 Z3013 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4297 u90 90),(R (R (R Z7565 u47 47) u64 64) u128 128),Z493⟩,⟨(R u96 Z1649 96),(R Z5210 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5771 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,(R Z6852 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z717 15),(R Z4522 u103 103),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u117 Z1907 117),(R Z5318 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z6030,Z2715,Z2715⟩,⟨Z3642,Z7007,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R (R Z7214 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,Z4690,Z1077,Z1077⟩,⟨(R Z2157 u46 46),(R Z5470 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),Z6358,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4218 u87 87),(R (R Z7422 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1390,(R (R Z5144 u86 86) u103 103),Z1390,Z1390⟩,⟨Z2325,Z5702,Z2325,Z2325⟩,⟨(R Z3073 u64 64),Z6646,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4333,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),(R Z5253 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z5796,Z2602,Z2602⟩,⟨Z3462,Z6901,Z3462,Z3462⟩⟩,⟨⟨(R u96 Z804 96),(R Z4550 u103 103),(R Z7824 u47 47),(R u96 Z804 96)⟩,⟨Z1962,(R Z5362 u90 90),Z1962,Z1962⟩,⟨(R u117 Z2738 117),(R Z6092 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3707,(R (R Z7031 u46 46) u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3934 u106 106),(R Z7262 u47 47),(R u4 Z145 4)⟩,⟨Z1182,(R (R (R Z5057 u86 86) u87 87) u90 90),Z1182,Z1182⟩,⟨Z2222,Z5490,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6418,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4240 u87 87),(R Z7464 u46 46),(R u4 Z352 4)⟩,⟨Z1429,(R Z5164 u86 86),Z1429,Z1429⟩,⟨Z2433,(R Z5724 u103 103),Z2433,Z2433⟩,⟨Z3102,(R (R Z6688 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z595,Z4356,Z7697,Z595⟩,⟨Z1815,(R (R Z5272 u87 87) u106 106),Z1815,Z1815⟩,⟨Z2658,Z5828,Z2658,Z2658⟩,⟨Z3539,(R (R Z6931 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z914 u90 90),(R Z4578 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z914 u90 90)⟩,⟨(R Z1998 u47 47),(R Z5382 u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6166 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3733,Z7087,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4146 u86 86) u103 103),(R Z7290 u47 47),(R u68 Z165 68)⟩,⟨(R u121 Z1277 121),(R (R Z5079 u86 86) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5659 u103 103),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6486,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4273 u90 90) u106 106),Z7506,(R u1 Z396 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5184 u86 86),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2484,(R Z5747 u103 103),Z2484,Z2484⟩,⟨(R (R Z3237 u47 47) u61 61),Z6742,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4492,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u68 Z1853 68),(R Z5293 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z5861,Z2693,Z2693⟩,⟨Z3582,(R Z6967 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R Z968 u87 87),Z4608,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2047,(R Z5403 u90 90),Z2047,Z2047⟩,⟨(R u53 Z2809 53),Z6234,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3784,(R (R Z7144 u64 64) u128 128),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,(R (R Z7157 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u4 Z978 4),Z4624,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2067,(R Z5409 u90 90),Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4158 u86 86),Z7299,(R u68 Z170 68)⟩,⟨(R Z1310 u30 30),(R (R Z5084 u86 86) u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2254,(R Z5665 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2956 57),Z6502,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u90 90),(R Z7536 u47 47),(R u65 Z424 65)⟩,⟨(R u96 Z1586 96),(R (R Z5193 u87 87) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2493,(R Z5757 u106 106),Z2493,Z2493⟩,⟨(R Z3260 u128 128),Z6787,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4500,(R (R Z7775 u64 64) u128 128),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u68 Z1862 68),(R Z5300 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z5954,Z2700,Z2700⟩,⟨Z3591,(R Z6978 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,Z7186,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4671,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),(R Z5456 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,Z6324,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z218 65),(R Z4196 u87 87),(R Z7385 u47 47),(R u65 Z218 65)⟩,⟨Z1373,(R Z5129 u86 86),Z1373,Z1373⟩,⟨(R Z2291 u106 106),Z5686,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),Z6594,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z529,(R Z4303 u90 90),(R (R Z7577 u64 64) u128 128),Z529⟩,⟨(R u65 Z1698 65),(R Z5216 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5778 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R (R Z6873 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4530 u103 103),Z7801,(R (R u15 Z731 15) u47 47)⟩,⟨Z1931,(R Z5323 u90 90),Z1931,Z1931⟩,⟨(R u53 Z2722 53),Z6044,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3671,(R (R Z7015 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R (R Z7226 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),Z4700,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2189,Z5476,Z2189,Z2189⟩,⟨(R u57 Z2921 57),Z6377,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4226 u87 87),(R (R Z7433 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1398,(R (R Z5150 u86 86) u106 106),Z1398,Z1398⟩,⟨Z2344,(R (R Z5710 u103 103) u106 106),Z2344,Z2344⟩,⟨(R Z3078 u64 64),(R Z6662 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4340,(R Z7656 u46 46),(R u4 Z564 4)⟩,⟨Z1765,(R (R Z5260 u87 87) u103 103),Z1765,Z1765⟩,⟨Z2610,Z5808,Z2610,Z2610⟩,⟨Z3472,Z6910,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z4558 u106 106),(R (R Z7832 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1967,(R (R Z5369 u90 90) u103 103),Z1967,Z1967⟩,⟨(R u117 Z2743 117),Z6110,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3716,Z7038,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4124 u86 86) u87 87),(R (R Z7271 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1205,(R (R Z5064 u86 86) u87 87),Z1205,Z1205⟩,⟨Z2233,Z5498,Z2233,Z2233⟩,⟨(R u121 Z2940 121),(R Z6438 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4249 u87 87),(R Z7476 u47 47),(R u68 Z367 68)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5169 u86 86),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5729 u103 103),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4367,(R (R Z7711 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u4 Z1825 4),(R Z5278 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z5836,Z2665,Z2665⟩,⟨Z3548,Z6940,Z3548,Z3548⟩⟩,⟨⟨Z930,(R Z4587 u106 106),Z930,Z930⟩,⟨Z2030,(R Z5390 u90 90),Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z6182,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,(R (R Z7106 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R Z7164 u47 47),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z4633,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2072,(R Z5416 u90 90),Z2072,Z2072⟩,⟨(R u117 Z2834 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4167 u86 86),(R (R Z7306 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1341,(R (R Z5091 u86 86) u103 103),Z1341,Z1341⟩,⟨Z2266,(R Z5669 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3000 57),Z6514,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4288 u90 90),(R (R Z7551 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5200 u87 87) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2502,(R Z5763 u106 106),Z2502,Z2502⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z706 15),Z4510,(R (R Z7786 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u53 Z1874 53),(R Z5306 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z6006,Z2705,Z2705⟩,⟨Z3596,Z6990,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7193,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z4677,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2125 121),(R Z5460 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,(R Z6334 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4210 u87 87) u103 103),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1379,(R Z5134 u86 86),Z1379,Z1379⟩,⟨Z2295,Z5693,Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z6602,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,(R Z4312 u90 90),(R Z7601 u46 46),Z543⟩,⟨Z1724,(R Z5221 u87 87),Z1724,Z1724⟩,⟨Z2581,(R Z5783 u106 106),Z2581,Z2581⟩,⟨Z3413,(R (R Z6883 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4537 u103 103),(R Z7808 u46 46),(R (R Z784 u14 14) u32 32)⟩,⟨Z1947,(R (R Z5353 u90 90) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z6058,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R (R Z7021 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R (R Z7237 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4711,Z1135,Z1135⟩,⟨(R Z2212 u47 47),Z5482,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6390 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4230 u87 87),(R (R Z7443 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R Z1417 u32 32),(R (R Z5154 u86 86) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2376,(R (R Z5714 u103 103) u106 106),Z2376,Z2376⟩,⟨Z3092,(R (R Z6672 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z580 68),Z4346,(R (R Z7672 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1782,(R (R Z5264 u87 87) u103 103),Z1782,Z1782⟩,⟨Z2632,Z5817,Z2632,Z2632⟩,⟨Z3527,Z6917,Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z4566 u106 106),(R (R Z7837 u46 46) u47 47),Z864⟩,⟨Z1973,(R (R Z5374 u90 90) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6142,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,(R (R Z7067 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4129 u86 86),(R (R Z7277 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u96 Z1228 96),(R (R Z5068 u86 86) u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2238,Z5503,Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4254 u90 90),(R (R Z7483 u46 46) u47 47),(R u68 Z377 68)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5175 u86 86),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2472,(R Z5734 u103 103),Z2472,Z2472⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z6716,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4474 u106 106),(R Z7719 u46 46),(R u78 Z682 78)⟩,⟨(R u4 Z1833 4),(R Z5285 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z5842,Z2671,Z2671⟩,⟨Z3566,(R (R Z6945 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z942,Z4596,Z942,Z942⟩,⟨Z2035,(R Z5394 u90 90),Z2035,Z2035⟩,⟨(R u117 Z2780 117),(R Z6217 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3760,Z7123,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R (R Z7172 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z4645,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2078 u103 103),Z5446,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2872,Z6300,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z186 1),(R Z4175 u86 86),(R (R Z7352 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1349,(R Z5095 u86 86),Z1349,Z1349⟩,⟨Z2274,Z5676,Z2274,Z2274⟩,⟨(R u57 Z3010 57),(R Z6524 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z464,(R Z4293 u90 90),(R (R Z7560 u64 64) u128 128),Z464⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5204 u87 87) u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R Z2506 u128 128),(R Z5768 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,(R (R Z6828 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z711 15),(R Z4518 u103 103),(R (R Z7791 u46 46) u47 47),(R u15 Z711 15)⟩,⟨(R u53 Z1887 53),(R Z5315 u90 90),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2710,Z6022,Z2710,Z2710⟩,⟨Z3635,Z7004,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7199 u47 47),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),Z4683,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2138,(R Z5466 u106 106),Z2138,Z2138⟩,⟨(R Z2909 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4215 u87 87) u106 106),(R Z7408 u47 47),(R u78 Z269 78)⟩,⟨Z1387,(R (R Z5141 u86 86) u103 103),Z1387,Z1387⟩,⟨(R (R Z2320 u46 46) u61 61),Z5698,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3052,Z6630,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R Z4328 u103 103),(R (R Z7622 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1741,(R Z5250 u87 87),Z1741,Z1741⟩,⟨Z2599,Z5792,Z2599,Z2599⟩,⟨Z3422,(R Z6898 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z799 78),(R Z4542 u103 103),(R (R Z7817 u64 64) u128 128),(R u78 Z799 78)⟩,⟨Z1954,(R Z5358 u90 90),Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6078,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R Z7027 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R (R Z7247 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z4725,Z1153,Z1153⟩,⟨Z2219,Z5487,Z2219,Z2219⟩,⟨(R u121 Z2932 121),Z6402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4237 u87 87),(R Z7457 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1425 96),(R Z5160 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5719 u103 103),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3099 u128 128),Z6682,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4353,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1799,(R (R Z5269 u87 87) u106 106),Z1799,Z1799⟩,⟨Z2639,Z5823,Z2639,Z2639⟩,⟨Z3534,Z6927,Z3534,Z3534⟩⟩,⟨⟨Z887,(R Z4572 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),Z887⟩,⟨Z1978,(R (R Z5378 u90 90) u106 106),Z1978,Z1978⟩,⟨(R u117 Z2752 117),(R Z6154 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,(R Z7078 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4143 u86 86),(R (R Z7286 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5076 u86 86) u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2242,(R Z5654 u103 103),Z2242,Z2242⟩,⟨(R u57 Z2948 57),(R Z6478 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R (R Z4269 u90 90) u103 103),(R (R Z7488 u64 64) u128 128),Z387⟩,⟨(R u29 Z1566 29),(R Z5180 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5742 u103 103),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6733,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4488,(R (R Z7726 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1838 4),(R Z5289 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z5853,Z2684,Z2684⟩,⟨Z3577,(R (R Z6958 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R Z964 u87 87),Z4604,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2040,(R Z5399 u90 90),Z2040,Z2040⟩,⟨Z2806,Z6226,Z2806,Z2806⟩,⟨Z3778,(R Z7141 u46 46),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7180,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z4656,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2082,Z5450,Z2082,Z2082⟩,⟨(R Z2881 u64 64),Z6308,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4189 u87 87) u90 90),Z7368,(R u65 Z208 65)⟩,⟨Z1364,(R Z5099 u86 86),Z1364,Z1364⟩,⟨Z2285,Z5681,Z2285,Z2285⟩,⟨(R u57 Z3014 57),Z6577,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4298 u90 90),(R (R Z7566 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5211 u87 87) u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5773 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,(R Z6853 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z719 15),(R Z4524 u103 103),(R (R Z7796 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u117 Z1914 117),(R Z5319 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2716,Z6033,Z2716,Z2716⟩,⟨Z3644,(R (R Z7008 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,Z7216,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨(R Z2159 u46 46),(R Z5472 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2916 57),Z6366,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4220 u87 87),Z7423,(R u15 Z301 15)⟩,⟨Z1391,(R (R Z5145 u86 86) u103 103),Z1391,Z1391⟩,⟨Z2332,Z5704,Z2332,Z2332⟩,⟨(R Z3074 u64 64),(R (R Z6650 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4334,(R (R Z7632 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1761,(R Z5254 u87 87),Z1761,Z1761⟩,⟨Z2606,Z5797,Z2606,Z2606⟩,⟨Z3465,Z6902,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z814 1),(R Z4552 u103 103),(R (R Z7826 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1963,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2739 117),Z6094,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3708,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3938,Z7263,(R u4 Z146 4)⟩,⟨Z1185,(R (R Z5058 u86 86) u87 87),Z1185,Z1185⟩,⟨Z2224,Z5493,Z2224,Z2224⟩,⟨(R u121 Z2936 121),Z6422,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4241 u87 87),(R (R Z7467 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1430,(R Z5165 u86 86),Z1430,Z1430⟩,⟨Z2439,(R Z5725 u103 103),Z2439,Z2439⟩,⟨(R Z3103 u128 128),(R (R Z6690 u46 46) u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,Z4357,(R Z7701 u46 46),Z599⟩,⟨(R Z1816 u103 103),(R (R Z5273 u87 87) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,Z5829,Z2659,Z2659⟩,⟨Z3540,Z6934,Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4579 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z915 u86 86) u90 90)⟩,⟨Z2000,(R Z5383 u90 90),Z2000,Z2000⟩,⟨(R u53 Z2756 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3735,Z7088,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4148 u86 86) u103 103),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5080 u86 86) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2246,(R Z5660 u103 103),Z2246,Z2246⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6490 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4274 u90 90) u106 106),(R Z7508 u46 46),(R u65 Z415 65)⟩,⟨(R u15 Z1570 15),(R Z5186 u86 86),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2485,(R Z5749 u103 103),Z2485,Z2485⟩,⟨Z3256,(R (R Z6747 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z691 78),Z4494,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R u68 Z1854 68),(R Z5294 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z5863,Z2694,Z2694⟩,⟨Z3583,Z6969,Z3583,Z3583⟩⟩,⟨⟨(R Z969 u87 87),Z4609,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2052,(R Z5404 u90 90),Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z6242,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3786,Z7145,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R Z7159 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z4625,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2068,(R Z5411 u90 90),Z2068,Z2068⟩,⟨(R u53 Z2821 53),(R Z6278 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4160 u86 86),Z7302,(R u68 Z171 68)⟩,⟨(R Z1311 u30 30),(R (R Z5085 u86 86) u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2255,(R Z5666 u106 106),Z2255,Z2255⟩,⟨(R u121 Z2974 121),Z6506,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4281 u90 90),(R (R Z7538 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R Z5196 u87 87) u90 90),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2495,(R Z5758 u106 106),Z2495,Z2495⟩,⟨(R Z3261 u128 128),(R Z6789 u46 46),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4501,(R Z7779 u47 47),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u68 Z1863 68),(R Z5302 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2701,Z5970,Z2701,Z2701⟩,⟨Z3593,(R Z6979 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R (R Z7187 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2099 57),(R Z5457 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2897,Z6326,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z219 65),(R Z4206 u87 87),(R (R Z7387 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1375,(R Z5130 u86 86),Z1375,Z1375⟩,⟨(R Z2292 u106 106),Z5687,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3029 121),(R (R Z6597 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z535,(R Z4309 u90 90),(R Z7584 u46 46),Z535⟩,⟨(R u65 Z1700 65),(R Z5217 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5779 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,(R (R Z6877 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4532 u103 103),(R (R Z7802 u64 64) u128 128),Z758⟩,⟨Z1937,(R Z5324 u90 90),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z6046,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7017,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7227,Z88⟩,⟨Z1130,Z4706,Z1130,Z1130⟩,⟨Z2191,Z5477,Z2191,Z2191⟩,⟨(R u57 Z2922 57),Z6378,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4227 u87 87),Z7439,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1403,(R (R Z5151 u86 86) u106 106),Z1403,Z1403⟩,⟨Z2345,(R (R Z5711 u103 103) u106 106),Z2345,Z2345⟩,⟨Z3086,Z6666,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z566 4),Z4343,(R Z7657 u47 47),(R u4 Z566 4)⟩,⟨Z1770,(R (R Z5261 u87 87) u103 103),Z1770,Z1770⟩,⟨Z2611,Z5811,Z2611,Z2611⟩,⟨Z3495,(R Z6913 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R Z4560 u106 106),(R Z7833 u46 46),(R u65 Z849 65)⟩,⟨Z1968,(R (R Z5370 u90 90) u103 103),Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z6112,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3718,Z7042,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4126 u86 86) u90 90),(R Z7274 u46 46),(R u4 Z152 4)⟩,⟨(R Z1207 u32 32),(R (R Z5065 u86 86) u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z5499,Z2234,Z2234⟩,⟨(R u121 Z2941 121),(R Z6440 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4250 u87 87),(R (R Z7478 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5171 u86 86),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5731 u103 103),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4368,(R Z7714 u46 46),(R u78 Z679 78)⟩,⟨(R u4 Z1827 4),(R Z5281 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z5838,Z2666,Z2666⟩,⟨Z3550,Z6941,Z3550,Z3550⟩⟩,⟨⟨Z935,(R Z4588 u106 106),Z935,Z935⟩,⟨Z2032,(R Z5391 u90 90),Z2032,Z2032⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6190,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3756,Z7112,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R (R Z7166 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4634,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2073,(R Z5443 u103 103),Z2073,Z2073⟩,⟨(R u117 Z2843 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z175,(R Z4169 u86 86),(R (R Z7331 u64 64) u128 128),Z175⟩,⟨Z1343,(R (R Z5092 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2267,(R Z5671 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3001 57),(R Z6517 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,(R Z4289 u90 90),(R Z7553 u46 46),Z436⟩,⟨(R u96 Z1637 96),(R (R Z5201 u87 87) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2503 u128 128),(R Z5764 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3335,(R (R Z6817 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z707 15),Z4512,(R Z7787 u46 46),(R u15 Z707 15)⟩,⟨(R u53 Z1879 53),(R Z5307 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2706,Z6010,Z2706,Z2706⟩,⟨Z3613,(R (R Z6991 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7194,(R u65 Z31 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z4678,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u121 Z2126 121),(R Z5461 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),(R Z6338 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4212 u87 87) u103 103),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1381,(R Z5137 u86 86),Z1381,Z1381⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5694,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),(R Z6618 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4324,(R (R Z7604 u64 64) u128 128),(R Z544 u79 79)⟩,⟨Z1729,(R (R Z5247 u87 87) u103 103),Z1729,Z1729⟩,⟨Z2582,(R Z5785 u106 106),Z2582,Z2582⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4538 u103 103),(R (R Z7811 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1949 u46 46),(R Z5354 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2729 53),Z6070,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z7023 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,Z7242,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z4717,Z1137,Z1137⟩,⟨(R Z2214 u47 47),Z5483,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6394,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4232 u87 87),Z7454,(R u4 Z340 4)⟩,⟨Z1418,(R (R Z5156 u86 86) u106 106),Z1418,Z1418⟩,⟨(R u78 Z2378 78),(R (R Z5716 u103 103) u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3093,(R Z6673 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z581 68),Z4347,(R (R Z7677 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1787,(R (R Z5265 u87 87) u103 103),Z1787,Z1787⟩,⟨Z2633,Z5818,Z2633,Z2633⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩,⟨⟨Z877,(R Z4567 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),Z877⟩,⟨Z1974,(R (R Z5375 u90 90) u106 106),Z1974,Z1974⟩,⟨(R u117 Z2749 117),Z6145,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,Z7070,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4130 u86 86),(R Z7280 u47 47),(R u68 Z159 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5070 u86 86) u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2239,Z5505,Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z6450,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4255 u90 90),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1553,(R Z5177 u86 86),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5737 u103 103),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),Z6719,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4475 u106 106),(R Z7720 u47 47),(R u78 Z683 78)⟩,⟨(R u4 Z1834 4),(R Z5286 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,Z5843,Z2674,Z2674⟩,⟨Z3568,Z6953,Z3568,Z3568⟩⟩,⟨⟨Z947,Z4597,Z947,Z947⟩,⟨Z2036,(R Z5396 u90 90),Z2036,Z2036⟩,⟨(R u117 Z2782 117),(R Z6218 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3762,(R Z7124 u46 46),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z7173,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4648,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2079 u103 103),Z5447,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2875,Z6302,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z202 65),(R Z4185 u86 86),Z7365,(R u65 Z202 65)⟩,⟨Z1355,(R Z5096 u86 86),Z1355,Z1355⟩,⟨Z2275,Z5677,Z2275,Z2275⟩,⟨(R u57 Z3011 57),Z6526,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4294 u90 90),(R Z7562 u46 46),(R Z466 u14 14)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5205 u87 87) u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2507,(R Z5769 u106 106),Z2507,Z2507⟩,⟨Z3351,Z6833,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z713 15),(R Z4520 u103 103),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u117 Z1903 117),(R (R Z5316 u90 90) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2713,(R (R Z6026 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3637,(R Z7005 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R (R Z7201 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z4684,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2140,(R Z5467 u106 106),Z2140,Z2140⟩,⟨(R Z2910 u128 128),Z6350,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4216 u87 87) u106 106),(R (R Z7410 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1388,(R (R Z5142 u86 86) u103 103),Z1388,Z1388⟩,⟨(R (R Z2321 u47 47) u61 61),Z5699,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3068,Z6634,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z551 4),(R Z4329 u106 106),(R (R Z7626 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1744,(R Z5251 u87 87),Z1744,Z1744⟩,⟨Z2600,Z5793,Z2600,Z2600⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4544 u103 103),(R (R Z7822 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1955,(R Z5359 u90 90),Z1955,Z1955⟩,⟨(R (R u53 Z2736 53) u61 61),Z6082,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3692,(R Z7028 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3910 u90 90),Z7260,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,Z4726,Z1154,Z1154⟩,⟨Z2220,Z5488,Z2220,Z2220⟩,⟨(R u121 Z2933 121),Z6406,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4238 u87 87),(R Z7458 u47 47),(R u4 Z347 4)⟩,⟨(R u96 Z1426 96),(R Z5161 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2428,(R Z5721 u103 103),Z2428,Z2428⟩,⟨(R Z3100 u128 128),(R (R Z6685 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4354,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R Z1813 u103 103),(R (R Z5270 u87 87) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2646,Z5824,Z2646,Z2646⟩,⟨Z3536,(R Z6928 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4574 u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1984,(R (R Z5379 u90 90) u106 106),Z1984,Z1984⟩,⟨Z2753,(R Z6158 u47 47),Z2753,Z2753⟩,⟨Z3730,(R Z7079 u47 47),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4144 u86 86),(R (R Z7287 u46 46) u47 47),(R u68 Z163 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2243,(R Z5655 u103 103),Z2243,Z2243⟩,⟨(R u57 Z2949 57),(R Z6482 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4270 u90 90) u103 103),(R Z7497 u46 46),(R u1 Z389 1)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5182 u86 86),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2481,(R Z5744 u103 103),Z2481,Z2481⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6734,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4490,(R (R Z7727 u46 46) u47 47),(R u78 Z687 78)⟩,⟨(R u68 Z1848 68),(R Z5291 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2689,Z5856,Z2689,Z2689⟩,⟨Z3579,Z6964,Z3579,Z3579⟩⟩,⟨⟨(R Z966 u87 87),Z4605,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2044,(R Z5400 u90 90),Z2044,Z2044⟩,⟨(R u53 Z2807 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3780,(R Z7142 u47 47),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7183,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z4658,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,Z5451,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z6318,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4190 u87 87) u90 90),(R (R Z7369 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1367,(R Z5101 u86 86),Z1367,Z1367⟩,⟨Z2287,Z5682,Z2287,Z2287⟩,⟨(R u57 Z3015 57),Z6581,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4300 u90 90),Z7567,(R u15 Z506 15)⟩,⟨(R u1 Z1663 1),(R (R Z5212 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5774 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,(R (R Z6855 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z722 15),(R Z4526 u103 103),Z7797,(R u15 Z722 15)⟩,⟨(R u117 Z1917 117),(R Z5320 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2717,Z6034,Z2717,Z2717⟩,⟨Z3647,Z7010,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,Z7220,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),Z4694,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,Z5473,Z2160,Z2160⟩,⟨(R u57 Z2917 57),Z6368,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,(R Z4221 u87 87),Z7428,Z304⟩,⟨Z1392,(R (R Z5147 u86 86) u103 103),Z1392,Z1392⟩,⟨Z2334,Z5706,Z2334,Z2334⟩,⟨(R Z3075 u64 64),(R (R Z6652 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4336,(R Z7639 u46 46),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),(R Z5255 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z5798,Z2607,Z2607⟩,⟨Z3467,Z6905,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z825 1),(R Z4553 u106 106),(R (R Z7827 u46 46) u47 47),(R u1 Z825 1)⟩,⟨Z1964,(R (R Z5364 u90 90) u103 103),Z1964,Z1964⟩,⟨(R u117 Z2740 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3710,(R Z7034 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3962,(R (R Z7264 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1186,(R (R Z5061 u86 86) u87 87),Z1186,Z1186⟩,⟨Z2225,Z5494,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z6425,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4242 u87 87),(R Z7471 u47 47),(R u68 Z361 68)⟩,⟨(R u96 Z1438 96),(R Z5166 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2448 u103 103),(R Z5726 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3104 u128 128),(R (R Z6692 u46 46) u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4358,(R Z7702 u47 47),(R u29 (R u15 Z615 15) 29)⟩,⟨(R Z1817 u103 103),(R (R Z5274 u87 87) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z5831,Z2660,Z2660⟩,⟨Z3542,Z6935,Z3542,Z3542⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4580 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2001 u47 47),(R Z5386 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2757 53),Z6170,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3737,(R Z7091 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4150 u86 86) u106 106),(R (R Z7292 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1291,(R (R Z5081 u86 86) u90 90),Z1291,Z1291⟩,⟨Z2247,(R Z5662 u103 103),Z2247,Z2247⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6492 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4275 u90 90) u106 106),(R (R Z7511 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1571,(R Z5187 u86 86),Z1571,Z1571⟩,⟨Z2487,(R Z5751 u103 103),Z2487,Z2487⟩,⟨Z3257,(R Z6761 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4496,(R (R Z7732 u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u68 Z1857 68),(R Z5295 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2696,Z5865,Z2696,Z2696⟩,⟨Z3585,(R (R Z6970 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z970,Z4612,Z970,Z970⟩,⟨Z2053,(R Z5405 u90 90),Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z6246,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3787,(R (R Z7151 u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7160 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z4628,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2070,(R Z5412 u90 90),Z2070,Z2070⟩,⟨(R u53 Z2822 53),(R Z6282 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4164 u86 86),(R Z7303 u46 46),(R u68 Z172 68)⟩,⟨Z1312,(R (R Z5087 u86 86) u90 90),Z1312,Z1312⟩,⟨Z2259,(R Z5667 u106 106),Z2259,Z2259⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6509,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u90 90),(R Z7548 u46 46),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z5197 u87 87) u90 90) u103 103),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2498,(R Z5760 u106 106),Z2498,Z2498⟩,⟨Z3263,(R (R Z6792 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4502,(R (R Z7781 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u68 Z1864 68),(R Z5303 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,Z5974,Z2703,Z2703⟩,⟨Z3594,Z6980,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,Z7190,(R u65 Z28 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨(R u121 Z2121 121),(R Z5458 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,Z6330,Z2898,Z2898⟩⟩,⟨⟨Z225,(R Z4208 u87 87),(R (R Z7391 u64 64) u128 128),Z225⟩,⟨Z1377,(R Z5131 u86 86),Z1377,Z1377⟩,⟨Z2293,Z5689,Z2293,Z2293⟩,⟨(R u121 Z3036 121),(R (R Z6598 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4310 u90 90),Z7586,(R Z540 u79 79)⟩,⟨Z1706,(R Z5218 u87 87),Z1706,Z1706⟩,⟨Z2560,(R Z5780 u106 106),Z2560,Z2560⟩,⟨Z3382,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z765 15),(R Z4534 u103 103),(R Z7804 u46 46),(R u15 Z765 15)⟩,⟨Z1943,(R Z5326 u90 90),Z1943,Z1943⟩,⟨(R u53 Z2725 53),Z6050,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,(R Z7018 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,Z7229,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨Z2198,Z5478,Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6382,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,(R Z4228 u87 87),(R Z7440 u46 46),Z334⟩,⟨Z1404,(R (R Z5152 u86 86) u106 106),Z1404,Z1404⟩,⟨Z2346,(R (R Z5712 u103 103) u106 106),Z2346,Z2346⟩,⟨Z3087,(R (R Z6669 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z574 68),Z4344,(R (R Z7659 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1771,(R (R Z5262 u87 87) u103 103),Z1771,Z1771⟩,⟨Z2613,Z5813,Z2613,Z2613⟩,⟨Z3498,(R Z6914 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R Z4564 u106 106),(R Z7834 u47 47),(R u65 Z851 65)⟩,⟨Z1971,(R (R Z5372 u90 90) u103 103),Z1971,Z1971⟩,⟨(R u117 Z2745 117),Z6122,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3719,(R (R Z7052 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4127 u86 86) u90 90),(R Z7275 u47 47),(R u4 Z153 4)⟩,⟨(R Z1208 u32 32),(R (R Z5066 u86 86) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,Z5500,Z2236,Z2236⟩,⟨(R u121 Z2942 121),Z6442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4252 u87 87),(R Z7479 u46 46),(R u68 Z372 68)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5173 u86 86),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5732 u103 103),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4472 u103 103),(R Z7715 u47 47),(R u78 Z680 78)⟩,⟨(R u4 Z1828 4),(R Z5282 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3563,(R Z6942 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z938,Z4589,Z938,Z938⟩,⟨Z2033,(R Z5392 u90 90),Z2033,Z2033⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6206,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3758,(R Z7114 u46 46),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z4637,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2076,(R Z5444 u106 106),Z2076,Z2076⟩,⟨(R (R Z2857 u87 87) u103 103),Z6294,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4172 u86 86),Z7334,(R u1 Z176 1)⟩,⟨Z1346,(R Z5093 u86 86),Z1346,Z1346⟩,⟨Z2268,Z5672,Z2268,Z2268⟩,⟨(R u57 Z3002 57),(R Z6518 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4290 u90 90),(R (R Z7556 u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R u96 Z1638 96),(R (R Z5202 u87 87) u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2504 u128 128),(R Z5765 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4513 u103 103) u106 106),(R Z7788 u47 47),(R u15 Z708 15)⟩,⟨(R u53 Z1883 53),(R Z5309 u87 87),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2707,(R Z6014 u46 46),Z2707,Z2707⟩,⟨Z3620,Z7002,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7197,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z4679,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2128 121),(R Z5463 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),Z6342,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4213 u87 87) u106 106),(R (R Z7397 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1384,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5695,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3040 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4325 u103 103),(R (R Z7611 u64 64) u128 128),(R Z545 u79 79)⟩,⟨Z1734,(R (R Z5248 u87 87) u106 106),Z1734,Z1734⟩,⟨Z2585,(R Z5787 u106 106),Z2585,Z2585⟩,⟨Z3417,Z6895,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z797 78),(R Z4540 u103 103),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R Z1950 u46 46),(R Z5355 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2731 53),Z6074,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,(R Z7024 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R Z7244 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z4718,Z1146,Z1146⟩,⟨(R Z2215 u47 47),Z5484,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4234 u87 87),Z7455,(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),(R Z5158 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2383 78),(R Z5717 u103 103),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3094,(R Z6674 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z586 68),Z4350,(R (R Z7681 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1788,(R (R Z5267 u87 87) u103 103),Z1788,Z1788⟩,⟨Z2634,Z5819,Z2634,Z2634⟩,⟨Z3530,Z6923,Z3530,Z3530⟩⟩,⟨⟨Z882,(R Z4568 u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),Z882⟩,⟨Z1975,(R (R Z5376 u90 90) u106 106),Z1975,Z1975⟩,⟨(R u117 Z2750 117),Z6146,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3726,Z7071,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4131 u86 86),Z7281,(R u68 Z160 68)⟩,⟨Z1235,(R (R Z5072 u86 86) u87 87),Z1235,Z1235⟩,⟨Z2240,Z5507,Z2240,Z2240⟩,⟨Z2946,Z6469,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z379 68),(R Z4256 u90 90),(R Z7486 u47 47),(R u68 Z379 68)⟩,⟨(R u29 Z1564 29),(R Z5178 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5738 u103 103),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3211,Z6725,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4482,(R (R Z7722 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u4 Z1836 4),(R Z5287 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z5846,Z2677,Z2677⟩,⟨Z3574,(R Z6955 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z952,Z4599,Z952,Z952⟩,⟨Z2038,(R Z5397 u90 90),Z2038,Z2038⟩,⟨(R u117 Z2785 117),(R Z6222 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3763,(R (R Z7127 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7176,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4650,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2080 u103 103),Z5448,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,Z6304,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z206 65),(R Z4186 u86 86),(R Z7366 u46 46),(R u65 Z206 65)⟩,⟨Z1358,(R Z5097 u86 86),Z1358,Z1358⟩,⟨Z2276,Z5679,Z2276,Z2276⟩,⟨(R u57 Z3012 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4296 u90 90),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5207 u87 87) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5770 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z716 15),(R Z4521 u103 103),(R Z7794 u47 47),(R u15 Z716 15)⟩,⟨(R u117 Z1905 117),(R (R Z5317 u90 90) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2714,(R (R Z6028 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3641,(R Z7006 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R Z7212 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z4689,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2151,(R Z5469 u106 106),Z2151,Z2151⟩,⟨(R Z2911 u128 128),Z6354,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z281,(R Z4217 u87 87),Z7412,Z281⟩,⟨Z1389,(R (R Z5143 u86 86) u103 103),Z1389,Z1389⟩,⟨Z2322,Z5701,Z2322,Z2322⟩,⟨Z3072,(R Z6642 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R Z4330 u106 106),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1750,(R Z5252 u87 87),Z1750,Z1750⟩,⟨Z2601,Z5795,Z2601,Z2601⟩,⟨Z3430,(R (R Z6900 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z803 96),(R Z4549 u103 103),(R Z7823 u46 46),(R u96 Z803 96)⟩,⟨Z1961,(R Z5360 u90 90),Z1961,Z1961⟩,⟨(R u117 Z2737 117),(R Z6090 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,(R (R Z7030 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3914,(R Z7261 u46 46),(R u4 Z144 4)⟩,⟨Z1155,Z4727,Z1155,Z1155⟩,⟨Z2221,Z5489,Z2221,Z2221⟩,⟨(R u121 Z2934 121),Z6414,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4239 u87 87),(R (R Z7460 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1427 96),(R Z5162 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2430,(R Z5722 u103 103),Z2430,Z2430⟩,⟨(R Z3101 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4355,(R (R Z7687 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1814 u103 103),(R (R Z5271 u87 87) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z5827,Z2649,Z2649⟩,⟨Z3538,(R Z6929 u47 47),Z3538,Z3538⟩⟩,⟨⟨(R Z913 u86 86),(R Z4577 u106 106),(R (R Z7848 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1990,(R (R Z5381 u90 90) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2754 53),Z6162,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3732,(R (R Z7081 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4145 u86 86) u103 103),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5658 u103 103),Z2244,Z2244⟩,⟨(R u57 Z2950 57),(R Z6484 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4272 u90 90) u103 103),(R (R Z7500 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u29 Z1568 29),(R Z5183 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2482,(R Z5746 u103 103),Z2482,Z2482⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6740,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4491,(R Z7728 u46 46),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u68 Z1851 68),(R Z5292 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,Z5859,Z2691,Z2691⟩,⟨Z3581,Z6965,Z3581,Z3581⟩⟩,⟨⟨Z967,Z4606,Z967,Z967⟩,⟨Z2045,(R Z5402 u90 90),Z2045,Z2045⟩,⟨(R u53 Z2808 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3782,Z7143,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R Z7184 u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4660,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2086 57),Z5453,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,Z6320,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z213 65),(R Z4193 u87 87),(R (R Z7376 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1370,(R (R Z5127 u86 86) u103 103),Z1370,Z1370⟩,⟨(R Z2289 u106 106),Z5683,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3026 121),(R Z6588 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4301 u90 90),(R Z7574 u46 46),(R u15 Z512 15)⟩,⟨(R u65 Z1689 65),(R Z5214 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5775 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R Z6866 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4528 u103 103),(R Z7799 u46 46),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1919 u103 103),(R Z5321 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2718,Z6038,Z2718,Z2718⟩,⟨Z3649,(R Z7012 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R Z7223 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,Z4696,Z1099,Z1099⟩,⟨(R Z2161 u46 46),Z5474,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2918 57),Z6370,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4223 u87 87),(R Z7430 u46 46),(R (R Z328 u79 79) u87 87)⟩,⟨Z1393,(R (R Z5148 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2336,(R (R Z5708 u103 103) u106 106),Z2336,Z2336⟩,⟨Z3076,Z6654,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z561 4),Z4337,Z7641,(R u4 Z561 4)⟩,⟨(R Z1763 u106 106),(R Z5257 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z5802,Z2608,Z2608⟩,⟨Z3470,Z6908,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4556 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1965,(R (R Z5365 u90 90) u103 103),Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3712,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3970,(R Z7268 u46 46),(R u4 Z149 4)⟩,⟨Z1189,(R (R (R Z5062 u86 86) u87 87) u103 103),Z1189,Z1189⟩,⟨Z2228,Z5495,Z2228,Z2228⟩,⟨(R u121 Z2938 121),Z6426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4243 u87 87),(R (R Z7473 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 Z1439 96),(R Z5167 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5727 u103 103),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4365,Z7703,(R u78 Z632 78)⟩,⟨Z1818,(R (R Z5276 u87 87) u106 106),Z1818,Z1818⟩,⟨Z2661,Z5832,Z2661,Z2661⟩,⟨Z3543,Z6937,Z3543,Z3543⟩⟩,⟨⟨Z917,(R Z4585 u106 106),Z917,Z917⟩,⟨(R Z2002 u47 47),(R Z5387 u90 90),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6174,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3738,Z7100,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4152 u86 86) u106 106),Z7295,(R u68 Z168 68)⟩,⟨Z1302,(R (R Z5082 u86 86) u90 90),Z1302,Z1302⟩,⟨Z2248,(R Z5663 u106 106),Z2248,Z2248⟩,⟨(R u57 Z2954 57),Z6498,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4276 u90 90) u106 106),(R Z7518 u46 46),(R u65 Z421 65)⟩,⟨(R u15 Z1572 15),(R Z5189 u86 86),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2489,(R Z5753 u106 106),Z2489,Z2489⟩,⟨(R Z3258 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4498,(R Z7772 u46 46),(R u78 Z693 78)⟩,⟨(R u68 Z1859 68),(R Z5297 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,Z5867,Z2697,Z2697⟩,⟨Z3586,Z6975,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z973 4),Z4617,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2055,(R Z5407 u90 90),Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6266,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3789,(R Z7154 u46 46),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32395 ok32395)

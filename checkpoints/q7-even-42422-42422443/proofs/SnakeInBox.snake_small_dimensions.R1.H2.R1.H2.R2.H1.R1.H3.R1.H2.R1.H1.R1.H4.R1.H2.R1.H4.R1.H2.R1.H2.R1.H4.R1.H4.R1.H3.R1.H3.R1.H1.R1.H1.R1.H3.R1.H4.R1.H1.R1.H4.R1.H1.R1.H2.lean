import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33213 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 107763280150566) (lf 90117)) (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 8855392020763685584954) (lf 14295802051) (lf 14295802051)) (node (lf 16175145129) (lf 846758103201513484) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812062219) (lf 3424627) (lf 13154107460) (lf 1812062219)) (node (lf 3020251147) (lf 1080962874132037660) (lf 3020251147) (lf 3020251147)) (node (lf 1695823) (lf 1022399588180606988) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 6493947546356924235790) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 774706006252159006) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8855274911780210950174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 1022405086678351898) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 972880883537870868) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 1135006071070359604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 810743596478529582) (lf 1515577) (lf 1515577)) (node (lf 12913288357382577569822) (lf 11812167728) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211535) (lf 891817190159335450) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3375445) (lf 12752126000) (lf 1335435)) (node (lf 99517413531813) (lf 1135039056419192944) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177349128326) (lf 9372080998813587701818) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056429) (lf 6051252709085342334988) (lf 2056429) (lf 2056429))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 15570108510) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 1135020364117164060) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 16845471756) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057660081) (lf 101164599672846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 1134993976442454046) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 1080950779504443422) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1022408385615937568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 9932881940) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 1144016568860000314) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 954858784554647598) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 15235252318) (lf 1859779) (lf 1859779)) (node (lf 3391773) (lf 855780696961450016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3539291) (lf 120958627840056) (lf 188423)) (node (lf 127005338427555) (lf 1026907583170199580) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 9372026966613175435342) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 96766418878476) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 98959536390149) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304007577741) (lf 1144039658134208540) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 15234875406) (lf 1712335) (lf 1712335)) (node (lf 2056437) (lf 5903633724897170210836) (lf 2056437) (lf 2056437))) (node (node (lf 83573018345606) (lf 1135001672419213317) (lf 83573018345606) (lf 83573018345606)) (node (lf 837768498751226002) (lf 9371729710346070769708) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777877) (lf 124807187562532) (lf 1777877) (lf 1777877)) (node (lf 1139548161054703804) (lf 855780696290361366) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 52228882915351) (lf 1144027563976278094) (lf 52228882915351) (lf 52228882915351)) (node (lf 138551150198964) (lf 7822257255745224917044) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 124807858077766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 936836689732173856) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3506535) (lf 14765490268) (lf 1384583)) (node (lf 7046897705) (lf 810743593928343580) (lf 7046897705) (lf 7046897705)) (node (lf 13624713357) (lf 1080990361923141722) (lf 13624713357) (lf 13624713357)) (node (lf 8523751535) (lf 990868890144440332) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 125353386082332) (lf 5435957261) (lf 5435957261)) (node (lf 11142328842320922066958) (lf 7600842271570151194654) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107603027) (lf 16845537300) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 720657310548230164) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 1135002772669693998) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 8412670155297269645356) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 1022435873809694758) (lf 68725718556701) (lf 68725718556701)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479))) (node (node (lf 7010483411371519295630) (lf 125351037190149) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 21475295264) (lf 9371972909123995729972) (lf 21475295264) (lf 21475295264)) (node (lf 62129454243913) (lf 15235514460) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473717) (lf 12752027684) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 120957419880486) (lf 286731)) (node (lf 12013854883) (lf 1135032459349426276) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 1035930175722438714) (lf 15369674949) (lf 15369674949)) (node (lf 1007725) (lf 846759202713157644) (lf 1007725) (lf 1007725))) (node (node (lf 11476770955) (lf 3252619) (lf 990900775981645894) (lf 11476770955)) (node (lf 3959775243) (lf 954865381221548060) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784527) (lf 1022408384273760268) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856913457) (lf 6493974567954688507918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 810734803271188510) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 927828390697353246) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530389) (lf 1022418280818081818) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577798329) (lf 104463537520660) (lf 16577798329) (lf 16577798329))) (node (node (lf 837756402512576650) (lf 954865384510095418) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 466969) (lf 7822257252446690033710) (lf 466969) (lf 466969)) (node (lf 14564335777) (lf 1022425979412856888) (lf 14564335777) (lf 14564335777)) (node (lf 3326223) (lf 114359544709146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3408215) (lf 108863462883376) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1144046255204073479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 9371900865823608832078) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7674566187574735667212) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 90673421184014633310388236) (lf 1035944469373550620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074416656526) (lf 1022408384407977998) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8892402629997261095088) (lf 12751847438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840616371656237060) (lf 1144001175831429150) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026295952) (lf 8855464062964560855070) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376071191) (lf 124807321747488) (lf 6376071191) (lf 6376071191)) (node (lf 1007675) (lf 846761402407534614) (lf 1007675) (lf 1007675))) (node (node (lf 10477894764999764770828) (lf 954876379760590926) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911211163) (lf 1035923578652672046) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1540219) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408159) (lf 7674674284960909033504) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3162463) (lf 12752224350) (lf 1237127)) (node (lf 1035923583082487942) (lf 1144001175226662940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 1080980466318393428) (lf 15638077641) (lf 15638077641)) (node (lf 16175177957) (lf 101164465455116) (lf 16175177957) (lf 16175177957))) (node (node (lf 6420178585566483398790) (lf 113254932381701) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 1135039055815114780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948559) (lf 1022413882368851988) (lf 16174948559) (lf 16174948559)) (node (lf 2056439) (lf 5903651739295679725588) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 837765197128482862) (lf 1677910037) (lf 1677910037)) (node (lf 11363716797751741530148) (lf 9371756731943835041836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777817) (lf 1022425978070679588) (lf 1777817) (lf 1777817)) (node (lf 2089087) (lf 891816090379272214) (lf 2089087) (lf 2089087))) (node (node (lf 10551960966121102950414) (lf 116554273030151) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 105015911243935) (lf 7822347327737772490804) (lf 105015911243935) (lf 105015911243935)) (node (lf 13208364209916567371814) (lf 1022438075651555408) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3375405) (lf 120957017227296) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3359083) (lf 108864402604102) (lf 1384581)) (node (lf 15637749927) (lf 95663551791132) (lf 15637749927) (lf 15637749927)) (node (lf 14027366541) (lf 1144046255204073562) (lf 14027366541) (lf 14027366541)) (node (lf 7449927759) (lf 5682263785514463297550) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 126452897726492) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 9371729702649489375262) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 1022413882503069718) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 7305649324896429572116) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 1144009971924451374) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 1135001672419590188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072797) (lf 1022418282294476848) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 8117288053041151606810) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802154638) (lf 131948912263173) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1597507) (lf 9298239976024551850036) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 2056286) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473719) (lf 846773498109362214) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 101166881374256) (lf 1138821)) (node (lf 55528894341157) (lf 1080990361923141637) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181955) (lf 8486529196882861523002) (lf 5302181955) (lf 5302181955)) (node (lf 909387) (lf 6051225687487578062860) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3375485) (lf 972891875030270032) (lf 13624270987)) (node (lf 11611234443) (lf 1080966172666970140) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 124807321583628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 720654012013346830) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 954849991347306526) (lf 10403111059) (lf 10403111059)) (node (lf 7583703057) (lf 9371873817837565493278) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 1022425977399590938) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443449529) (lf 107762072190996) (lf 16443449529) (lf 16443449529))) (node (node (lf 102264984453258) (lf 1026922978548154426) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9297996778346138517550) (lf 1531963) (lf 1531963)) (node (lf 14765654176) (lf 1044959920468590648) (lf 14765654176) (lf 14765654176)) (node (lf 3227925) (lf 120956614574106) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3211609) (lf 11811930160) (lf 172037)) (node (lf 8412526040113757855876) (lf 1144052852273938439) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 1135020364117262414) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755))) (node (node (lf 43433863667727) (lf 138547525812229) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 125351037190172) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 124807321600014) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 891790797853736974) (lf 958563) (lf 958563))) (node (node (lf 954846693886673028) (lf 927836090164428844) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857203) (lf 9298194927933650157598) (lf 3959857203) (lf 3959857203)) (node (lf 6375923735) (lf 1022435873407041568) (lf 6375923735) (lf 6375923735)) (node (lf 2072701) (lf 6789122477532624715798) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1026933973798649934) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 9298185929530488422446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678058756990325784612) (lf 1556579) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522847) (lf 103364831199264) (lf 3522847) (lf 3522847)))) (node (node (node (lf 335889) (lf 3375461) (lf 13154877508) (lf 335889)) (node (lf 3288670247) (lf 927836086473162780) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 9371981933915436531796) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 103363489021964) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574514024582) (lf 116553869918213) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 7600833264370896437278) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1022424877485293588) (lf 16174948553) (lf 16174948553)) (node (lf 2056419) (lf 8117261028144852451348) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 95666572050478) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741415444) (lf 9297996777246626889772) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825608357357961242) (lf 16845668388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1720444884832075870) (lf 104463671738390) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 105014166282395) (lf 1035944469373550597) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015844126878) (lf 9371873829932193398836) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 16846028880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 855775199671664676) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646737) (lf 3375473) (lf 14765506652) (lf 1646737)) (node (lf 12416589993) (lf 1135002771930857500) (lf 12416589993) (lf 12416589993)) (node (lf 15906414733) (lf 9372026978707803340900) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 6124994650483552600078) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 138546786828293) (lf 10805715085) (lf 10805715085)) (node (lf 131403519221903) (lf 8412526032412612132894) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995625029) (lf 138001461198870) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 91269397528596) (lf 2007253) (lf 2007253))) (node (node (lf 7969822190145161576596) (lf 954862085975212084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825623079) (lf 9298185928430976794668) (lf 3825623079) (lf 3825623079)) (node (lf 6376087583) (lf 124807321878576) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 855780696558796826) (lf 3293449) (lf 3293449))) (node (node (lf 2214846489) (lf 138547391594586) (lf 2214846489) (lf 2214846489)) (node (lf 13624729795) (lf 927843783860142138) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 5534662810227242549260) (lf 16175145191) (lf 16175145191)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 12617908272) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 1144040757645852677) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 927851487757353094) (lf 9298194943326812946490) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 614443) (lf 7305604284502109274124) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3473789) (lf 120960775323736) (lf 1155085)) (node (lf 12550758563) (lf 113255738097692) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 1022438071088152588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 855780695753490446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 1035914784640122910) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 9298113863140357341214) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206549) (lf 124804905287706) (lf 134705007206549) (lf 134705007206549)) (node (lf 135256306548920) (lf 114359142055956) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 51129505521691) (lf 1135009369000722437) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414197357163397146) (lf 8486430111093989425198) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 843875) (lf 124807858847814) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 90170691190816) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3391835) (lf 104465953439800) (lf 1220741)) (node (lf 6912598055) (lf 810734797835190300) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8855473096552094679118) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 91268860657676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723245044590043142) (lf 94566925828124) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 139646433181724) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540187664) (lf 1022435872199081998) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 120955809267726) (lf 811059) (lf 811059))) (node (node (lf 204823) (lf 1026915281966759980) (lf 204823) (lf 204823)) (node (lf 12148170915) (lf 9372080983420424912926) (lf 12148170915) (lf 12148170915)) (node (lf 1540282755110715414) (lf 15235022880) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 1711436586065690716) (lf 720658410059857942) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18144022421519) (lf 1135020364117164037) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 9371981913024715604014) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 16845930564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 104464342827040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 13960183888) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1035922479140667420) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1035953265466703962) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 8117450174931155845132) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 8926216220) (lf 3288473615) (lf 3288473615)) (node (lf 11142049619144025096206) (lf 8486276979910565527582) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16174948553) (lf 1022438071625023508) (lf 16174948553) (lf 16174948553)) (node (lf 1859763) (lf 6125039689778361270292) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 8855364991469339918380) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810525) (lf 124807321796646) (lf 1810525) (lf 1810525)) (node (lf 140204511707326) (lf 120956346138646) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 87421577519247) (lf 1135023662652096517) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1035926877187555380) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870067985174806694) (lf 15235481688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 7231952429390097743908) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 891820484667686980) (lf 7379454317793767374980)) (node (lf 1400875) (lf 954862082686615580) (lf 1400875) (lf 1400875)) (node (lf 1062963874826322060) (lf 9372081023002843512934) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194287) (lf 7305586271203111387150) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 139646432673797) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 7822257243650597011486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076821) (lf 124804636852246) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549813) (lf 7305703368091958116372) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437539397651) (lf 1035926877187244037) (lf 32437539397651) (lf 32437539397651)) (node (lf 170428060811302) (lf 9371981911925203976236) (lf 170428060811302) (lf 170428060811302)) (node (lf 8523604047) (lf 1022438073504071728) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 104466222366746) (lf 3244301) (lf 3244301))) (node (node (lf 10625473221738958618640) (lf 139646433181703) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 9371873833230728282170) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 639588119208902668) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 12617826342) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 108862791794726) (lf 90119)) (node (lf 11208532131) (lf 1080989262411497477) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 9298113878533520130106) (lf 15369543875) (lf 15369543875)) (node (lf 8855486620552901755048) (lf 8117234002149041668108) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033287691) (lf 3473779) (lf 8560226107782356140102) (lf 5033287691)) (node (lf 3959808043) (lf 1135006070465789980) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 1022401787203895308) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 855768601125404686) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 774706006386376734) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 9297996769550045495326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 1022407285701640218) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023655) (lf 990895282047385620) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 1144013270325116980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466997) (lf 9297969756748374245422) (lf 466997) (lf 466997)) (node (lf 14832836817) (lf 16845766704) (lf 14832836817) (lf 14832836817)) (node (lf 3244303) (lf 104463940173850) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3424597) (lf 107763951239216) (lf 1597579)) (node (lf 125905692598437) (lf 1135039056553410672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 954876376740692046) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 6125039685380314759180) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1144027563506122780) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656582) (lf 1022399588314824718) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132506789224625) (lf 103363623239694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 1134993975837704199) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 1134993975838195742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002017000365523092) (lf 1022413883174158368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 127553281785876) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521685) (lf 1144016568389681159) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648923) (lf 9298113871936450363438) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 127558584074344) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 7674638256163890004000) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3178845) (lf 12348801080) (lf 319495)) (node (lf 783718705347707014) (lf 1035914782559158300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7231952416195958210572) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911371) (lf 98964972404764) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 1080990361923141660) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 16845488142) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 6789077440436839301140) (lf 2007267) (lf 2007267))) (node (node (lf 86871620378758) (lf 1135001673023848492) (lf 86871620378758) (lf 86871620378758)) (node (lf 1482805) (lf 8412526040109193527340) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 138001327095844) (lf 14564368537) (lf 14564368537)) (node (lf 1139548161054572732) (lf 96767089967126) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 52228882915343) (lf 1144027563506122759) (lf 52228882915343) (lf 52228882915343)) (node (lf 138551150198956) (lf 8855274923874838855732) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 1044959921408114758) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 114359947362336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3539303) (lf 1540190) (lf 1646727)) (node (lf 11342766245) (lf 837765192095219740) (lf 11342766245) (lf 11342766245)) (node (lf 14832722061) (lf 1135033558256894042) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 126450682527749) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510375) (lf 783713202621235230) (lf 97318524510375) (lf 97318524510375)) (node (lf 745555) (lf 1022401787874983958) (lf 745555) (lf 745555)) (node (lf 8389566549) (lf 87970862596116) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 1144009971319816197) (lf 14563877015) (lf 14563877015)) (node (lf 103915996881045) (lf 1026915279752085548) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567303803656110108) (lf 1044959919260631078) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))) (node (node (lf 720663361889681550) (lf 126450683035653) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 21475229728) (lf 8855473082258443518004) (lf 21475229728) (lf 21475229728)) (node (lf 62129454243881) (lf 16846127196) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522869) (lf 120957285662756) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 11140841510) (lf 548875)) (node (lf 8338730055520019054755) (lf 1144039658134208517) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1080966172667232314) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893003) (lf 7305586270103599759372) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3449251) (lf 120959567364166) (lf 13624254603)) (node (lf 11745468587) (lf 102260621656092) (lf 11745468587) (lf 11745468587)) (node (lf 52232104534087) (lf 1022413881831981068) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129722695761) (lf 846764700405596174) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 810734803405406238) (lf 10403094675) (lf 10403094675)) (node (lf 7583703087) (lf 8486430102297896402974) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 124807187480602) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577667257) (lf 12751896596) (lf 16577667257) (lf 16577667257))) (node (node (lf 86871821664394) (lf 954865384644313146) (lf 86871821664394) (lf 86871821664394)) (node (lf 12416622761) (lf 837765194242801710) (lf 12416622761) (lf 12416622761)) (node (lf 14765719760) (lf 1022431476971077688) (lf 14765719760) (lf 14765719760)) (node (lf 3424531) (lf 972862188216320026) (lf 3424531) (lf 3424531)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 114361021104176) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1144046255808168048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 1026933971449757774) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 720652912501719052) (lf 1958091) (lf 1958091))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786292748) (lf 1080980466318344220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071971074416623758) (lf 1022413881966198798) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919390896) (lf 7305793436785970806798) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136283283) (lf 783720902088310828) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961228892078224) (lf 9298185920734395400222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973270551) (lf 138001461280800) (lf 5973270551) (lf 5973270551)) (node (lf 2072827) (lf 855768601662275606) (lf 2072827) (lf 2072827))) (node (node (lf 10478164982626875818004) (lf 113255738097669) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9224227824150620029098) (lf 1080959575597465646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 2056380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440927) (lf 101165807632416) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1556668) (lf 1368199)) (node (lf 1035923583015338118) (lf 783720896249823260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1135023662652145748) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 104466222252044) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600770206283894702214) (lf 113258623778844) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 1144046255204073500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448465) (lf 1022418280415428628) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 6493947549655459119124) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 927837189676056622) (lf 2214797335) (lf 2214797335)) (node (lf 11363716797751741530132) (lf 7822257251347178405932) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52233044189211) (lf 1130512369127571492) (lf 52233044189211) (lf 52233044189211)) (node (lf 1720444884832075870) (lf 972880883672088598) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10551960965571011592206) (lf 1026937269984591877) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866543) (lf 927840485325258804) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208364209366475784230) (lf 124808529166416) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3391789) (lf 10738188320) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646725) (lf 3391851) (lf 114361960742992) (lf 1646725)) (node (lf 11879653541) (lf 1026916379263352860) (lf 11879653541) (lf 11879653541)) (node (lf 14832771213) (lf 1144052852273938522) (lf 14832771213) (lf 14832771213)) (node (lf 7449927727) (lf 666610816484802574) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 131948911755269) (lf 10805715087) (lf 10805715087)) (node (lf 97318524477583) (lf 7600869293167915466782) (lf 97318524477583) (lf 97318524477583)) (node (lf 116562394103954) (lf 1022418280549646358) (lf 116562394103954) (lf 116562394103954)) (node (lf 7852433461) (lf 7674584206371291693076) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 837768495663366196) (lf 12416458905) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 1144008871808548908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353237) (lf 103365904982064) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 720660609083113498) (lf 3211529) (lf 3211529))) (node (node (lf 855771350710796430) (lf 131950321729626) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4765294659) (lf 9372026952319524274228) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960214593576) (lf 15570108515) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522871) (lf 8560081975002093977638) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 104466222546992) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1135033558256893957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912860231) (lf 9298185936127558189114) (lf 6912860231) (lf 6912860231)) (node (lf 909355) (lf 6493947545257412608012) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3391869) (lf 120960238452816) (lf 11476885643)) (node (lf 11745452195) (lf 1135009369000722460) (lf 11745452195) (lf 11745452195)) (node (lf 100949364581849158054887438) (lf 1022425976460066828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111225344864161882050265136) (lf 87970459942926) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 86870479028254) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 954849988461625374) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1022431474957811738) (lf 119311307415701) (lf 119311307415701)) (node (lf 15638143161) (lf 891794096388620308) (lf 15638143161) (lf 15638143161))) (node (node (lf 837756402512576650) (lf 1035930177802911802) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 9371783754641110941742) (lf 32439015923739) (lf 32439015923739)) (node (lf 14497218720) (lf 15235219512) (lf 14497218720) (lf 14497218720)) (node (lf 3277077) (lf 10335535130) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3227993) (lf 127555160834096) (lf 303109)) (node (lf 1368103) (lf 1144052852877934716) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1144027563506221134) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 86870344319004) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 126450683035676) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434513) (lf 138001461133326) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 108861181181966) (lf 958547) (lf 958547))) (node (node (lf 954862087049461892) (lf 954857684640038917) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 483379) (lf 9371981904228622581790) (lf 483379) (lf 483379)) (node (lf 1540282755513466950) (lf 1022438072430329888) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 14020088513050675347548) (lf 846764700942467094) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022454295) (lf 1035941170838618117) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227823600260169882) (lf 9371972905825460846638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 1859774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 12617777184) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3424613) (lf 972886383780364358) (lf 598033)) (node (lf 3825541159) (lf 954857684640038940) (lf 3825541159) (lf 3825541159)) (node (lf 1695947) (lf 9298239993616737894484) (lf 1695947) (lf 1695947)) (node (lf 1941733) (lf 12617613324) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 116557158711324) (lf 1187857) (lf 1187857)) (node (lf 26941189349415) (lf 7822194193255813709854) (lf 26941189349415) (lf 26941189349415)) (node (lf 1974481) (lf 1022425976996937748) (lf 1974481) (lf 1974481)) (node (lf 2056403) (lf 693635712783958036) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 1026916381478387758) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447603) (lf 9371783753541599313964) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 1022413883576811558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204511772910) (lf 12751912982) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 88521357582479) (lf 1035944471454072916) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044462) (lf 954862083089530932) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 1022438076188426328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 91270471270436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384601) (lf 3408241) (lf 1556574) (lf 1384601)) (node (lf 15637815465) (lf 1144009971319816220) (lf 15637815465) (lf 15637815465)) (node (lf 15906611341) (lf 9372081021903331885156) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 6493929531958414721038) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 138547391594524) (lf 11879456909) (lf 11879456909)) (node (lf 105015105904783) (lf 9297969747952281223198) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132995624981) (lf 1022425977131155478) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007221) (lf 846773496901402644) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 98962086723589) (lf 1269787) (lf 1269787)) (node (lf 3825623063) (lf 9371972904725949218860) (lf 3825623063) (lf 3825623063)) (node (lf 69825364451407) (lf 104465416806448) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8117360110635189665818) (lf 3326217) (lf 3326217))) (node (node (lf 2214846481) (lf 138547525812314) (lf 2214846481) (lf 2214846481)) (node (lf 14161600707) (lf 8486430117691059191866) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 5682236762817187397644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 101166210285606) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 936853187909517360) (lf 1204359)) (node (lf 99517413499043) (lf 1144040758115811430) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 9371981919621785370682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 8117261023746805940236) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 24740957888523) (lf 3506557) (lf 14496284760) (lf 24740957888523)) (node (lf 12550758539) (lf 1026933971449659420) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 124803965763596) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074417) (lf 7305703364793423233038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 1035914784774340638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 9371900839435329765406) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002018649834406084) (lf 1044959918455324698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019664322756792) (lf 972858889681436692) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 15944730714125) (lf 1135009369605242938) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 8855364992568851546158) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811075) (lf 124808529936464) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 6494001599448057430048) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3440987) (lf 12752191544) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 927828389891653660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9298194954321929224270) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 846773496364531724) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 94567060045852) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 1035953265466703900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884099088) (lf 1022438071222370318) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 679987) (lf 9530228750) (lf 679987) (lf 679987))) (node (node (lf 2080563219) (lf 1035922479140667397) (lf 2080563219) (lf 2080563219)) (node (lf 12148170899) (lf 783720899202629676) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 16845635616) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 87970996813846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52229017165847) (lf 1135020364721520718) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100905971885) (lf 9298239972726016966702) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 1022431477910601798) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326241) (lf 12751994912) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1106053) (lf 3408231) (lf 118759873036376) (lf 1106053)) (node (lf 7046766629) (lf 1080958476085461020) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1080989262411497562) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 936825694615896076) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 9060433948) (lf 5435957263) (lf 5435957263)) (node (lf 11142328842871013457958) (lf 8855211861385427648542) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16174948497) (lf 124804502634516) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1135002771930857477) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 9298086849239174463532) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605909) (lf 138001461329958) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443678910) (lf 10067099670) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031895) (lf 1135023663256404052) (lf 105014032031895) (lf 105014032031895)) (node (lf 3825606689) (lf 1080962874132348980) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 16846094424) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 101166076067876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3539313) (lf 8560181070686570725444) (lf 1138699)) (node (lf 3154485291) (lf 98962086723612) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298791052) (lf 9372081028500401651824) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17114718439) (lf 675618015739559950) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 139646903238684) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 837756398149779486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1044959918186889238) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 96766955749396) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437539397643) (lf 1035926879268028468) (lf 32437539397643) (lf 32437539397643)) (node (lf 170428060811286) (lf 9298239971626505338924) (lf 170428060811286) (lf 170428060811286)) (node (lf 6375989279) (lf 1044959919931719728) (lf 6375989279) (lf 6375989279)) (node (lf 3260685) (lf 990895282450038810) (lf 3260685) (lf 3260685))) (node (node (lf 10805829785) (lf 139647037456474) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 954865381624414266) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 6051198665889813790732) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 882809991709884454) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 114360350015526) (lf 548871)) (node (lf 12013838499) (lf 1080989263820882020) (lf 12013838499) (lf 12013838499)) (node (lf 14295834821) (lf 9371900854828492554298) (lf 14295834821) (lf 14295834821)) (node (lf 909421) (lf 666609716973174796) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3506547) (lf 114362497499206) (lf 9597722763)) (node (lf 3154468875) (lf 1144013269854748700) (lf 3154468875) (lf 3154468875)) (node (lf 52232238784583) (lf 1022405085738827788) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 693632414249074702) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127763) (lf 783713205506916382) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 9371783745845017919518) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1022408385213284378) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 103364025892884) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776339) (lf 927843786880041018) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 9371756733043346669614) (lf 3825639465) (lf 3825639465)) (node (lf 14832836769) (lf 124807187726392) (lf 14832836769) (lf 14832836769)) (node (lf 3260687) (lf 12751945754) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7674737344151785357360) (lf 1335443)) (node (lf 125906229469349) (lf 1144046255204073477) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 8486457150283939741774) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675))) (node (node (lf 9887652997286160605188) (lf 3441023) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068262641749675245580) (lf 116554273030172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936862535504150670) (lf 1022405085873045518) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085498367919587536) (lf 12617629710) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83417800140907063963435012) (lf 1134993976576671774) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 1144001175227154462) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9003002018649834291348) (lf 1022418281220735008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 5903651740395191353366) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521677) (lf 954876376337989637) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 9371900848231422787630) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1540195) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8117360113933724549152) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3244381) (lf 127555697705016) (lf 581639)) (node (lf 8486285992611741450374) (lf 1080950779503951900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1026937269984641108) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7674674273965792755724) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124955787) (lf 98965106622492) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 1135033558256893980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 1022401787740766228) (lf 14027448465) (lf 14027448465)) (node (lf 2007251) (lf 846759203250028564) (lf 2007251) (lf 2007251))) (node (node (lf 86871553228934) (lf 1144008872278605868) (lf 86871553228934) (lf 86871553228934)) (node (lf 29140480991253) (lf 8855247897879028072492) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 124807321780260) (lf 14564368585) (lf 14564368585)) (node (lf 1139548160517701820) (lf 101165136543766) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52228882882575) (lf 1144027564110495822) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135011022429913260) (lf 9297996781644673400884) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 15235334214) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 118757993938976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3211625) (lf 15570796648) (lf 1187973)) (node (lf 11879653543) (lf 927837185984806940) (lf 11879653543) (lf 11879653543)) (node (lf 14832771269) (lf 1144040757645852762) (lf 14832771269) (lf 14832771269)) (node (lf 7584210991) (lf 9396011020) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 126452763508764) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155307) (lf 8855220868584682405918) (lf 105015240155307) (lf 105015240155307)) (node (lf 680003) (lf 1022405086409916438) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 6789140490831622602772) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 1144009971790233646) (lf 10805780629) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 1035922479141044268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810645) (lf 15235072038) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 846764701210902554) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187414) (lf 126452763508826) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175925618933792) (lf 9298194940028278063156) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227529) (lf 127558583386206) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408183) (lf 11006623780) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 855785096081768496) (lf 548899)) (node (lf 1351717) (lf 1144039658604183652) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1135009369000984634) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 675616916227932172) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3187075) (lf 13288325190) (lf 10403045515)) (node (lf 11611234467) (lf 1026922976333217820) (lf 11611234467) (lf 11611234467)) (node (lf 43435743043599) (lf 1022418279878557708) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129454063665) (lf 855771899660337166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 837756401169678366) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 8855364983772758523934) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237829) (lf 124807321698330) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443580633) (lf 7305793440084505690132) (lf 16443580633) (lf 16443580633))) (node (node (lf 102265185853586) (lf 102263507599418) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622745) (lf 8486340039101441851438) (lf 12416622745) (lf 12416622745)) (node (lf 120960776274080) (lf 1022438074040942648) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178773) (lf 118757591285786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3473751) (lf 118759067680816) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1144052852273938437) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1035941170838716494) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 87970325725196) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 9059926021) (lf 1171471) (lf 1171471)) (node (lf 11068532857727317475340) (lf 1135023662652096540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071970524325265550) (lf 1022418280012775438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367650955440) (lf 7674728318260832927758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117110136316053) (lf 810742499852582956) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 9371972897029367824414) (lf 1466419) (lf 1466419)) (node (lf 6376022039) (lf 1022425977802244128) (lf 6376022039) (lf 6376022039)) (node (lf 2089211) (lf 8117261029244364079126) (lf 2089211) (lf 2089211))) (node (node (lf 10478164982626875817996) (lf 113258758094926) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224227824150620029082) (lf 1135002771931217966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 16845881438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473695) (lf 972880884343177248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1630343) (lf 3318163) (lf 891820490975920196) (lf 1630343)) (node (lf 1384489) (lf 810742494416699420) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1144030862041104468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974509) (lf 972880883000999948) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 113254932381703) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 124807187431444) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023635) (lf 6789095454835348815892) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 954858787440328750) (lf 3825410071) (lf 3825410071)) (node (lf 93091568007182266614972436) (lf 8412553061706957799468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232909840411) (lf 124805576376356) (lf 52232909840411) (lf 52232909840411)) (node (lf 210015244730478) (lf 103364160110614) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 88521357615255) (lf 1026937272199315540) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551866527) (lf 8855364995867386429492) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288167) (lf 1044959922079203408) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440941) (lf 127554087092256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3457387) (lf 13960200272) (lf 1253521)) (node (lf 12416524453) (lf 1035923578652311580) (lf 12416524453) (lf 12416524453)) (node (lf 15906513037) (lf 9371981942711529554020) (lf 15906513037) (lf 15906513037)) (node (lf 8523735119) (lf 81373390077966) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 131950321729564) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 7822230222052832739358) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 124807187447830) (lf 1744981) (lf 1744981)) (node (lf 2072821) (lf 90169885884436) (lf 2072821) (lf 2072821))) (node (node (lf 14563942553) (lf 927840488210939956) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 8486529189186280128556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087631) (lf 124807187660848) (lf 6376087631) (lf 6376087631)) (node (lf 3227913) (lf 87971265249306) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 131950455947354) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9372080995515052818484) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 15571116136) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 96768163708966) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 891816092124102704) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1135033558861054054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 9371972912422530613306) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 6789095450437302304780) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3416479) (lf 13959413840) (lf 13624369291)) (node (lf 12550791339) (lf 1144016568389681180) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 1022431474018287628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 7305658328797149446158) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 1026907585385365534) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 8412670147600688250910) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771093) (lf 1022435873004388378) (lf 134704738771093) (lf 134704738771093)) (node (lf 135256306680024) (lf 108861583835156) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 18143888236565) (lf 1035930177937129530) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414197357163462698) (lf 7822347324439237607470) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 120960776274080) (lf 16845832248) (lf 120960776274080) (lf 120960776274080)) (node (lf 3293461) (lf 127553684439066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3277145) (lf 104466222612536) (lf 565253)) (node (lf 56628003282983) (lf 774706000279355420) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 9298185947122674466894) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 6494001588452941152268) (lf 2056363) (lf 2056363))) (node (node (lf 81605370651179753903570950) (lf 86870478536732) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390292621) (lf 131948912263196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513271052884099144) (lf 1022425976594284558) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 958515) (lf 114358739402766) (lf 958515) (lf 958515))) (node (node (lf 954862087250813060) (lf 954857687928700972) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 417811) (lf 9298239963929923944478) (lf 417811) (lf 417811)) (node (lf 1540282755513466902) (lf 124805307940896) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 1711436586065756268) (lf 855771900197208086) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18144022454287) (lf 1035941170838618119) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 8855473078959908634670) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705812644005) (lf 2056382) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 891817190561988640) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3457381) (lf 108864268386374) (lf 598041)) (node (lf 7046766631) (lf 94564040146972) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 9372026969911710318676) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 104463000649740) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 116557292929052) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 774706003366477854) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 1022431474555158548) (lf 1712273) (lf 1712273)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 1035923578652311557) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 927836087278747692) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 1022418281623388198) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443678910) (lf 114359276273686) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282391) (lf 1080980466318344197) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796044446) (lf 9371900851529957670964) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394278) (lf 124809066037336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 846773497975144484) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646745) (lf 3441009) (lf 15570813032) (lf 1646745)) (node (lf 15637881001) (lf 837768490630152220) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472298791108) (lf 9298240003512342544486) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 17114734831) (lf 846759202847375374) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940557) (lf 138546786828295) (lf 14026940557) (lf 14026940557)) (node (lf 105015105872015) (lf 9371756724247253647390) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 1022435872735952918) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 855780696156143636) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 98964972716084) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825524759) (lf 8855473077860397006892) (lf 3825524759) (lf 3825524759)) (node (lf 52232909873183) (lf 1022425978875985968) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178765) (lf 96767358402586) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 139646433181701) (lf 2214830105) (lf 2214830105)) (node (lf 14161633475) (lf 8855364999165921312826) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 5903597691702104670220) (lf 15638257865) (lf 15638257865)) (node (lf 3506491) (lf 104466222465062) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 972881984928546864) (lf 1597575)) (node (lf 125905692565667) (lf 1144040758250029158) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 9298239979323086733370) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 693631314737446924) (lf 1958125) (lf 1958125))) (node (node (lf 24740957921293) (lf 3539325) (lf 14764720220) (lf 24740957921293)) (node (lf 1417261) (lf 1035941170838618140) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1044959917515800588) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 7674638246268285353998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1080950781048127518) (lf 1220629) (lf 1220629)) (node (lf 132503030849681) (lf 1026907583170691102) (lf 132503030849681) (lf 132503030849681)) (node (lf 8117540287063797563540) (lf 15234973722) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135255501242552) (lf 990873288190951444) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 51129237069845) (lf 1135009369739460666) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104749883086422042) (lf 9298086850338686091310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 124809335242844) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 91270202834976) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1613957) (lf 3473755) (lf 107764488110136) (lf 1613957)) (node (lf 127004935774371) (lf 954849988058529820) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 9371981930616901648462) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 855780695619272716) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 95666437472284) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577765) (lf 1080989262411497500) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540187664) (lf 124804099981326) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13651140117477859147826) (lf 127552879132686) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 253975) (lf 1035922481221517356) (lf 253975) (lf 253975)) (node (lf 12550824099) (lf 8412499018511429255212) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205720621080) (lf 1022413883442593828) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 139104127525053) (lf 7305658333195195957270) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165839) (lf 1135020364855738446) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916332548268) (lf 9372026949020989390894) (lf 103916332548268) (lf 103916332548268)) (node (lf 8707908163813707907236) (lf 1022435875957178438) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 7674737335355692335136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3424615) (lf 14497054808) (lf 1187975)) (node (lf 3825606697) (lf 1135001672419213340) (lf 3825606697) (lf 3825606697)) (node (lf 14027415693) (lf 1135032458745249882) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 125351036682245) (lf 2214731789) (lf 2214731789)) (node (lf 11142328842871013457934) (lf 9297933719155262193694) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728595) (lf 1044959918052671508) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6789122476433113088020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 1135002772535476270) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447589) (lf 9371873825534146887724) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398294557) (lf 1022425978204897318) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031887) (lf 1144030862041055237) (lf 105014032031887) (lf 105014032031887)) (node (lf 175925618933792) (lf 1135006070466101300) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243941) (lf 124809334472796) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 104466222448676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 936856480941473860) (lf 1006739467)) (node (lf 3020251171) (lf 1026919677798285340) (lf 3020251171) (lf 3020251171)) (node (lf 1062970471896088716) (lf 1022395190134030348) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 82472901722126) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 139646432673799) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 8412553054010376405022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 15234940950) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 7674674278363839266836) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738724379) (lf 1080962875541815348) (lf 50031738724379) (lf 50031738724379)) (node (lf 170428060712982) (lf 9372026947921477763116) (lf 170428060712982) (lf 170428060712982)) (node (lf 8523603999) (lf 11811971120) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 103364428546074) (lf 3293453) (lf 3293453))) (node (node (lf 10805829777) (lf 1035953265466703877) (lf 10805829777) (lf 10805829777)) (node (lf 11953868501719538221060) (lf 8412670162993851039802) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241449) (lf 6493920523659648335884) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 104464745480230) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 118758396592166) (lf 155659)) (node (lf 11476983971) (lf 1135032458745249797) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1026922976333479994) (lf 15369576645) (lf 15369576645)) (node (lf 893027) (lf 81373255860236) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3539315) (lf 972886377472131142) (lf 10403029131)) (node (lf 3959775267) (lf 927843783054671900) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 783713205641134110) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 7822347315643144585246) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 1022413882771505178) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577798361) (lf 12617678868) (lf 16577798361) (lf 16577798361))) (node (node (lf 102815008776331) (lf 954865381221548037) (lf 102815008776331) (lf 102815008776331)) (node (lf 466985) (lf 7600896323561772761134) (lf 466985) (lf 466985)) (node (lf 14832771233) (lf 124807321944120) (lf 14832771233) (lf 14832771233)) (node (lf 3293455) (lf 936833391197290522) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3359063) (lf 891809489551409200) (lf 1597587)) (node (lf 125906229502117) (lf 1144046255673950320) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 9298113889528636407886) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 846764700271378444) (lf 1958115) (lf 1958115))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 11068532859376786292772) (lf 1026937269984591900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781587041621250719886) (lf 1022407284896333838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587504) (lf 104463134867470) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83418980732527781374738436) (lf 1144001175697211422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 8486529181489698734110) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376071239) (lf 124807187529760) (lf 6376071239) (lf 6376071239)) (node (lf 1007707) (lf 6493947550754970746902) (lf 1007707) (lf 1007707))) (node (node (lf 51129237020685) (lf 954876379626373198) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911276699) (lf 1026916379263713326) (lf 105015911276699) (lf 105015911276699)) (node (lf 64328477483045) (lf 1859772) (lf 64328477483045) (lf 64328477483045)) (node (lf 3359007) (lf 96767761055776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3342685) (lf 120959031279708) (lf 1171591)) (node (lf 1035920284480454790) (lf 1134993975837704220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 1035944469373599828) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 828739303558807564) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198828687) (lf 102263641554972) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486564) (lf 1144040757645852700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 1022405086275698708) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007219) (lf 82473304375316) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 810743599364210734) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777865) (lf 138001461313572) (lf 1777865) (lf 1777865)) (node (lf 9335178535360133824700) (lf 104466222333974) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960966121102983190) (lf 116554273030149) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 138551150149804) (lf 9371783757939645825076) (lf 138551150149804) (lf 138551150149804)) (node (lf 13208364209916567371846) (lf 16845946950) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3309863) (lf 990879885260718112) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3309929) (lf 13154893892) (lf 1253509)) (node (lf 12416524455) (lf 954858784151683100) (lf 12416524455) (lf 12416524455)) (node (lf 15906513093) (lf 1135039055815114842) (lf 15906513093) (lf 15906513093)) (node (lf 8523735143) (lf 127552744914956) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 126450682527751) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510351) (lf 9297942726354516951070) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916739) (lf 1022408384944848918) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 7231862348601457147924) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 1144009971319816199) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 1080958476085837868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353237) (lf 16845684774) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 855771900465643546) (lf 3383707) (lf 3383707))) (node (node (lf 855771900802187406) (lf 126452897726554) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175925618933792) (lf 9371981916323250487348) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227497) (lf 1859678) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 6789194543922755797030) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1144039658738401380) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912811079) (lf 1144016568389943354) (lf 6912811079) (lf 6912811079)) (node (lf 909411) (lf 82472767504396) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3219847) (lf 127556637229126) (lf 11476787339)) (node (lf 12550774955) (lf 1035930175722176540) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 124807187365900) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992464) (lf 7674566188674247294990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 927828393717252126) (lf 14161191059) (lf 14161191059)) (node (lf 7583703081) (lf 9298086841542593069086) (lf 7583703081) (lf 7583703081)) (node (lf 121510599237781) (lf 138001461231642) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443580601) (lf 8117450179329202356244) (lf 16443580601) (lf 16443580601))) (node (node (lf 102265185853578) (lf 102263641817146) (lf 102265185853578) (lf 102265185853578)) (node (lf 101716906541208) (lf 8855274920576303972398) (lf 101716906541208) (lf 101716906541208)) (node (lf 14765719712) (lf 124806918553656) (lf 14765719712) (lf 14765719712)) (node (lf 3195157) (lf 990876586725834778) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3490135) (lf 120958090969136) (lf 106501)) (node (lf 8412526040113556504708) (lf 1144052852743716988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 1080977167783510094) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 846766899294666764) (lf 1859787) (lf 1859787))) (node (node (lf 43433863553039) (lf 116557292929029) (lf 43433863553039) (lf 43433863553039)) (node (lf 11068532859376786243596) (lf 1144030862041055260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 124807187382286) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 882783598598979598) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 434227) (lf 8855473070163815612446) (lf 434227) (lf 434227)) (node (lf 5570617367) (lf 1022431475360464928) (lf 5570617367) (lf 5570617367)) (node (lf 2056379) (lf 84672461881366) (lf 2056379) (lf 2056379))) (node (node (lf 10478164980977407000588) (lf 1026933973664432206) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150619963546) (lf 1144009971320176686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 127558584090728) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490079) (lf 990895282852692000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204817) (lf 3514795) (lf 990899682778251332) (lf 204817)) (node (lf 2751782949) (lf 837764092583575580) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9298194957620464107604) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 990895281510514700) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842271574581174406) (lf 113258757996572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488437388) (lf 6420241643651337650206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 124807321649172) (lf 1712329) (lf 1712329)) (node (lf 2023603) (lf 846761402273316884) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 95666437832750) (lf 5972893719) (lf 5972893719)) (node (lf 11363716796102272647188) (lf 8855274919476792344620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961290) (lf 15235055652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 210015244730462) (lf 12617695254) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 88521357615247) (lf 1026937272333533268) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551768223) (lf 9298086853637220974644) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 15235416144) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 6789149506826970382372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3285391) (lf 14497071192) (lf 1384593)) (node (lf 15637749925) (lf 1080959575597105180) (lf 15637749925) (lf 15637749925)) (node (lf 14832672909) (lf 9298240002412830916708) (lf 14832672909) (lf 14832672909)) (node (lf 8523735087) (lf 5903633721598635327502) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 131950455947292) (lf 14026940559) (lf 14026940559)) (node (lf 131404458762415) (lf 810734800385507358) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972369477) (lf 124807321665558) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 6494001592850987663380) (lf 2007269) (lf 2007269))) (node (node (lf 14564139161) (lf 954862082686615557) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 8855464070661142249516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604059) (lf 104465416609840) (lf 8523604059) (lf 8523604059)) (node (lf 3260681) (lf 91269800181786) (lf 3260681) (lf 3260681))) (node (node (lf 2214846493) (lf 138546787336197) (lf 2214846493) (lf 2214846493)) (node (lf 14161584323) (lf 7822347331036307374138) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 16846225512) (lf 15638257893) (lf 15638257893)) (node (lf 3391803) (lf 7231952430489609371686) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 103365904941104) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1135033558995271782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 8855473085556978401338) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 846761401736445964) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 127557308317776) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 954876376337989660) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 1022435872064864268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488242360368) (lf 846773496498749454) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 1035914782559158277) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526737) (lf 8855392005370522796062) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330671253) (lf 1022438072027676698) (lf 121510330671253) (lf 121510330671253)) (node (lf 135256306679992) (lf 936830092662407188) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 18143888236557) (lf 1080966174076698682) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414197357163462682) (lf 927837186790375470) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 827491) (lf 15235268796) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 7674584212968361459744) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3359067) (lf 12617973816) (lf 1155205)) (node (lf 6912548903) (lf 783713199668314140) (lf 6912548903) (lf 6912548903)) (node (lf 7047159881) (lf 9371972923417646891086) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 747674510265991180) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 94560953008133) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460059277) (lf 138546787336220) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513254010252492816) (lf 1022431474152505358) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811091) (lf 972855591146553358) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 94566926204972) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 9372026940224896368670) (lf 12550840499) (lf 12550840499)) (node (lf 1540279456575832086) (lf 1044959918857977888) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 1711436586065756252) (lf 8117288050842128351254) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 52229017165851) (lf 1080977169192976462) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 9298194936729743179822) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 15235317828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 972881983854805024) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3506533) (lf 13289095238) (lf 598057)) (node (lf 3288670245) (lf 1026915279751708700) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 9372081013107238862932) (lf 1663115) (lf 1663115)) (node (lf 2072813) (lf 12751831052) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 6040027141) (lf 2214731791) (lf 2214731791)) (node (lf 61026184060967) (lf 8412490003615593103390) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948497) (lf 1022435872601735188) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 6051252713483388846100) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1035923580733145134) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 8412643133699505373228) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825607806998102042) (lf 124807187578918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204511772862) (lf 990874387702579222) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 105014166282383) (lf 1080980467727859796) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 1026919677798596660) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 96768029491236) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646761) (lf 3457393) (lf 7674737355146901635140) (lf 1646761)) (node (lf 8560118009301034123428) (lf 927840484519739420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280788394124) (lf 9372026979807314968678) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175194319) (lf 855766402102116366) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 138547525812252) (lf 11879587985) (lf 11879587985)) (node (lf 131404458745999) (lf 7600896314765679738910) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672078421) (lf 1022438071759241238) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980549845) (lf 7231916391796985692180) (lf 16980549845) (lf 16980549845))) (node (node (lf 50029859676187) (lf 1026919680013271092) (lf 50029859676187) (lf 50029859676187)) (node (lf 3422871575) (lf 9298194935630231552044) (lf 3422871575) (lf 3422871575)) (node (lf 69825364451359) (lf 1022431476434206768) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195149) (lf 101165404979226) (lf 3195149) (lf 3195149))) (node (node (lf 2214830097) (lf 139646903238746) (lf 2214830097) (lf 2214830097)) (node (lf 8338874188302428700867) (lf 9298086856935755857978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 7674485122781442850828) (lf 15638257833) (lf 15638257833)) (node (lf 3522875) (lf 103365233852454) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 104465416568880) (lf 1204363)) (node (lf 125906229436579) (lf 1135039055815114757) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177416278150) (lf 9372026955618059157562) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941731) (lf 84671790792716) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 127558113624156) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1080977167783411740) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 15234859020) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856689) (lf 96766553096206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29139004497941) (lf 1134993975837704197) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 1035914782559649822) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 1022407286104293408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134155989614776) (lf 120956211920916) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 51129237069837) (lf 1144016568389681157) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559987) (lf 9371873826633658515502) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892579) (lf 12617277534) (lf 1892579) (lf 1892579)) (node (lf 3375389) (lf 846773497706709024) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3490139) (lf 114361557975096) (lf 122887)) (node (lf 127005338443943) (lf 86867458637852) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 9298239990318203011150) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 8117360102938608271372) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 95666571690012) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511117) (lf 1135032458745249820) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271052884049936) (lf 1044959917650018318) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023669) (lf 5682272796012252938260) (lf 2023669) (lf 2023669))) (node (node (lf 711652314142883974) (lf 1080958477495304236) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 9297942734051098345516) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 1022418281489170468) (lf 14564368585) (lf 14564368585)) (node (lf 1139548161054703836) (lf 846773497035620374) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 17044242358287) (lf 1144027563506122757) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135011022429913260) (lf 9372080992216517935150) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 1022438074980466758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 108862389141536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3457383) (lf 120958896291932) (lf 1253511)) (node (lf 7046832169) (lf 1144008871808172060) (lf 7046832169) (lf 7046832169)) (node (lf 14832722117) (lf 1144039658134208602) (lf 14832722117) (lf 14832722117)) (node (lf 7584211047) (lf 118756651761676) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 125353251864604) (lf 3288473613) (lf 3288473613)) (node (lf 11142328842871013425166) (lf 9371720695450234617886) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 696403) (lf 15234924564) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 846764700808249364) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1135002771930857479) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 954857685043019820) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 1022431475763118118) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 6051252716781923729434) (lf 3293443) (lf 3293443))) (node (node (lf 105014031999119) (lf 1144030862511161428) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475295280) (lf 1144013269855060020) (lf 21475295280) (lf 21475295280)) (node (lf 57731273498665) (lf 1044959922884509788) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 12617809956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 8560226106682844512324) (lf 1812045835)) (node (lf 3959791659) (lf 1035926877187244060) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472298741900) (lf 1022398488668962828) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040911023) (lf 5903651735997144842254) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 139647037456412) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 8486340030305348829214) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 16845553686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 101165002326036) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738740763) (lf 1135006070465789957) (lf 50031738740763) (lf 50031738740763)) (node (lf 170427658059798) (lf 9372080991117006307372) (lf 170427658059798) (lf 170427658059798)) (node (lf 69825364353055) (lf 15235153968) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 12617728026) (lf 3162383) (lf 3162383))) (node (node (lf 88521290481808) (lf 1035953267547095140) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 8486457139288823463994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175145161) (lf 6789068428839538032652) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 12752044070) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p33213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ec07b816b00f215944e752318866056429e84bf106648be44488188edf01643b7886f106a14f2916c63308f148ae3199229807a00dc23c47bf8d9218a436086870d4e1a9438a827101f6111c0b78def24520a7415f82b919423544017825b245617ac432888f0f7e08641a1838ea45710ac2188dc71b72013401e8078a4531cbc1e152278c6a18a48908079244b011c18152238f061f0644487c0a44328345078078a42f1b44314872f0d8217e490b86a70b760ae41df521fa1520f7a90ec8a7240247ba90dc16f00f120fe90d855918ba1cbc6098abf02fa1cb46398721031f15bc2718551107e213c3fa88a90732184c3a8418d831e007c0c6521b8c6618a439784d30d5611ec90cc2bf0785485e36886c90de617e438b835d0b75485618c867905fd484e0a6815b0a6943be85886e321dd482e1cc920b0aad149612b82128a3b14743628524a4230fcc1f6851aa41f191c39c520d867e0cf48cb51a38e5a1a0c8d1520b8fee2014420514d8e564532904c88b1055204e4278812a40f05bc13880fb00f1481640287f6a4071fa4900c87910bd455e30d91570fe547fe18382dca3fb227c8bb51fba1be22428a9c72922a547e62098dc4a3ef19048ba51618b3245828fac66721d947ce07680caa3e304f41bf51ef8826171a8e0d0f1238147b62ee8690a3d722843fd51e98986129a8f3c30707c547962298474a3c7111403c51e18f661e664468798a283450402c51df89c614d28eec64d0d49476e3b390eca3b319e435551d790da186a8eac6750ea5474e0f7813d016207228aac7230e9d1d863b088928ecf157c393889f11461d9c3b08891107245543058738a3a31b848e7c76711221cd28e6c2950c71472e06384a8a393102423a51ada35a20aa8e3c6c70db6147a8e2c72f052a0f2c34183ab0d9e1d6a8e1c8a1106d47063938553237f184487651bd8cea1d628ddc7230c8e0c1c39c83e32373224c44a87fca1e31c8c44f88a30ece1d84448883921e146de0888144a36b139c274802aa3671cbc1e6875aa363451c3e9432784e60c8a192c32700de0c928d7c66f22ed46b644588a488b7116c22c802aa35745ac8d4c7250cce1d328d3c5990b954696229917aa3470f2c3aa51a184d2098c2dd519f8b3e168c12248698ece21a430d519d8c36224445088688ec71d8c41f47338ae61c948cd873311221d9c44f874aa33715cc228866d0e4a1acc87690dd0a9d466644a8838a32f115c22a802aa1bb437441c5195804e062a8c9c09507ea0464015519187721964163518f861a1a428c6c5dd0b91462e8b388a4a31316842d1802aa30f15e487647458ad2195c3a251858d22460e449889510e546061c4837d02960f928bfd0a710e145f63e988a110e145ee32d9126a2f319848bbc7250e9945d61868694a2e73c2c0d08e56a2e3031c14a83c905fd45be14a82fea2db167432a9126a2d7451c44f515b8e4a09ec8ad51698fae459e445885ca2cb0a0c16d516384f60c2416d486b90d6186a8b0c4130b95457e42f8879105945760798328a2b70c1c3a8914505b5456630d883d22af21e443650dba1b61d428aac7270abe153c3598736a2a70ccc1ca5151850642ca8a7c4df0a6545362b386f70e7d452e141830b05b5452641b9147914222423ecc8790fb145163ec8879114d450e121867f048d4506437876ea27f0fb420d436f8076098c101822c86cb0d94363836ea27b012c13282e9048502ae01b82bf015544ee3c79139911e1ed289bc10f021a1b7289ac33707550a5e33c80ab0c9a022c14b8638a26700e437886f3026944c601c816700f144662e7843f223117462cf85d10c7144be101822aa25b01341f88453083144ae1328263058d44a621c843b08e9449e397828f0c71449633e912388a618e288ac28b22290006005800109fa0ff288cc04b22314486025826700f1447e085812ea23b0f4434183d4a237042c0b3812ea233091c014841ca22f05ac0ff51158cfe0bf2889c04d087e01e27e6cfcd0d1a3f0a888c2bf0655443e39783d4a21b167c39687050db9442e1619100a2130e3c379836ca20f4404882c65b058d440e07881fea20300dc05550ff911e1efa87cc04b21f143f6131804b0406091a87dc2e921ed43e6123801500f143de0258265049143d62678078a1e71c8c3f687f50ece1d8c448883f21e315442a986b321df182c39d50ed8e4a1d42875c44900f143a6872873b21cf22443b387ed10fa0e5430b86bca1cb181c30686bd072a438e440888b0fe143862a0858e895b1a1425650df91421fb21cec72506660e74861874ca1bb1d8445150dba1860e6285dc5970dd2191485d50d987060f8286bc33706d943562ce85b88e971c94336874aa1a709fc1cc480391560f8c3b2c765100543462218714a19f05fc1ce41c7827a071a866c7390c1a0e52865c4030055432611390c78b3a10242e050c58dca191c39a50bf8e4a42fc3b3889121721fbc3b088a30e9d42e61cb86b52171430e45190c1912a1fba85fc725113e1d3a85ec331072942ee10885b2a1730e643068734a16f1c9441b88390ece1d8444888a30e6618143a550b58efe223440a486b912a21aa859c333073542c639384e10ab6153a857c3ed08721bbc378840aa15b1c9c0bf8398a1570c1c33783df0e9a42a63fd90a79142227a852c6f70e8d428e03680730655) (ReplayFast.packedGroup 6 0x165c1c087130e12400417d8755052a28bc4cd87250cce0ccc90e87f30fe21fdc43c888b100a217c3f388ab0e420dec2988750a003250c10889810c8a00e430d899b0e520ccc90e87ed0fe222844458851110226ec43689da9377165c37385ab0d7a137427a84ef0dba0d4c780486d807200ec01e85210db60f0c1b6461b80ca004402d829507920bf431c849d0195122e2e585f1142a00f44198a090fde376c4a1821113021bcc32286790bb6165c01c803b04621a8c800836b0d9e0cdc4cd872904fe48743f987f710f2201442f886d115640f43aa8a2f0cce1d44390861b081a113c24584a3137540f66ed89430cf23fbc8ea83d4a0031c4c2c94fef85ca0f241e78639133628bc227872904fe487433391569bb700dc01d831905160b2242ec6e90b2e1914183827b0b5a0a9c429888b0f991fbe2e585f1142a257433585db007a20cc50485970472172442d885d10be225444588790fde1f5c3f48fdb13023fbc6ed894310570c1c4154fef92ba019401b803b00d20c1419182db04f20a0c16683b513353f6e197838306f13f4e31686aa9f9f1f643f94de9a1c61af26edc03700760b2413c828f22a6266a6e8c059249602926cac6750ea9172e2e5803d106636545044dc7807600f47e78ff10b523fba6dcc6730ba93656379898100ce00ec01e806907060e3c8228fdb0b5240f22e5c2310b9628bc6b3c70123a9356e86f87fa8b97172c4dd8cff8cee13243524cc38b2e00ec01e8fd30b9216a4800482b84f60b6a2e5c5790cda1c9401e88331412165c6a186730cf228544ae8751114e229443c888b10be20ac2e58715082633fa2e5ccc30472172a6a1c4d30d4933fe29d8541229e276a661c70308262852419c59d106526c642e888b101d20ce37785f90b7108c611884d324551efe43c88548f771504290476d8e5a1cbc17683d68e43199c2e346c191121db402c44bd903e07e43fc87ba8463330c360922f136218043148d950d561efc1188d670be2176c39086d50d0e12f4389883300f205a467f86290d56490c18c8d429a7701646ad821299ff1b84321859706d608342d6873519c3214c445889690670c8439783c31b5512f66e886c10d92495469d80e50e32376c2198159097a206444488330a7a13b467f841d004e0fb46dc84fb19c2059c0984cff9b8e149c6f44cc38d821b2491789b10c0218a46ca86ab1ace17c424092570e32376c20f8cc31b8e03b403c81610a5633fa92dc819097d49660b08078a4af120420f8cc301da494a122c2e9048949569198def0e31494e2a48078a4a3480441e4def82d637ba6b3cd670e26494243fc89510fe1af2661cdd11b8e121c6614d95936248bc26d86c90d82365438c86011bb6494403c816119fe14a46f452519bb601240268cff0a56371a418d251024e20c43c7c88f0f1d4946217853ca49b016404f924ba46e1daa6cac6a30e26493407c8d952496360a927c7db109a1e1a926c7130d4618046ca8d831ace01e40b6924b87b634ea6b3c04b0092365467f83751acd08c63148231139d443e396910ea273058c09f4777a2721dda924c54909b601e2923c37b114a491644587e6a4871cbc1df8daaa4831ba491fc88b11021af291dc889106548d63d9877f911a1dfa913c56f0af230c2118c9b10f7e48bc36486c10d4648ec38c823102d6164a90ec27f22a508c630085f10d921b0438c82310d46176c2cb87210c6618a46a1831d244e01e488982ed142e129c33392352439350e396872f07a636d241fd2010fe508c6118872d177e31e4519883e84631cb4519872f0b4a0c7418c807916fe0e341df823117da08446a1523d8a66457c2e3523ba45e26c4300872d247628cc63586a30c6618a42a4807901da12a46f4856d188548ee4d886a30c0248bc31986290a9248d46f4521d8ea248744de5239902e48de4478776a46b15bc4f980790af203b42548c30a46705b46f7c0f700f126c63df922f0da21b2431486c10d4e1a9438b89b104e203ec91a8def00f2448402685d52466285a6f7c03b007a37bc6a885a91b7148d618286c90dc2190c360871707021c841ef91b90e6948ce6f78d670b8a371a917c6c90c521b042ff86a5245b111c38a521781f201e23dfc7bf1b5526c636486c10e2a05bc38b47bf8d921b043df8719245a26c40b68d3a936348b436086c90f7e1c5c2ff86010e32485c69d85890c6618a43558dd1245603dc03c9113008e371c2538cc3090e26c2916c6c10d921efc38b85f10bfe180490b8629245a48bc26986ab245618cc314923300f2444c0238a011b8e129c20989b0a4673744319862901da330c6f484a9091215bc61552318c6611ea917c6c10d921efc2a48718a45b1b2436087bf0e32152436086c90f7e1c5c90b872d0e5e36542ff860124420f6c6c18db5063a0f4a41fc2390e5a1cbc1e9883ea433016410a8d5ba1fe1daa650d2010fc120fe1248d5a8f7f1efc2f885ff242e1cbc41f8ca11b061a8c9159219077e0c6415c8d51049e43dc6b35219871a0d746a8824f1ace448418e90f69943094412b8d671aa20d741b7483f8c5220fc4e7c4d30d5520fe3979219242e1efc351922b0e26376c6e88433060a17fc13a8381107e1c843198687194200bc070922d08f615644e784ed0dc6102c39b83ed1126371c44a80450ffa0f9c0ac8059097e48bc3b649cfa462)) (q (ReplayFast.packedGroup 6 0x43e450d86a50a42113c18184af13be02b424e856113821cec3348413113220442494837852a0cdc1d980130022062c14a8337076605cc47d86e10c8600ec379872300ce0194034806b13ee157c39d8899112221e4450885f106e42f42cf90f90606031c4e08d4f0b3e286c334803d1b6e165c2d491eea17b18e436e844f09ba15527fdcfd111f60f2443683a1207a249a7f9c70123451f3e43c87ce9b2b016c033834300d20e3c6ed83c71b2936ce33c85f10baa0ba476b4d95807200ec661cfdf1e0e0d1c81b48638a8214723f5c037007a1faa41fc5f112791fae269847e80b708c441f805b1b661b2c8ea83d28fa71144858405b907e1b2c2cf848b007a20cc01c803704621fac66187d31b2a0f34431805b128e24147e883a1117a07bc71accc7190a371e0cd8d0080b7167c66187d3079a016a431c06700ca07fa02dc05b00d2467c2cf806510c6359411c897b12320ed4191893d11ca0c1c0f78d2290c7167c6ab8fd1047225ea3e9ce3503da1f4a3f5c83f0b3e122c01e88330462371c365859f007a20cc8ea87ea907f122c01e88330462218c41f8ffb0e92016c00a806904860f4c8008fff1fe619bc39182390e9a27fc44f864323a13fee41f803d1066016c00a806904864004661c05b00d200541218cc31fe7254c4ab8eef8c861b842e54cc38e4600e401d8cc312f61bcc19b8fd106d60ed41c090ab1279330e3378039007646a444f88a7114221e43fd885f19861bcc19b836b07023bbc0f683e0998725dc11c8cc29fa300e401d8f9b8de6435a777d1a9114e21e442f866f007200dc11c8ef11c72330c7ce81a111bd20fe777805b00d200541219001007a20cc6b3805b00d20054121803b007a25945068a1b07a626842cb866b04723fec7e882830b52454c41f85c89ddf016c03480150486400477781ed1ace1f4e01c803b12ca260c50d86f3066e19ac11c836d06d60ed41c0894504f60c1c16d83dd23d61f4a777c05b00d2005412190011c6a1c046ca803900760f347778947120a1bcc19b836d074240f445e4eef80b60f3433a8069002a090c800803d1066019401c803b1dde1bcc19b836d076a0c8c35385db1fe608e47cd88df122a07bc7ce4ff3923224f4472830703de3e9a7cdc6e10c86165c391866b047217248e788589ddf25ec11c8f9d079a24240f788c29db73d8c76d819b1c4938d602d8069002a090c0328039006e00ec4b2898314361bcc19b823906da0ed4191894511f60c1c71a8eef03423e6a431c48b007a20cc02d801500d2090c80088631b8f371c0f686e51fe61c8c33783830e9a42a685483e09b8f019c1a18069071e016c034801504861b946e38ff392a6255c32185ca9b8f00e401b83831f563bfc7248ff3034242f2431c05b00d200541219001007a20cc1188d670fd7019c1a18069071e016c00a824312ca283450d832f0706165c33582391b8e0de42ed87eb0b92201443150bd84722392833c28322a51cde3918736a08b0a0c85e503d83de00e401b8fdca00317c43818db89fdf3b5c119830505b53f767718e2d03363db27afc67709921aaa76bc5f10ce61a9a710c4e30ade154270bc7351377451c8fe4921a0ea16a4833481190f22042440c56f21d920c64188e2703363d92418c1950342385a3f7d1cf0fd91d5644e876507bd172e39191ab0e6913be27d88308917122c31386d70db21b0c2e585f10bb600f44198a0900ce019401c803b00d201ac11887ef1bb6250c87c89bb13020dac389852113b613bc4cd892111e638843aa44ef8dce19142cb8729243a0ccc3f687f11142222c42888810b561af427a84ef19ad2486033801300b621b41e488f3124204fc0f7813d19c926ee108900090bb084442e4755807200dc6678c91034234a2245c03d106628243f78ddb0cf2122c2e585f100ce019401d806900d608c43aa8ed713021bcc4dd90f91c420f0c7ee4ed79286176c80047558fde376c4a186790916172c2f88a15007a20cc504806700ca00e401d806900d608c410889810de643e44dd8e21133648743fb880511563b5c1b586cf0ea93b5e4a1899b243a1fb445087fb03da00dc1c083dd05420f0c7254e2180ca00e401d8295066e0c0c1b583b3039e445a4ddc7ef1bb6122c01c803b10da3b5c3f78ddb12861bcc245886d133648743f8888b11021fb4450885106661ca42e585f1142a00f44198a090c8a19e42ed8597007208c43898709137640f44ed86ab0b0e1472436c06700ca0f240ff47e786821b7230dd2031fb5122e01d848b1fc200f44198a090b96176c3f78ddb1286122c80089810fce019403480670be201ac87c86450cf2165c01c803b04623884355861b133648743f688a110a216b437389db10da3b5e1e1836490db1c4c4364e21807a20cc50485cb0bb61fbc6ed8943091640044c087e70c8a19e42f88a150b2e08c47f789211c4240f438083d49c4300e401b803b066e0db41d088f303de388476b819b1ebd400632285970dd20cbc1c185ad0692215642a88790fc11f9e32285970dbe1bcc2d6898110aa0cbc1c188790fc20d223a8c3c70755122e3f78ddb128619e42e585f1142a00f44198a0900ce019401c803b00d201ac118821113021bcc87c848b0d561d441b586cf066e266c90e87f7100a22ac80047558eaa1f9a800d1d50fcf46a45174751928608444c086f30bb6) (ReplayFast.packedGroup 6 0x1c862cc8720848b012c122488384e237ba43ec7251c4121e639490d28a4b00cc29248778e46483a437c66522c504d601b813490b303cc88845ab8b2e16aa092c0310249171e2cc85c6842b00cc10a42178066085a109c03304250ffe01a83fe87fb00d41fe40a3805e028a04fc02f013d028601780a0814b00bc05240b3807e02ca05bc03f016d02d601f80b4817700fc05d40b9807e02e211dc043047504a60188128843300cc10c41278062049a427c72921651d3e392874e8f9722543e547a1912a1e823b8c8a10ee1209e45088589037228441347a791421e9a3bdc86f0ef51e164378784901321bc40d4805911220223c8c8890f211f8e40287e28fa320143e847b1900a1ec23d2c8050f4920be427882e904b213c41247af909e1eba3d1c84f0f45219e43c91d690a721e443b41079116041a3efc88b0fbd208e4458822908f222c42947f98ff2211a406c7f91019207e3fc881e909b213443347db909a1f6a3e3c84d0f8d1f0e42687c2900f223c403479b911e1e6a3aec88d0eb9212644688488f8b22343e246bd910e1af23c5c8850d791dce44186bc8ee321f435e41078f16041a02cc77300b11dae3b880588ed31dac02c475f8ed20162007c75f001d436e337872502fa0a0c86d518d8cbe16648c643998aee05fc1cb86bb0e4a0e6430c861323e743b441cc8a3112a20e42ab43958e520e521cbc729072d0e6e394839a8e771c8c39d47398e461ce22a9c7270aa5155e39385568a9f1c9c2a745518e4e15422aac7270aa916b62cb85ac8b63165c2d845af8b2e16ba2d9c5970b6540f6026903c9ff7011c7fd4d958c9e365289cc049227147ae02391f29b73167c6dc486d898621b28eac64d1ebd1fae32687ea84631cac11851d1851648528dec72d2379473e39691d4a287012c8a140ab81e602aa852c72b214946862ce91a0a27f013489f5191851e46428b8c68522e146de02491b68e8b1cac3a251878cda461a89ac72f226944be131912ea23700e488d511984d2446288fc039223d090e0258242848f012c123424b8096092a20ec04d0839108602684208837013420d4419809a106220fc04d083d1d5e39687568eb31cb43ac47538e5a1d4a3adc72d0eb509260258248845700ec11543b38e5e0eca3a1c72b0e85082e2d1820a87ef16841fb4133807204ca098c039026104be01c812e819b011c06640d1808e03422ecc59f0bb105060248140828b01240a241438092050a067c047019d032602380c88197011c065413f809204fa8d5c039026916ee2ce85ba8b7f16742df45d78b3e175a2eac59f0ba9174e2cf85d2845300ec114422d807608b2117c03b045d102e01e840a87571cbc1d543ad8e5e0eb21d7c72f075d0ec639783b0a18b1c8c86245bd8b3a16f22e0c59d0b811d1e39587468e831cac3a0473f8e561cfa85ec047217937e63918df8906719244194ddb8c9e376a8cfc04b233d42be01e90ae8ebb1d7400751698e5a1c043a940918192023c0488638a2af0164092878f0ed5451e8a3830b061a2cfa8a3cbbb060e2dea87cc41d0b420fcc36e50e38c62438a277c155006a13ba871c62f012e4622868cfb3206e0f6c80c45c98cce172285ec0ef093a3fea834c28b01de03d417e90fd059140f61f8841aa0031b0c36587149ff702440654f13808e012c17e4e858dde16742dd871704da227a735c5790afa2c3a70dc6ef0bf21c5270bc64504220a9a6fcc7270e4a31aa6d9c5a30c6208b41644d95864213326b3d04307b63f2a3ddcea905aa3ffa2dcc6ef21a216e238fc6f10f751c7638e86bf0e3d24862a39252923306540d08e1a91cb1b3c363889f8e2a1c5c0b7838e912715242c9486d8cee114c254485f9e2e39ac2438f12907f3a9c835848720d120de7428e6b033637e23fbc0190036062a2a2c6f10a8a1c52266c677099a1aaa263c6770bfe131c35247efa14e21423f6c5990cd608e42e447518cde1d363918e168e6b00e401e88628ba345a416d449b8dc2190c249c7230e69122e2cf900080b7016c6ed867909161c8c01e88330462124c3a887ed132224e413f91530fee201445591a90e9a27fc336859f0be21c0c2ea8ed7135e1a942e982e3093617423f6c48b0ea2016c6ed84930c861b8441b87230c861b8439a889111421fb401d803d0b963f843f785f1124120de6ed87230e6a224445087ed0b961fbc2cf87031b651fbe49e921d13251d46245805b1bb6124c1188d670e4600f441989a1141a251432186e10fde4872249cd9500b6376c245803d106600e401d82311fe6124c3a886f3066e0dac1c08837107e1c8c01c8037007624e446f8fe11e16395c15081a707be46e4907483f9bb61c8c37086430e6a224c44a87fd006e00ec01e8fe11cae172c1ef8921054220fa41bc03b066e1bcc01c836b07023f4401e8833079221b41d08837122a40f446f48378e46190c37087350b96224c44a87fd07c20f7c1828ed7123207bc47247518462122c02d8d951fe6124c01e883312ee190c37087510e06172c4bd4751891608c402d8d951fe6124c14a8723007a20cc4bb86e10c861cd444888a1113e376c41b875100ce01a4363838f0e2e46a42f8897a906f46a44bd859f1b65124e14a86790e4600f4419806700ca00e401d806900d6260c50686f3066e0dac32186e111f63fec41b86cd0d961c0c384870b0c72))) (q (q (ReplayFast.packedGroup 6 0x1ef602180330402486411d87c50f7a1d7c2f28214a7cf1124223807700ea0e3c3798714a6b701cc9ad53e5865209c4139871ca7c710fc20f53e18d7e1b3428f53df8d060f3c3ac53dd8c3a18ac23d53398cb64ce29edc68d2141486601985e10bba48629ecc11122714f5e9c081310de644da9d5c63f27554f5603b8328a7a743648dc93d18c7e4f3e37284928e8f196437c8746a79b117423686388a23141c28886dca797127c0664773a4021dca9e4c4c108311e562db840a822f045c36e477d8202049a131c2630485015e289813080ab0154029805704261f0c3ca877d000f0494003809ea78f1bbc2dd53c58e0e1b729e1c10b02614d7e9af812690971e1442553c18f861e529dfc07d016a028491b8780a77b143c09853bb83064ee63cc8774a76f021407480caa76b429c8bb53b38d724ec68bb93afa1860e529d6c26b04594eae8c2873aa7530cbc1c18348a3c700f48f153a787a6031c1ea53a589d61b729d1c4e309be312a9d0c6ff236a14829cfc60522ed4e7667085aa9f47036406b8fa2a737020405a4ee781ca036c74444bb806200d40198ee6896b12d402984ba903b213440e539989f2049a9cbc76b109a17aa9cac4e309be31329c9c6470dc6124a958c6e525614e468d4918b0e414e3e08d802aa71b0a0c16e50e5887243929c5c20104254e2615d822aa70f0bb40768322a70b0cdc967c3b1259e0eb29c1c6310db94dfe147937f26a54e060b491aaa537165c94d537f8d8e0ec29bed16b0e71072609e81c9090e14e29bdc33f07614de68b58736a6ef057c0a1537581d6033a9b9c67d0c714dc6043818aa6df02340c54e8d837e3a329b6c7df06954dae3ef93698dd60e0c197936782460d2a9b2c32f26054d8e1d9833f02894d863719276a6bf1dec3c9535d86620e5a9adc06d06514d668e1879ea6af0464275802303154d5609e934ca6a719641dc8740a6a31bb43a0534f81c212fc91c80a2a69b0e0c197837aa69709ec97d534991521d3a9a3c17f11294d1631683b2a1570a0c855534382462b2a9a0c61907354cfe33790eca67b1b8c39b533b8df21d0299cc28b0c714cde1088348a66b190c3238b6ea66713842a853318e024cbe2a08714a65b089c1b6532b88a219c424c532987461b72993cfbb07423db293dc6fd24f54c9639d9323a2d61d3a990c17d25d94c7e3ed881ca3431bbc8d0531d8c2a153a98dc6e524ed4c663808756a62f02140154bb58cde2ed298ac17d031d4c4e372873aa6230cbc3729302a61f191c153530d827a104c29c50b78dca42dc8e0530b82ba04fa984c2270b754c1e11c82daa60b08e43f69203a4060de2981c599247d4c060bb90f1a1e21d3a874c67121d14bfe2ed85d4a1931bec86452fd8dca1cda97dc0b10ce20b7297cc77111214bde3608782a5eb08e47ff52f38c6e0b2a978c13d23bd4bbe1998396a5db43cc1cb52eb82c6050a974c7b110814b9e3f186bca5cb099c12452e38c32155a970c30707bd4b7e200851aa5bb0cdc1b452db874206323a5c57f0e954b660af813ea5af089c96ac6550b814b4e3428638a5a30cdc36e52cf852a0f62934d26911454b3632186e10e754b2e04780d0a5930a3c89a429b85320a6c8da52c781124402962c21b058d4b0e27088a0a3431c0c8d052c18bde495a95fc7050cf61d4a95ec64709254aee85b854f0c16184439d92b9a2d643b28dfc6eb247d2286371855b114242dc2a788a3237d46b68d68534a56f429c8df854ea55f1c542e9853b081a14ca1a0c021068146862f785d30bae187433f91a1255e090a95ad16b09254ace33f85d2a563048c282873b104b209444d52af840616ea956c3ed08314aae24992a9a3f60e5a953c5470bea1c52952c1b31ea54a8e0b3838ea54313ec790529fa332153a406c3fd101a016294ec43d087e1c527dfcfc51f7e14ac79d45b98bf616e2203c653080e435294dc87f11454a6614a8302a52f023406452958aca162a949c1112523058409f44cb8996164a947c2750c054a36138838ea5171144271885b10c24664409882f0aae12640df8538a513466485852878a664a16904883aa507059c0975281852a0eaa93fc08d01a1495e3299256a4fb44dc0974d679ace40c293dc22706cd49e62b28594a4ef191c39d48a1a3321d8445051c98982114c3298565239149d632991c8a4e7195c39f5271811a032a937c5850e3949b62608453094549ae3419168a4d31d8439d52678a821c72932c60b0e75498e29d871ca4c3226c39d525f8d061d6242bc82510ad497632986fb24af102486a5253a2921cea925c0ef019d48be228922f21614926408883ca487195c3a0523d8cae15ac39f522f907a204424a522b8ad6102a90ac6ed0e2d483e1398602a41713848fec4510a9d475e27f88231075458e088813ea1671bb4859515b8d021d4a888c68122d1203e40792090a6543be07680cea1d309ec43344a58c561292872c3ed0839434e435885aa19f1bb4866c657216542e63ae875ea16715a439f4dd1805e3742855c729241541a639190e8a08b1c8c8664091808e0242710c31720d136ce2ce8db29bdf166491e491989b249220c7c729031d228639190ee852f00dc14b46098c12439244ac7232171223e39290aa8b7316742dc488d8cde456a445c5730e95222639490ce8b9316642e4488783462462442c7292089) (ReplayFast.packedGroup 6 0x3462a55c5870e7d51be032946ea9531b0c3658718a94f33e42938cf2a94b05948d554a3821604caa50c6cb0d861c5aa34c15d28d11dde3bb81f8a93f1b0c86654798b3a168ca3c549da1be1f72a4dcd091a060d1c6625499893e106aa4bc045008233caa4ac0bf0951524e30c8554a92316742d1826f0459523e6db84fb1bb1523619086aa8a1b16742d0850d0815522e2ce859f251e483c6c9476b909a1daa30dc7ed0472186a461c8c3118a01e2a44c8bd117e01e2a3ac03928e9521e0b391aaa90b16742cf8aab155217745535483914643041cb54818b3a167c03180610c0551fea39871aa8fb36441ed8d7a9af334cc6c683db1af133766ef819919b951ee2ff86a4a45b1b2c361844924594a7636586c3253951e6136822c9b2734e46c983db1afd51de6e08dd50a5633e268dc3190d4d337668d8ddf0346069466e8c9d28eb042c0439188a8e716742cf947180ea01cc301546f80de03dc0788db29ab748746ad83e2a6131bf4984546d8c3a189417f546b82c60502a34c109025d519e1f6840aa8bb1ed43c78124a89f099c123544b821205740a0523d8dee48f2a23c0f322014d4e19e8299075542962e0826f21a9367e32d82cc94cf03cc07d84788d5f193426b80f108f51a8607592968d3b1a8434e863883934d4c53987252836433c53881c9289e1abc3a78a6711461d8453492bd09c6292c6cf849b10fe29ac19790c914c107269a98a730392299c357d0cf14e2513c85241c9a6a629cc8678a71039229bca0d84d30aca29a42b7874f11461d8495e849314961814357543989c6155a9a9c1c914de4a8e38091ce914313842b988a0a3df122c76b879d04ca511a6a1c761093533f637693528f3b19cc2f886a48a431484237851e8f0b1e143ce46af839229bc32690ed11461d8424d8a6b0812431c161847e8d5b1abc30e86ac8f4f193467f437d8c9a350a14dc59923dd0726534829b0392517453986810ada299214dccfd0d9a51743a98a72839333f4366945d14e64a8ca1c88910f4e470c44b9209248a226442990cf14e218fc67e86cd0db61374a2e8a73117a22fc33184510aae42c40b98a6705360ecc1e68a37027a14e4206841314da19ec2e985d90bb608cc347869106fa0f6c0e45439a19e29c431f941b0925503e39d914923f9501e34091b2a7074af48c1918e99fb29a4a2e8a730e0233f422892a3a2b62992886c32f0ee133f6a2e8a730e024a8c8678a7114d2138ca1c940719fa4e0c5368763221a226c379940e99fb29a427190cf14e2517453987012546501c9c1883d0c7e1c9c2cc865f10ce09e41d883ab28960f348db8a37027a33f29c1c72f0aae42c40b98a6707621bc49c15407a19e29c431f8a6909c61c9ca2e8a7328361b1c19692bf14da16649818771107621442a790b10ab2299c2a094070a35512e380872728361cbc36e83b10de605cc530855726ca20ea951d0cf14e218fca0d849314d2138ca1c92a30de61bc45308a672896519a951ca692872433c538863f2836124ca2e8a730e02138c343872f25460cdc1da86dd14960c941868d7ea5471c0453094670ab2156c533854126621c6428f82752545519e44891c3112e1c9ca0d854f0c2a0cbc91f52618ec618fc93047bd84b61ef2a32c13d1e71518e0b08142a8c3209c448545f9132214c347545da19e29c431f941b28b2124aa2dc4090ca64792a2cc6611375501ea2c85dd280d51661fc941b0b56501aa2bc9bb0e754ad695a90eca8ab1d8424950a5a58629a22b5c56b214944962cf9124a5434204950909aa8a748144559176a18f1bec86354518bba197c8c7544f8ade29a2a26c26b0645512e2ad90cf14e15126192830d2031511e07d8322a88b45dc3098394a8871f7c9d45441861a0a9a8c7c641231d50fe2f686730d4950f643487c8899707f4265543ba7520cbc97354398ade15b4539911114c9506e36f941b14d61b848668a70a86f146c28e86cd06be1c62a0dc6df117a22fc329943714e21b8c3728a6714c215042b284090a36170428e84e9043e506aa1bc6df219950d62f7871aa867104c8c38579114e204424854318c9217e42dd83610e3950be35a86b30dbe4914904837b0a6a0e0429d8718a85b356c1ef542b861a0f7aa14c5db060a1a42a13c409106550962ed925ca3cb13048f250c98cb64322a0ec49b2839508e1378602a817176c8bb830d2816229aa10c3630a39507e0f7880322ed507631f94170ab215842af84930dbe1b945c08ba7283a2e82a0cc3372831507620486530b8200ec10f89510a82146c28e84e9283704b48cb9412a833435c1b381670261505e31f8738a82b089c32a82c68fdf1fbc2d5487b8fa221eaa09c65308ea11f486a80f5282317f42fd8078a81f4f44530540d8bba16aaa05c8530d2150268bf90eca80f102453553098caa4c22a02c60100b601e2a01c113022a4f1638693c4a803067c0df93be84270d1c1095373883a10648969372a7ff05049fec11502261b729fdc08501d244049db80c927f3114c3429338a7ef19fc17d53f581d6073c0ff53f38c3a18ac23c447f88fe188c23b53f188e6118c31c44bd81ca12f425b53ef867a0a641d853ed82ca04c29f5c5c50475000e00180a0a247102c3299122a7d300940108190a43305ac07591e28fb7160c35544ab8dfa1702252c4a509551f163b587db0625)) (q (ReplayFast.packedGroup 6 0x518c73e55c3836a3a92ae0c5711eb556fe85390df22ee184c8a955bd832e0f8aaacc6652ab143d626a90f4a38315dc2af81772381174611c85d12b4d56ee330830d29a5385e183827b1c2d56e6141849b23f6454aadbc4931122437c8a986130e993fbe7f7848aab6b15dc3a755b3887e10628f6c30b23d956c633585dd2ab14c8e9918492ab5f0084012818aab5b19bc185880321d950f6184827b287a0aaa3e8c27b0612431470b87d1113956ae38e85890d5956a69e791fb1109569e2ee87eca80b17fca0254138dde504aad2c63f28ad568e31f874ca99b0544a66513b82a244ea891c43922454f2621d93c8a86f1bcca1b528b8aea4a2a87cc04d21f1474e2bd91d2aaf310ccabc5577886e55daaaec63f2ab9556631f95589097020442554e181025382aa3c57d2a8d0b3e0a582cea8030354a0054318de650c2985c109261550ce3369432a767183c9d953218abe4c826d9c61f1b6555b60a9956ca42f012490b42af82a60abaa96c0db2a59538e06d94e2a9cb036ca7254eb887253aa9dfc0d5277d486613a9218a7d709549f5421384b2084a953c703254d563e079958ea74304ac9d0435584da0d5202bc16900ad173e13485cea717093c9c5546f8c3e51ba14dc669053550fe324943ea6ff0ee49bf55a18ac24d829c4c26b27113e8e06d8fa29dcf039c77352c18dde4b0299ac63f266909161328244a2a31ca48a8413582ca04d242cc27110b1298e0e48a62ab0f03a4ac354d7810a535aacfc1652785023e076808ea8cf10e4a3354b381d252ca286c4430a194b5e37e92d6a55b10e495642318c4208c289fc439227d44be01d912ea8a7514c8a9559d86161d549e855678676559aacdc30b29a556660f783e0ab2f0eec99d55958bf24c22ac9c6750bf21a92ac8c6050c1a4ec290dc2712435563e13582bb0655563643f87e506f1562ea9a840aab131bec2df5587810a4edc34280c8ab0b01040a786c0ab0701dc03883230cf20caaac0c677065155fe33b86a92afb188c254557b8d0a129a9ccc10302aa06749cc5579891212daabbc2612aeb056c3605573826246ac00f94f704424402002c035100a1b0400283fcaae303cc848556fa16a12daab6c3470251533627e94ccaad705a4098556981de0332875c27321d5559e19c802aaacb00a411542638406098aab1c67708a6193431c521782be485a968c72f25a11d6e34183cf0eb55586326845310da0b9caafc0ed0121557618692bd2ab7460c34a555986161a42aabd313065e4be2aaac6c50d9a1c62aa9c43b08355546aa88b110ada2c92aa8c57b0ae230caaa7c72d0d061d4c3658638a29b05940ff43018c96453217cc3010c5a0be2aa6c66505b9552e34086830cf62e623a1c6ed0e85552645190c125dd551e0e387b1115643b2a9ed53d08e91ebe2be87ae88ef11dc23d865328cd551644c87bf0b65550e2d0859d0815503631e940caa8303ac93847af8e9e071c3d788a8aa7f03c4848c08722010e76141839ca10f3adc8488487210d54f632d910108fd3f561088fd48efb05243be553b894a4394896867d0951448e95683ed22451dae3b585e882331064a74841c822f046408b5539834e54de03e9536a18f194c863553781aa0282a9ac6530b7500360068214aa6701cc03781feaa6300d421691408eef1ddc050552f887a01e2a96c08129c554ae21d849f0831174e38185d2aa5306c40ff5527a28254963dc81f8859f06540d981f8858b0b1431282cea743007c00d8013004a4e82a91c7090db954860b694d4aa3f073c9fd45cf8b9e091aa2ed45d03f154760cd9512aa3711142055519887e10721b7c6f306dd545e07891009097036c244854b016a212c2c0551581c20282a89c07f0141544613a8078aa1f099c1c7550d81aa12249df550b839a458aa84c07d01aa02d2a83c5f90c921a9aa82c43d0831540e0888140aa0307649ec511384de444a494c4b710322054402877f07fa002c05a49279252249c03c54ff8d021d62a7ec42d096d53ee0439106a9f3042c9de54f78026006c03c54f58022006403c54f3a26e04c2a78c427090a12daa77c12f226644daa76c70308390d561aa822ca9d70fb4872841929d319f42ea54e786be4a0a045c35f22350226044808b0c71539624481bd01691e562228794a9c7121c05a54e1837e0b5405954df837e4e6aa63c031298d537601881550866531aa6dc1d327f553660ee929680af042c02b548d8c9e523237bc5670dee1d0aa6bc0e92201535601b80f100f1127624e84a10c71534e1c1921f22ed1d1e1dd87468b6b192467f42e785ce0bc431c42af82060d1c09242a5854a1834157436f8b6a0dbaa68c07100de102c014822ca99f107c2108071004603329dec1692779085e1278201042d023e04782e7019953360d1913b83f244ec09350eb81f643aaa65c52b19f532de06b8cb6a993143ca5e40a581c20292a63d1410f26049aa62c0e92987021406454c1807600dc1664d6d9b0a0f6c6b653ad8b3a168c9d654bf81ce036465b54bd82ba04240984d3b840234ea666cccd032a342aa5dc0dd01ca3252003c6c10ed21de43c7800699a300c401a8cd0a97303b41768328a96f323c0d08ccca96b0d84a3c54b3810a03326b1d4b31af609446b154b384be09546a954b19a5e065468954af8d464a3a277c195020613baa56cddd0332) (q (ReplayFast.packedGroup 6 0x4c24a1494148dff1bfc28d851f080a5bb2b79d3410aad5bc6315847c8e531ca4337828310cd5bbe2218522a88b222c2b99444addb04b403c56eb87f2148aacbc6592b2d5b9634296e4ab6b0e6486195b4add3481445587f50ec6138c2b790ed0c22155ab73c63705f95b9606382fcadc7192c7af56e196ce05f452d54838cce520ab6fc66d17995b6e33796daadbb0cccb5e44f189e613c478842bd85160bf2158c2b1057a18e2b6dc66d17395b6626986acaac3134c2c8439d8cde0e72a2bc6cd0ea5183e270860e855309ec18482a8a73f19dcab0414582260512307c55b273e181c30794568baf176c2eb5333ab4205dc9998890adaf18fc39d541984e244c21b6c33706da042ca0c52f98b2e4be496641e18092011c0f0536da6da225ab43c27f28a51fc611c87f1248a0de298ec897112248fc8e1931cabab4ff40a2482dabaa20b2149c2932d0d5b562b095a4ac631584b4655a58cc25692942c13d0ae205dc8ef92850aa137a613482489113186430a8de911114e7e391887f247e228c44b939e85470ccc0bf9630853f0a7c1518866ada719bc43ec87d2da3437444056cf8cc22202436c4c310d95b3678394a31efd5276a4e834ea76319bc14193b0a90705d4a419176ad970c2434856c9815a0c0ab38c4512ce15b1e2b092fcad8b18b41654495895e1252b61c64921a9140644b88230a014e7e9cf873aad8352cc0f35265a4ca579a999d1c326654c1e31e886686b30d6436e4fa184f60c1c9834f419f423d040dc8e98a6970c1c9a556bf8ae6482a35ec7250d795af6ac895b6ad531ca486096a8ad7715bc961418f82fa15740c755a38cc2568ab5cc5610e6d511686e91fca7671fc4a2246bda7661af491f9205288b2294a2253b38c2e4eca04bc0c3012d5ade0f481e5011a03329bcc66f26f245dab5ac67923995ace323874cad6309941915561aac24752b57c72d0d064732b12c7652c494f5603893d4ad5b3f2478f81a11cc55aae8318ea5038a3d3ab4bd6970765573e26195cead535a3c43f46a98bda1aa2b53c4df0c115886b1092faad4b0fcc20c56a389865a862298478ad3f0f2c94056078616581ab4ec30b0cca1a52b4dc03d00761702a2ec19528b958f632392bd060e09ecb1e8898ad331664334845110cd1f8e3f1889ca1cf19e41ec46098e460ccc30490e709255a3619986e32d195a5e14783c6ad2b05f42aa569382ea4bbab48c6e30e46137c981568f8c2e1ae41ca568d89be41a2b45c17f02ea2ae2b44c56d0fa55a1e12095c6875f0ecc1d78337078d5a162d483fead07156c9995681886a549aaf3c55b2bcd59fe37790a4acfb07bc0e3567b8d0a12a2b06c4c12c1959e619b95d0acef010c01f82deaceb1b1c367871aace7156c2b08ab8a3f747ec95e56718ce2219ab2ad39b02ae5952b37c383069521e613f830d10f256f6ade95dcacdb012c02685d8acd70c2c3329151271a06d41f156698ab65992b33c8970e6d59962ba920aacc72d9c1838baaacc3156c2b08ab4acbf149c8d3486f847221ba91cd239096d59760f781770355596e1859624a8574af48dc942aacb301fc06e81970eed5176081815128b9595e01880350a0916f632985bcacab10d497b565382fa4bbab28c6630d21593e89b8132801f1f1c00747e7804e00a43f3564b8c8a1efc3e7964b05560fe404c847eac9b480414d564b8c8a16aa201c02908064292b24c619109d591e0438190ac8b102c23f5643803e04c2b20c1d103fd58fe08b8190ac7b1f3c155563ba3861552b1cc17d16494bfe33287d910a621bc97f918eac6f1f6442982db0d224bfe11992fea85b0a0c185942d07291f0e3e1800eac6b176c98456338cf61c142ea56318e5220ec420923f240a185c1cd528b88264a2c14d562f89c215742288554859b188c31b82ccac1f114cb07420b85260904105562d807600dc162562b82ea05fc55b562988861632996c4c108a611ea37ec6fd2659589e338920b09120b72b12c1ef07c5588e039806d0645393e7818e4f03423ebab10d1990fa9587e13883229d173a2c79981c51f6158760d38faeac372cd41858ae6ac33585c7a68e75837a39d2b0bc1bb03723a8ab0ac1672785584e1478337076a0ec2964c3b5259158462288556ac1f130425450cb8dfa432ab06c4532395582e30e862b08e95826221840aac0f199434856058bde580e38185d4a32b008c8ca5135879244d2b00c55d18d557fe02c881f096d54d637785ef2a6957ae038807503fd16ee2ed820d0b755786af595e116f91dae21a876aabfb03d484855fba25e0bec18195f984d6575aafbc5dd18f157d6257847eabe7209c43855f185f60be43429270abdf428caf6c0f703fd57ae18683071779025604a808708f557a608b818aabcf13842aa55e58092011c0f455e381f60caa1fac3f509d54d0e9a18beaabc30c2c5a055df988215b463455dd8c820aaaaedc02309d5576639384e110fd575e076832aa197194c86a93c7043e432a852c5c1214a08a2aead201234d574e2be915490db193433b845310da128ca6b946708f1472e34291caaba30a541e483b2ab9f114c326886d29ae11ea94fc88109c615bc94f88a290d3463c4348870ab9b193c35555cb86f20b6cae4c7d90fd14b1614692c4ab8f19fc17d94290ba957162ed8690a26b0a5489a45d18cd60c2c2e84ea19d42) (ReplayFast.packedGroup 6 0x11eabbec7190896483abbdcd871ae20f6c69444958cf212529a1d34318a95de65f68acd0246315a716d7791eda067c71657798332069470f5775aeea3b8c0d28e06aeeb068cbba577781ee587a399c63f0e655dd60d38e2caee702640d75697861640821d6d697075955f630e957c9f3300e401b803b1dda38cc0d08f98aee308440918eecaedf06841f3576d8caa17bc9e3576b860e0c344ac536da6da1cea4c5c5ff0c0201e24c2c98b008e0134bb48985131e15b4bb2498b808e0134bb48985131615b44c7498b8b06262c84e576989821292bb3ceb5091e4212bb2d095211a121c75d51e98cee0134023845323d11c1633d87052cd9262e4c785411316156c4ce92738dda49cabb1c451253d47462f885d2892b193c18c91d10d5602b424a51138076444aba2c43d28d6009c20c51ff84f647fab5cc647235e0c1c13d9745114e228c3e787610556069439c53678dca4d9c3f196b8aec3196c8f2575f8a4e14ac7ad552f809a54babaec23922c25c1442d55c9a3e2572417056c984665b22badd25122c10b7e2ae81232cb90b6616f861305b1563619786eb070656327e7c66b1f9d5d6633793aeade71bac9b3524988a25c449248498add315bc27196e92de60e6c45197578c2643b2b08c4e32c2159ee229967a8b9346a48c585c8aeab10ec20e57538afa43b2ba8c6b50925592626f86bca37f13848df53078ade138c0be85572dd259222a9c5750aa546762cb930690d3190443446b98b2e190c8ce849a8d6f1adc35886b920d15d3e37095b6a75f1d348bb86b5275d5d3631f8492ae9717642ea83f12b653f3e83382391f9e0b6aba4c26f04550a6619e829907655d1e04480aaae8b19bc8f39743a76a1feaba0c45518215cfe1508c84a2c319a48b052bb89c615bc95d537b8dd6048c1a741338266528c9bd56258616589444e527b83de4f4a37ec3b52c260cdc37e927b21925852b9ec08700555256379803b00720daa262c4c529292b3e1868aceae03114cb805105851e0ed4882424f8086093a8eec67523b95cee271817f0aad072e0e585569d4302c409e8ea0839721043d881caae7319ac2e3572f8b2e5cbab9bc6432c4146c63329165007e46c2b9ad0230b523f5ab58c0ed05d65ac2aa0c1cf2a815cce2be856f16255cc62ac9710a56f470c95b50dda1ba222ab97c64521d11d76336866f170d1046208875cae5b12bc2ca572b860a273ab8fc5752c415bee3b19348acd30a0cb38564d81ca549a416c82d0a71589e33090ecac4313842ad940ea3630a0c185849b23620b72ac9c5dd0535516e2ee88752ab14e362ee96faa2cb0c2c33287230c7a165c141849b1132224444e87d910a6219c86f876522ca4e34b4e960722a20f7c1f1825501b6120c2f2939b02ae4bda999d64d1079481e2ad93328d3f1a7c31c4c1bac4259a260bc5610e6e46e4acc4c118c9a5ad24cac451132930261e6875697ff2264429955897e715043788718951f1bbc5474aff8bf21ab2547c6750e02481a30bd71f0c2e516c60d46178c2e2bfcb138c09151e2ffc26f86e30ab644445f9940f0c7618fc3218c171822134cac9572989465c9e21e841caa0f0fe428d52078c9217e4a838e1b0b721a949038716ae4b03dc1954193811a064aa0fc661061a507a60cc1ef02ee3daa547cc090aca48f460c861715fe2a3c0bb855f031a3e42a88c4492a21589e2b88c08a8233aec0dc8f5a971b05dc7c74617a19e185a4cac66d253d185e60c8617151e07ec0fe945b1836264c4ca962709362e3460886e317fe50441aa5627ac4e2fcc547889123863024b91c55f2e21589e30b945b18361a04b0781d70eb12e3639b855f1811185ea2d8c1b2c4e305c9ef8b8d0e0243845ff8c090dc6199431f855b0c2e1cea870c56521c1589eb91945ba8b62ffcb5d8c08a8b730242b784e328b6304437096272575516e2b2972528b62fcab92cc0908a219b4b13929eae474a8c60d5721865e1bac43f55dd861609ecaee537da6fa45e2b8fd0cf1831589e2af8a8e8fa70e0cace46178c7e0c2c44c8897112222743ec885323861d94aac969d0bb6185c1aa8bfe8c2f1c9c27086e322b62fccb1387d30c2e122416f83df06e248fa171c265040e0b8c1214d3b90221262127c24f1a755c7603e80b2ab030afcab8555f81da557cac080ce8e7f1bb439f571ba05a3bec27d9022ae33059488f4097852a025ab8bc55f17bd5c5622984c308e95c4e036812ea5a70a54969571189c615b48fe570fac86511ab86cce12599508686384092841273e32689ceae170404a6351fba3f64872b84c4e30c11454e860876122a6183424956b58e5e5ad2b51c6e32d715a162189684ac3b0684b0e44038ca6100aabcc0db2af1212e0e1884aa9c30364a7046a98c921aa2998c64d2d454866023921886ab1bc49984205840a0d52aabc6e52aad5c1e2f6925cad6f2edc2098b9ca63b5adc07681e88fe30ccc3f89066a16313842ad931d0e76181c305923f107642c2b82d0c120cd5c0e269847b08fe4f7422a951b06f95c0626184a28df31be49395601ac022b32b7fc753223a1d5ab7ec6f921991946328969aadf7197c34756f985060e52954d2a90e6d4ece92293b2adef338439d56f3a1824664b794d1b8c9e19e468d56f58cc21a3a354c6730d515bb625984908f8700cc3e18216a853010c020837ea82b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc1168cee878b0d0c36886270c62167c17f82fd21fa33aa0c9c6310c4e1ae4789949f048a1b440c98d050789064e2cf813f032600ec87e9189011a32c20c9cccf29360e840c943c5a76e0d0c31386310b3a167c2d18013003e032c0378247045a36cc17d949b07420f12682c3430d72527c12286270c62167c0608cef21fa0bec36883c103fe0e84bd44cef8686527c12286d1199e33aea4d8ce987420f02668c63f0c8631c2539d68b2c7229224b4c6270c620bec16b8dae8d730b4c2ce86270c3e168c53986b92e921a9caf08cd11af51ae61698a730d72167c2d1824b0da21b64361836b19d633bc4b48d711aa60f640ea8ccb86ea33a24b4cb4119de25944b495e119965e42677c6d11b2533ae5a0896512d21b446b4979f2bc2364c665c16501e2262cbce46b9968216745d986d10b4608bc35c8b8494e733bc169949f177e16745d986430dc2167c2d1824b048a1b4414e83b514e62e1419783831b0e35a46aa83d9074209446848ccb19d633ec9e98d2503ae32b406c94e1249e0c4a67dc199032a4db2665c1d528d234940ca8cca99df0b4ca4f8bbf0b3a2ecc32186e117260ccc9558a7302fa2eba676c1d71b2532bebc9979e8b4f1b44a5042d78b3e168c1348246848b1b0c30f82d31b2e1d043688d85048a0e0c36882d70d961b0c5c283c915ea2a14b8b81ef1b3a349c1b4c5850e310b5e36c863107623614677859f0d8652541b3836923f243f416b424599f6169c67686d11b0a33bc2ce859f0b460f540d881db03aa077c6858d6d1a4e32bc040824501ae355c05987830f8234145f08bed178e4eb43708d4123f64e2a682c6d90b3a168c361949506ce0da49c497828b4f33ec3688d850c621b642ce861f0b3e168c36183751aae091c87e826922560d9c6a08da316922f845f68bc70b4e47ea67dc6d107063612677c04900965eca673cce719f617146794cb19a0a338c1ba8d0885af4c2cbd942d38b3e168c168824b05a60f4c6ac823905ae527c63c42d78b3e168c168824b05a60f4c6ac859d047231b4adc95e285a71b4431886d90b3a167c16982d70762359411c8c6d158e32c4a4f82bf2c2631e45f386e10c860cbc1c18d09191a067c0cd936c99630b5c16986d90c620ec4bc08d650472167c2ce8c6d05a251e436886c32c460c945bc86b917ce0edc1b586d10d9618bc30f86c30e2e1c64a02979914cd1ae61c182111a7d0b5e2cf85a305a2092c16b8d590742355a16bc2d305a21b442cf94790472286c8fc83d916662b1c6c381ef06ea34a4677815f2bd90b4e16886d10b3e3594a3c823914360b4c8fc83d92ef635c435082d519610b4e2cf859d047231b416886d10c621b641d883b307b20b4c6b48d0706ea0e0c6748be703aa0ed41db8d2316f231e456381972f4d0b4e2cf859d047231b436882d705a60c1c5bc949f2c2631e45f38723070634246c786b918c935962cf85a305a2092c6b246b98a9a1ae2bdbd47500ba4242bd9cced06ea355aaf1c61704722e4a668c59d0b3e2ee45de85dd17651b4666886d1291e55162a09000a95f01d403b838ea91f5e1c80053e7a7ce34b2a27c42b0852375a9f3cd210b8a34da710c6430dc255149664a1d8b3e168ca2746d1943a334430f86d10c4e1a9cbc086a501f609c436593e70b3a40040b78e212441287650e8cd1200128763688cd10c4e187c50e84470d4928760b7948f0da23344313861f0b3e168c2d086c30d4a1a9c3a0827101f6091ca7b94f500b600aca978a1d1aca17146e25499a3f25742a3cca1d047225a2368c6d128f20d746d3548f99a237b2914c2712bc543e61af94869c4337b46db85a91a9d1b46710859f0b4609c41238cd10d961b64368859d0d8640042a390f91bda36dc6a78d651b8a17142d48c6c9c43334436586270c62167430f859f0b4237b46db8d4f1afe16a45068c7118da1a34186830b2002373c5b98bb302de4f9c71091211aca0bf42e294991b8947e60c28187231133466d3827523f251cc2ce859f251e1124a40978d23c6334442c97ac99a347e4a40978d04ea51cc8f1838f06be0d741a1859d0b3e4a3c22484230e26168c1238d4f2452373c6bf8cd101ce37646b28cdf02aa0c341275229a3f25204bc6827528e6478c38986d70e3e523c62a51f9af6652bc91486270c5e167c023804d143a129c8fc89c4a45309d4bd994af0bfe1c4c365862f0c3e1b0c2c9922924a95ed607b8592af67189c4e754af8b3a167c22494aeaf5f09d4365859d0b3e1b0c94792552f5d5ec6a7a91009b8f371c0d08197198948ae317859d0c3e1684915847aaf5f189c30f86aaaf5b18bc30f8478a91f523c66f57ab990a348c1508d1eaf53341c68483db1a015c5e5f6971715095e9e370963cae7f0f6cb9f8d1eaf4b340c68382a11905371e6e38cc6af4709948cf57a180d20194191579f9ad234fc1508c8c999f35146c38347199d154e2288552af3b189c30f86a6af37167c2d0841caf33144cbc3579782be07fa3aac755093557deafb8c72adef5bdc2d557958cbe198c61e550790e61d8443a88470dae1b0c37092cd0b561564a835793a9ae0bf2bc8cd4f1afe0a8464f578f84d2467abc6c59d0b3e5e2e038806f0c055e2632f9382af0f110caa1547da8fa34dabc2c68d1afd5e0e08490e29adb35b469357818b3a168c15c826b04555dfe317861f0882) (ReplayFast.packedGroup 6 0x34442958ce28f1300f436b807500e6017c036816d0f12550a662c62f0c3e130423d4059815a36dc313862f0b3e11a402c8835895244fa02cc09500b1207e33392b48f131bfc292c6d70d86101428f816529ee04ba02ccdb708d20164bcc846f0b15047e0e1878880b336dc6a48469106a03c401f8d591ae205b46c38d111a26331406d8427096e342c40c8815103e1f043bf80592a52538a02cc03100f6002488080ab053a0b0c6838d0304ae149408f80589b0f070c6c38dbf1b921e2606d952d0f12207ca784d878386067466a8cd301b6109cab7952c9ae335c466b8dd3033a34526b8cd710a4e34426b8cd71033a149c6694d71838636fc6e49579216a54b26acc46f1b6d352668c8d4919b606742378ddc9a9334646e084691b96109c06d88352f323754ab780db2736537c0d8930b294d20d62348dcf0b3e120489f803f01b6121c688846f1b7e06746cc8cd32f323564aa184ed1b7a10cc0b280f10b3a167c6b88dc31b0e36240ad853d106a202425f86870c0609341379141006635226c3c27529ee539a6acd7990d961b0c222840521f21c6a04ac0951ab2361c6b28db70c4e18bc05684690952167c6db913f19e6362e2a097869b0f36dc31786d70c3e1b0c6c3977f2a86147c2c4847a9b0f02b46db86270c5e11942548d869a8335046e584871b81361e6db850d0b3e44fc6c2cd7b19e533d637086432ded33cea3b8cf50a4e14a46794cf59b7a14c467a4d7b82be542a6b8c5db2001356604a8db7198e35646b8850d0b2535c66638d592c521b5c36195431adb150428f4d65809204446674d5988ca34cc23481a71909353636586c304e6495402f95ec9a87287438d468f8dae16742d086c30a42546a04acdb70d1e35340858d430a2e34d40b2911f021618bc30f847b012a5edc0c8818b03a24b226a6c10b1a8613b4bcc803f0b3e11a4260913f1baa326c69a8dc1005e03540b284291b42447c04583631b1e35340ad82590edd1a3e6db810b1a86145c3478de09a87550c03a81308d1f042c6db86cb0c4e18bc3479475010e01343fb84690322128c6a091b3135a15bc061468f8ab236dcbcc861f0b3e350c2209543265a134c89f868f1a62149c696468f895e1b2c313859d0c3e167c36194ab0ea6030c913855f1ab230bc6168c2b0c7a197c2ee95070d1d35662478dc49a8718bc2ac861f08f53506244848f1b7534fe3c281829a53011c98b4d0da1f21d02682c109231133beb21910099db06940a581f8878b011c1e24ceb8b3e1684baa4ccf8b46168401b973c99970994175919e99630bb4a6c4caf82d64a32652c16b2c8125a607591168da304048ab46b9857e0c922d3c08501550c4e40191a8846f08dc0d981b519450bee023804b060509160eb81fe8187030c17d82450da21b2c2ce85a10d861c5c38c8bf30d4609cc2ff85492a3618bc30f8a6708f253d405542fb8da21b2c2ce859f0d865df438b42d38b3e168c13282468327329402586270c620f249128ca481871b4431386310d720bec4b480c307aa0b4c67682fc8187091435c82fb12d20e840c980c30da218c43138f130db208ac6528313150a2bd45ef81771a390c4e31886271e263294368859d0b460ed466583131b220b5cba48cae86271b4436c859d0b461b0c2d3947d05ae5d24189836b261632c22d3c6d10d961b0c2d3871905ae0c4c0b681431961332e36886cb0d86297c56f8b6b0abe05dc68b83692f510c4e1ed86310c4e0b5c17e94d70da21b64361859d0b465d241b58f13061a5cfc18980eb02ca262c59b4cb19996354a652c6d929310bee2ed85a6845752544c140c3a93e064c5f68a2f0c62189c35c8f13048a1b442cf85a3018608ac1d091f905f60bfcbbd824701d601cc0ff422b876a2dfc56686d10c4e18c436c859d0b3e168c36195d1167207bc189836b21fa08ac17e806f00e6535c0ff8e3486270d8c985831329ae5eac25ac0eb22990c4e31386310b3e168c17e824700de01cc0ff97a9046f33940df8ca48187527c566819317da28bc31886270d723c4c12286d10db2187c3618c210786030c1b582c928ea08dc1ea8b3902ea343211bc6310c4e1ae4a4f819317da1b4436c86c3048a28bc061836b18422b3416982fd046e0bea169c2d70b4d08de31886270d723c4ca4f86d103be32c40be8c6a818718c43138f130dae1b642cf85a30b4243f41b182fd05f60f5406181df03ba4e3a0c9c59f0b4618c431386b9046e0bf4123807300de0914a4f8343199e33ac0c9832f03fe0e0c31886270d720bf4119949f0da216746568d2506f206d43f28b391a862cb211bc245293e1ae41a18ccf19d6064c1e382d3046e0d0c3688d930bb61b4436586c328de07fc2a4871a85a7167c5638b3302ee319211bc343293e091416986b9199e0f1c17a8ceb19de0d0c3688383053a18c430f8d691b223554a48823705924edc26084811b16039c25a931f062533be122949f0d72333c1a18ceb0d0e1b44a50978d28e607fc6c94ccf832605cc1a1949f048a18c436c83b30781064e1a186310c4e1ae4789949f048a1b442cf819319d60bec17f8d0d21fa0f146674ceb87920f020c9c3430c62189c35c8f130da2167c2d1819328d232c417e824700e6447c1c18d0899630f1468682f519610f1601c85a30b420234085802a83270d0c35c949f048a16742d183c50326)) (q (ReplayFast.packedGroup 6 0x13e0278d391b6e016429284b90d5f16742b294671b8a37642938de68a4b12e42c54517af0a37b202ccdb70882550c36b805909721b0c232851f08d233041e28de1193e067c68e411b8b4616840238085023501666db80590973162425c450d893e44fa25cc50d2f3200f4313862f0c3e167c2d185a108f643942518cc1008e02149db811b80561b5c36c81d3039e046a02ccdb700b2400428b859d088a00f4365859f0d861c6494797af23d2233a02cc4b92002016428bc44119ad12e62c48058823f486c38b4059890200f431786d70db2187c2d185a100b25e64286847b1982011c9db808503a6073c9c7405980b211148004059a52a550a027cdb70b3a16840278059023e546ca47411f9b6e047c2cf8481227e350208fcdb7088212e202cc59f090244fc696848f1a69013e02c8db7009e047c69684392f35047e6db811f0882550c25cccd72a89047e0568db70c4e18bc2cf8835015a189c317859d094e2a6c3178627015a129c2ce85a11b6e047ca8d8517097215943c444b99b6e11142ce859f0c06233c2ed862f23c65354357922b0ab212e228bc0ad0c4e18c413982691aea357417e82d514c9047e05686270c5e33dc2538dc30c4e167430f859f0ee9027e3bd809e809f01640568db70c4e18bc2ce861f0b3e103408f85250a2e013c2538dcd0eeb2a746628a9a81771b2c361871a809f1b5c361844108ca550c3be8165009e4efc0d880f903fd013e234803f193a10ac0278c8b01b2097c05d8d7b0ee91df62c4851e8eeb1104aa184ed08d232043ba8c7f02925c2a3bac469192e320205dc0d90882550c2768469007a320c05d8c8129be1e0c3c8877c8177320c040825f01b210ac07c803f015a012490b815f21c603fc0848c7f298e054c646912104da322464382d5040202dc9f587c70f0d013e2348c9d0882550c27680ad007a1dd46418081192a02ec02780b50f061e443be8c810092438c4418109191a054c63f40bb88d2320c64a84650c3e167c05d82d12f4632242e28c91199207549968b0a999310342c48cf28eeb10343ba40bb8882550c2768469015a00f46418c95010202ec3c187910efa320402490e301fe04240938c7e992b070c64d47758b12361228bc40d088a1dd406a80d90a2e11a46638c8a8eeb111420687750ef254dc66b8517888a02b4313862f0a2d1dd6222840d015a189c317877503624efc6648517894e32542378789119e535413982690a2e35dc16a8d5e999311a464f477d8efa31fc64bc52b192d1dd6222840d015a1dd46648cf500fa339267ac0ad081a33243ba8445016e1e0491b80a119cb335c28b4c97af32325a66bc6cb0b3a167c36184d30b124a3c38c4517888a189c3178631094e325423788cf0f12299428b94d49993111401e8d4c8eeb111401e82d12f1e1dd46af82d51a9a35da3bac2d12f1e11142348cc70eea00bc64482d51915331e2ce859f198d1dd63ba82d12f1e111401f8d5319ae355412e8cc90b12358266bc6270b3a167c667c9cf251d1dd63c882d509a61dd2664c4292ae91dd62d0859d2a3613b422286cb0b3e1b0c301928f241e09bc6b48d3d2ada3324bcc87188a4b16742cf8d2f088211942349543190a00bc03e80d501424efc3bc877503621dfc05b82d10a4a5e3c69082d51a46331e351920e8a4b1e44276803f1a6e10ac2928d312f32331c3be8ce528c634940a982610d811496215803f0dae1b0c29d95770a3e3494a5a8d1f04b656149858ce4897333d4550411f80b2047c20680ad095e18bc31384a70971141626f85048973167454d949f15421b84321859f153a189c30f873b11321efc2d585db1989047e206842700b236dc08f84b90ab218bc257861f0a4a11ea662c5dd0d4a2a7a292cdb70ab218bc2068627015a12bc253842701b600fc2928cc50f12233c46486d70d8635b4bcc8d15080a12dca6a8819049a1b04ac2815b19c63424a34835f1a15331654c8a970ab61a3e8678aa08a4b18bc2068627015a129c4678db728ea149434790008a4b362c6db44b98c5e189c05684af094e036c01f859d0b3e34042928d6519ca2a6c54e88cf28ea333c66380ff02923314221978709da1df4a638793049a177c4048d3709721a1c3014cc5998e156436b86c30a3e34c427c8a968a4b036c642807d2472028228bc26905f9047e21380db096e20543bf811f2a5908de078914c823f036c25b81c310321e44257811f0ab218bc30f847b0362156411b80f10f1207fa11bc1b1015a08dc69893992616331a08fc1b10ab218bc30f847b1a6a0256078816d03fd01666db809500b2340428b84691a5e1494696811f1a6914960568cf68a2f3404365859d0b421b0c6428dc7033e5e646998d270a2e43e4a8d871a80b302540568db700b214942868d03198a145ca5e8cf299a737b4bc28dce998b36dc05685251a0633146698db70a1a335c0cd8c970a4e326a66bcdb70a1a336c2938cd699a7324c0cd8cd29a07119467bc6270c5e167c41a4cc59b6e14946888db70a1a34542938d188a4b5dfc317861f08f61624aa1859f198a44fc36b80ad007a1b0c28f852500c2438c0848d0319ee067c683cc81192614ac64b4cf79b7e374c2958cf68a4b1b5caa186c30a3e187c317847b01f21e242cf8cc5227e00f490b852500f2340c6f0804b033e323c6408c8906be0dd46464d039a2a) (q (ReplayFast.packedGroup 6 0x29bc3aa49118de24cba469c93f091624f23aac891214e08ac3aa89351bb645e44eb475591221d5437486e112e2276a3aac22b113a1d9444890df191225c44ed921d1312234cacc96b30eaa2444336830522e2269a4b8d0df243a25c44c489b71fa1322644b87df04220cbc1a44c81990224e24dbc971076e2622498c9b71bb624c2643c597248108ae537822a9903376c5024c7d8c76190c31f969b1409305e0e181bf1e712c9e74881c11cdd2c2e01c803d0de6525436d852294df159439a4a6b9ece3a3479a422ba4d608aa50dc6e32d4d2806371863f2c41277ea17883a8e830d4c3a0422ba19e08aa426c17d03223b52115c22b11f520d637792d48eeb196c164422b8456277c517856113064cf49b58896845708acb7e8a2e84570d0c4ef806700ca00dc01e806900d61b8c3ba8a0d106a0a748fd92bd1342224419b91c3045623ec4fb8381182e249cae881732bce58bc22789c1239645c49989228906b190c37189450eee268419992ab11f605f44fb480b876e3f423e3ce011dbe065c76747898dc65c223c3c413229d1df64c8865113351dee1dc86be8eef0ed47e84775807600f432888332a6a1bbc5178a2714365a6c2df865f0caa176c9c189448deb194c377969a8ca31bd432846bf85161964a6046af8096011c31b862b060518c6a9b8487247100362d4800d2d090abe0c2833f2ba1084e10993c1055d177e8ad92bf083d169e395872f0781149628485150db911062b997368853110454442fd8de629d435f86ed0dde0f045498a8d08522a449e8889924020bf454a915b257e2a1cac986168a1b51649e844b9a14e45e2220d6bb151510a69518a9505fb418c2b78a8a845f12bc2c5411ba39e2a42029c05320fa121c83c4053891e122483b405180a2014c2c48ceb19e5014e0288053006e034c36c859d0b461b0c11783eb05fa05ac08d842908824e24138961f222e064c86683c32211046e01b811b222d11060288053045e0fac17e816b0db216742d18429271209c415f910887d7013c1fc83698c5e187c23a42fd85fa0142117c051045e187c317804f07f211d417ec6cb0d860da2117c0530c4e18bc2cf85a105fa08bc1f5804f07f218bc30f93bd08e910a6a5f8cab01b635da1f5c4a9084233ca17ec0510c3e18bc02783f901a6014c00f84750c6252d417e91070b0a00dc00d8883253a33ca17ec56521f101460288d3885a71c4c6c9422f806e168c2d08d2880a70144029804f07f218bc30f847d0b0e34e2029c04f07f25eb2028c0dd01ae0144a5d8c7d00a632042148c930a62326a029c05101ba323c02880dd045e035c63e8ccb191252ec16b8c9d0852324c2e2804f0b3a167cbc08c870b5232440ef81f3164d014611780e500a212e42d38d9a80a3014411782d72001014606b82fd088232d4027822f05ae32fc2d1859d2712329c2d4803701a6167c223805119460b4c65485c51402486c1ba8cac80a3111c02780d705fa110465a83eb045e0b5c65f85a30b3a4e2465385a9006e034c024816300f2099465485c500a2202cb42405180a6014442685e888830bf41e286272c1d10a624f83c485fb021411785a30b3a4e2406984c1019a0bb417e8d44878b167c2d0955285fb0bf4260822f19d602148f586cb01a603343ad80c3009e16a4665859d0b3e169c6d08d571b3215bc2e28c5885fb08bc6f682d78892331a117c0e31afd013e6db8d8b009d05762139140809f36dc357804e817703b46584059832e544a027c0590dae1b0c6db87890882550c28f84ed009e02ec01780dd034a065c6e98d171b3a05641e2808b1976363401f815d1bbe10dc130876e82bb013c02c81a50dae1b0c6db87890882550c28f81971a2e367404581ed198e35e205dc0590dae1b0c6db87890882550c28f8787009e32640cc8c83191e022c64680bb198e0f6c64540598dae1b0c6db87890882550c28f878700b205741178cb705ae44c4a5442d79b6e11040278cc7191609d41ed8c8c845f1e1c3c48db70882016466382d71bb216742cf84d30c064a3c126802f009e1df40ac8db70882550c276859f045e010c3b78429098244fc3e3422f9aa60f6c6aa415d89ae5e3202cc78909aa1b0c3658d4300b21b5c3618db70f121104aa1851f0f0e1b2c2cf815d19160bf4023850d0e36341c898838b28d105766b1804f0f0e1df46ec81590b3a36dc3c484410dae1b0caa1851f007a167c2d1802f02ba43943bd85250ed2374491b829d014254dc03d807f0bbe4624095810b045e5e922efc0470ee901666ec87870b3a167c16988350092013447488e119ce016429585df0eee324a41ac6d70d8636dc3c484412a86147c36594190e351dde169804f1bb205646db878908821b5c36195430a3e167c01780dd02ba43943bd85250ed248dc050953700fe1dd41e28b0a82bb013c06e81591b6e00f4084815d106a04fc03d81b10eed0bf63188627060a0bf42ce859f193a31f464482d514d629b42ee84d314dd32de2699480992f09d48f147898f12013a559cac515662aa264acaa908262a5a559c55b156531fe68b819519b12c2e2cf8d1519c614ac8728d10906b012468247c79b120f6c6ba478983da16523c3cdb7009e07b423485948efb038c06e8c8a8ef7513c6de84371b851dd665c8ca30a5632d2292c0450086357225cc0e5196d01666eb94cb1b85) (ReplayFast.packedGroup 6 0x250c327856b0506514a2b5c3010cde016c01b803b13360a3c3bb82c913b626021ddc03903da0f6c7cc83471df50c0602d812112ba0c042b58931077623b449549318c964cea476c05b02422574180856b053a5e841db89492d0e016c090895d0cda5b8c4a5484d82fa253a2b5c3010242016c4ae89590cc215ac49588ed076e2132476c12100b62574180856b1256256433086f3007200ec86b884dad0e25222b5c12100ca01a41dd83292c590c06090893112b2251c02d895d00720c042b5894d11da3c1a2b5c64b0ad50c06090893112b2251c02d895d00ce0194034806b109a24aca4489350602253249ac1210ca232344a9484d824224c44ac805b12ba0ee4426893512992136090806500d601a403394891292251c01c80130022048c426894e926b016c090830112b924c63438121128e016c4ae865112a6019401d8069065224c44958211061a3f5a498c12100ca01a4343832900b625743308037007619648c882c9129209e4a29492d8c7a00e401e86910b523bda476c1231179236601d803d0b790b3632d863f006e00ec01e82c5059a0c1423e84790ab212bcaad96d680b729bc476805b024223644a696d51179236653788ed00b60c2c46c48ed8dbe1b8c37084f51399236602d863f0cc200dc01e91af114e569442985592bea1a52461c12100ca00dc01d80690cb60a3c405c32905911df63b0974c8b83156439c405b80b617023a8c67323a117063be85c10076275c4be90c7140a190c37287508efb1df402dc64d0e62016a3f5c2832eb11df62e089d70076431c50286e10de631f43a8c1210ea225623a0c2391fb51cd601e8833091627fa2e0c0690242005412186e30b821cdc44890a7235e46a44ac848b12ad17062ad856111b113c61978c8684571bd450241218e6a08ac01e812109e2376c96b87770b821d045108a09133645e42cb86e7066627c23a0c12109e21ddc6ed86f30e6a08ac3718c7d0e8256dc4cb474184561cd435fd4590caf1b8cba645c189e204841dd86be89e313c409087350456170437386e30cae1df44058337136e52541c085ca8caf08acb4395bf0cc219b43338871136e269c32b89af140a27fc2f88cfe8b8313c43f5832d02420cdc2e086510e6a08ac3a0968722ee264445185972bb226323a0c32d02420cdc2e0822b0cc2199c4618337132e1d044c948c3845619841968121066e170439a86bd09c2230c115866713c9230e4f587418d9e1bcc32585f10e8248522e0c5c10e6a08acb24899a8fd708ac2788121292a0e042e085cb219e1dee6448a208b970c3490f91788b83170432381210de61cd4276822b0026005c8fd85cb131a279439783370b3e1c0c9d245c18e6a5aec11544f5807600f42e044f18e6a08ac27889432d7624da278c121101624bc49b83330e6a194449c86e70456138435e41218e6a08ac39289350b2e1b9c6408121125a0cbc49b84e12bb25634451823322f246a44694441a43e43b2090c441190224d40338069071e13c44e988a7114a228c3df87df248a4304033806500d201ac09089810ef6230c4b5965312e90486115863d0cc21cd437385970e4a0b4401b803b007a0cbc1c18fdb2e420d2c27a81211fb216ac72187bd01be534a278cddb0e6a00e44be838311da048c77f4441888215646408735126a1b9c11592cd112e224492290a709e245e439a822b12fa0cbc30789ea89e308ac3438ddb125a3f6c777823311a511063f58c8109e208ac220892d0a1a24fa220c93509e2190c64087350dce08ac01b803b007a0a2c32d847f09260b2423e84af11320c1422988530882198434a44418e6a1b9c11589eb088224c2647c6610d2113c66408c931902323c49a84f114421cd4373859704560cbc8bc89f1914657644f844f199223204647893f0e6a24d4373859704561c940338039007a01a41c7832f070645e4452923f09e24102649c92d1302324632c873e991f376c4a18c8b8c961cfa640c9351902084439a86e70b2e019c034838f1915323601c803b2ee1322e39a822b0e4a00e401d803d070650ec77284f51fb1320664090cf1301320649a86450e6a1b9c1158037007a32044be874d0cda4cc44b64c818e6a1b9c95e8891214e274e8bc822a926b1cd4115803b007a24d44bb865110661bbc2df8755130225f42ed892d0dc619849c14935845600dc01d89350dea24e4640828b0cc2274c50486590592276e18294d293a714341154935845624d44e986512b7626da4e9c935219e28224d3c22b007600f432886ef0b7e26dc2ed8834926b00ec01e89350dde170632985c0926b24d411595bb140924d601e883313b520d6330918e8eab00ec01e88348e6b24d43aa85670e691d5649a8755134e274c5028c898c9a016a4edc22b0c8e431437288970b9649144ff8fdb0466122a4e9c03b218d26de01e8a09106628824d3c6f1007600f44d389b714124b544a149b7845618fc8bc88a30ec226dc39c49a78456269c8bc88a30ec221dc4dbc5590e69269e3208661007600f4504940b2b1124d63aa822b007600f44e688330dde275c2df85c10bb6195449a89898cc2463c8bf91788eab1d5453790cf0936276a4b8c7030be21c523aac755070200e401e89710a82555438f49719122429c115917704561974330866d0cce275c4d389d3091617c426486a50d5a188c17584a88eab)))) (q (q (ReplayFast.packedGroup 6 0xdae379836a85c719343a8848b0b3e08c476b879d00260b8c896869c8a4b0044a88423b82d214949eb400f8086003c11d40778262009c0378077044a55ccb22449f837a07e2065c49f019514262e389b1092113d600890eb0d46428a268c0c70d0a0f2494c44ab8de2147a02cc0dd00b10eee216843520f50c260b4850927ad0c06271856d0abe503a166c0f92299085e320827b06120a9a09fc0110daa48348e641219e0e0684729411f8046009c0c840c98de60ed41b3406b9f7601a61ed903a80cf03bc9e54065a716488ca70405b8cb60a4405382c8807b076c949403b8fea48143b1889d0aaa182c39c4039802201e490d82730e2d00de00880fb21d6047a016c6490bf24f1a00bc0110092496200ac6e30ab6494caf340138c9a19cc26885f30d49004600880170de6048401d803d0026252400a8953095616fc96b8649019224ac4ac921d0bde1fcc4ab88530cbe085a00ac0110242004c4a48333005a190c37092ab109a22f2009c935002a004c380801110164afc49780c91261005637a8121005a004c008801500d200dc4c886e1048624d44cb86652706176cb198946806f1bd413d8307005a048400a8069006e00e424d8a0504861e4439a4039802e224444e90df0eca0e541ef832d0702525201bc27b005a191c00b80372856124c1c08891292a437c1968394806f1bd40168647002e1ad437186e12df250b44e69205070222742e08b0a8027016c00b86f300ce0194034806b09ea4884016801100b6268409095b912c900460168723002e1bcc02d812100ce019401c8037007600f4034806b066e435ca4a83b507025e840088965128a23ec323830704f627dc2af84f52442165c370873b113222743e788532ce21d9415582a713824cc451386652ede24b2008c0170de600e401d90d7076a004400983cd237a0326090976b11e624fa009c011002e1bcc01c803b21ae0ed4090806700ca01a4035801329120c1c45c4013802e1bcc01c803b21ae0ed40088121002624ac49a976a8027004400b86f3007200ec86b83b5002607bc032806703fe01a40908015048600dc185830711a624fc11c91bd1c463b641d0819b1ec1004e0908905060e2402008c22b2222005c03280670de600e401d90d703fe04841da97a10026004406482cd002e048437980390076435c1da97a1006e04fc6fe8e3d074223b209fc1a1032e3bd41d08eca8193019c009813f002e019437980390076435c0ff8011024203241da97a100d201aca4488b3119602c474c8e891ce60e840d98e80859b062c3bb422b8e023022016d0cf002e1bcc27a877b219e04844ae830b0d0e048403280690652433c02d8a2f14121a1c034806b005a180c33d90cf00b645a4517402da19e01a409080150486257402d8a2f2c6628542ee82391fd5005e8678121002a01a449a802d0456176c00b8a2111b228242ee88df1429005e11585db024201940348935065200ec01e88d91186005c49f892b12720c2cb9a40178456176c46c812100ca01a449a8329007600f400b830112a5005e11585db11b2005c16683090cca09ec372802d0b7a00dc01e93d12aba226444887d1095e1f6486f89af27e64bec442891513220f343ac42cd918608ac2ed88d90242019403489350652005c867803b140a5dac1e38fd4845724d400b82cd0776230c49f885d04550eee1668017219e252c461894310ba0eea461c12100ca01a449a8329219e230c49e494b97fe4f42166c121126a16f400b90cf12ba25644a586e50cc64e0c49588c307820b324a3c9930bba2642484c56d2641202e3a9861d101516f6888802d80b624d451390cf145e04844b2801727a2226442995590bb601940348329007600f401685bd141900b602d812112ca433c51793d11132214caac830b007600f4b9a40178242251c484805b1306005c034801504861a040d8893512fa0c2c8678981005a1c04a03896b23621e444bb960512f5005e4b6801100ca0484066893512fa251c18580690652016c4c1801700d63a7c95f9031091e106c8144909926a25f4090894706160194034832900220324484894d12da02c474f494d80b6260c8ad805b0e02260a49ec3c12c5924de2718554926b433c6444931824224ac3c8893c91e70484bb5830b125523b60d081951c25237e1219632901704840328037007601a4316867510151e461418fce8eef00e401b8eda8eab1ba499b465184724582029c0531d5a3abc2428eaa87f71574b5f4301aed65cd202dd0cf00b504a631e866f23da45fc8d4405b87f604a40908065007601a402d83291fad016e02d812914420c2c18043fb80b604a451083010616016c0948a210242019401c803b007a01a41948efb0ca226041fd834712860f7c3aa88011412214c31e9735191d194601b812100ca01a409483291c8200e477d830100b62884b4b874900761bcc1e990d7074223cc2b5c19b1ee90fee02d821107771bd45044217807600f4b4d85bf0c765712094c301077615ac13d866f060e46bc45387d905b659dc8ff88ab0eca0a7409097a1007200dc016803b007a3f5c77d90231c82223c1f1825901aa01f40a981a101421de43c887c10d8204a41fd821687770c042b5829d02425e84183868700b6223c8d788a711561f3c3b28e1707c626dc32883bb11bd192e32593508ad70c04337805b219e) (ReplayFast.packedGroup 6 0x229c45187bf0f9e480442985b1143e266450389c10bb6463c4a084df145a1c942cc8035009e00ccb9087ed12fe256c11393f90dfa58341ea8d469383137c8888a2d0e4a166401780332e4225fc9848941061a0a924ccc6e7281916c601980350b6a19dc50386e70b62176c1be47e1a22246a451644f78e3a587c356434d835226e44e0899909ee281c2ee8a1f13c627644f587e1114e0d348c3897f145a1bcc4e849eb8dce00cc01a87bf240216cc8b0864504725b644a0831912b5278e1aa8a2d12ba256c33c837c89ef13dc92e89d889ef1bbc27b9187145a2746380871489ef137c20988a7114a228c90092092332458411c895b13a614e4299837713a213dcb8889ee93a715e42bd8a2d27be247a4e8c5992bb227ba1a6c03300620e0c19786eb069926664e089b9035200cc01a89d1143e2664503863d13c616ba4e8c8b113a6281c4d089d093a7278c38e88b1006600d42d785b10c8a1b7c37486e712821c544bf89d92db21b341c5856506421bfa4e0c1a91372176c4e989c1123d279601980350f7e48042d787ed0c7a19144ad8a1f1282276e33c8319139d274e4e98a070bb626e40d489db13c72144413829a93b7176c4588033006a16bc2d8863d0dce287c4ec86010bfe134c2b2859513af07ec0fe807893a7176c4ccc6ef137206a44e0891f13a628b4380822b27be1c644cc895b07020ccc98249d3835227344dc49d1945a27362099390938324544f749b38cce104c2bc8dee92f315f409e91ad2ea52556b73957a927700cc01a80311dd216dc78645b58bf216d248bd20909be5a441bb853891c700d4018853b09be140a423c033006a17742d741a98352433c50947a1805e00d40188409218e396478782c306c6429401080252e26442a261c4e12cad0aa63e782a4835306a449d88e30c8e0aa44d989e3055b157c2618738835306a430b82b313fa1bf415689788e97157c2aad2fd098722448e19710835306a44aa82b313fa130c4bc85550dc643244e84555856627f40d48955098625e498485db044e195415489b30ce200d4027802f0066155444c889110a64ed4aac8a191422134c39686750d563f7cba38e328aab0acc4fe82272e9a00b450844c3806600c43728885066252720d4c1a90c2e0aa44d989e308a2238c017803102fa157c0d7879f0f4a470c44e855507331acc39b42b38c86126c67089b683530aa44d9802f00620ab44bc83b5226a0cdcb09969f122e05cc50c874b11461e8447181ef03510ab601986e5055a0ac6a218896855b1b9415687368553278c1548a110986114c4e089d1056224ec32382b30ab249d44fe89b7108e225c1cc42b39382274401980351c4247244fe42b188a60aa45088677006a013c017803323aa08c4ab182b1056a0acc71749c18dc6156c27096571046599a4dbc033006a21ee37085b2855b278c2af88e285531a1c1548617055a278a154c9c111325d34229863f006a013c37086e513fa25e432986fd125e24ec4aa89b710f60aa24e0c453006a013c42989c10dc227f432989b7125e25524e0c7cf0f7e114c31f8035009e00cc2d989fd0ca624bc4aa82a91276449c34095a314310aa60178033055126de332863f0dc61b944e8897924ba1bf42ed96cb12750ab6508863f055a481444e83998936124c4fe86e3136d0ab6508863f005e00cc8338955073224ec13f82ad0f9e226424d939313fa26de8e489d0873300d402793f90e5a28641cc960d122d203e97b80b48327104c334856d08a2138c4078490802300440c949b1802247e24d7c0112f5d262e008898a934f0044a9749a180222a3a37fc0110dfd266e00890ca932f004487a49938022559a4c8c011243526360088cdc93070044a0949818022464a490c011124125f6008925492f7004491948838022220a48cc011123125de008920c88b7004422d49758022465a4b6c011236925ae0089120805700440154079802201e24b2c9f3137a245450b495d8472255a150ce5305423f7a4acc67521cd1b5e36b96eb009d255e8b0918b230d092612492e504d21c7243fc5970dd20cbc43f49538dae1b3436986c52ba9224e0fd8892929f4ae4ba6494d8912071425b90b52a11252639190b091971994465415d808a05724a3c727237d003612d800c928b05a49eb494381ba33b249fc56d2491093e019824e927b1b8cb8f49398e4e59a249ac6e32c411f0e02187c2926359ccb0048b98dc222e242ec63d10b90c263698308925f1cbc969492d8c865d3a495c62b2e95131622984c4812f061c04b49158cd24a2a482c57125e104960a48124819703bc06540c9866e0322480c5a12e8123ee06a971c91e71bcc96e48df8de64b421b3c6f306cd23660208f5a8d43073c35048d382ce05a438e48cb8c8250f2461c7232aad1f0e10087c2917b1934b8148b98e464be2307c6e30c1d22ce271928490bb197c8f6484d8cc65bb21b6c6f306d9202e32094408fa30fb49e4477b8ac24ac23bbd4e5246a127a39ac1cd2615049608081248a1716dc1f7850b2a351bd615d957082bb03940ae46d58ec2430419893cf0c1a0e52351c011081213a48da9197014e11f234ecf59037e3ae2253c61d0c46129a2f9c4c124da1294ac393dc8b831e9c8ea84c30c9a114c33b85a10b3e013ca8c83f9094e4cc453394c30632535a109c201042516f61e183c70746)) (q (ReplayFast.packedGroup 6 0x1b1c36d851a8127023404982fe800f00c400349e5a7fa4b624f1d6fb260d2776a19868d1399276633f96048a6b484c1f0814b02b214d24eac1b5182d274e7408f6303723c9a4e8c17d2dd1272e26f930c8413082412349c194e62c124ddc199032a3c7242bc075025e215a4dcc0ed00f10d0608b8340936f1984b6f49ab93563984702819d1c3926ae4d58f8f034e3b4a4d5c19b033e3c72134c04b04d201e24d2cf21032a3f2a4d0d2e726f50d061a0819093331b9c3758be0930f1b9c2d6497f9ca23c140d08fb090ab1d5442a90ba92a33dd47c4868d1f290bee312861d05f523e6a7a94f70321234633a86aa914325443f889e68a0b16a42189396873b0bcc85e86388267134c93c40cf96c6033c5b888a102e614145b9856f11f243c2067c0cf16860e744688b4c819f15a452b897f16c2048c1a1839d169a033c45083a9074204cc781855d16c525fe067839d169a22841d086f6914322848678b70914314145b98b63130e2d84371855b2b4a22844bf8b6e930f14145b98b630aca261c56b857714ae157c5c649878aca14145b98b63073a2d3406783c9167a46bc451876114ae157c9bc82b323364cd4ae78b568b8317049cf439da19e2dc4282839d16e525be37296dc873b2d8c1ce8a56819f033c5b78a570a0a2dcc8678b7112de2d8446b866d12ff21b45ab496fa19e2dc44b7856520e125be2af8b62819f14145b9917911461d848678b710c7e2d8c1598a5680430344067802100de090a282d2bf16da4a8c935911116de2cf45ab830b12662d341158ad7016208e416c87d722ce45821cec17d0a0a0e7459e49418dc64992282c5050aee2b5c2b9960d16ad14160be855f21e61414976884f0ec61aeca49493b86620e52499c30b0f2123e62af8a5691d71b7428d83f9009d238eaa4917891af26ecb5148d1876e1bcc92148c180da0e3a45bc24304ce09a438b48b1866656fcac888910e7122be13f93ae915b09bc13a836a8183030418b82bc90f717b4b614857adde147a428c6670cc22ed2222c445108f0fbc205482fa1521d3a413c105037e060a412c59d0dde1b72411c6872891206e32a93c68173122405c47cd83ca4e9c0f145458e0617d42a2450591521fd428246b78d760e5a322c703255d173638187510be2103438a853b0a651416bab884e873305f42af839889d31ad4ba64399a2a2481401d889d07310d3613982651b710ac62e690fc85531adc14187230c7e199418587391132224444e87d910a6219c86f87652a9a0b6cb4e960722a259ac1f183df01b6120c12a9654835f0aa428281a9035e0ac41a68a0311d613a42af970c869b0ac41a644e9806600d4321887a869b4a8c1a6866709d223742d9c6430dc21d32274c56f23b50d36019803511f2282c2af8e2085630ac42af834d0aca19121a6c34d0bf213a42d988ae869b157c1a689d489d316d44d0837d0cba16cc4d289dd06c315b48ed42b191d622b44d0942711f25aec46841af8c7e06bc15888510f9222444db93d1056623742d8836089730874351851a86c322dc86488c08567157c39c42b1835206bc3788687006a013c01882b105661cb438083550f424a3c2228f11226e539c82842b389720acc50542b1835e497441381af0bb612e415887a10de215042b28409218e146c28e84e906c24a0a3d0c6f10a82130e38087188563472414d89be835f00cc0d786e505624f420d7c4c30c7e00bc01981af061a0a943e788990e72157c46841af898625bc49988d1098618fc01780310abe0acc39c89cb11361bf43d1898702fa06ba261c6e30ab6130c41296d68a0b0aa428285650f9a27a4a1387a08f9b1bc42a081a9006a0acc4f0840924ba431c8e4851b0a3a17ec4d5841f0f9a104c4b9836320991f86136838e8f9b1b94019803127a2225c3ef8351070255523d0c2b313c119268bb88a321821d8439b86b520891416154850511ae15844e3450591ae0aa44e396a3112e208c371803500621412322c0350ca61bec20487a1209d16ce2af834d8dc6130c41188972d450aa686781a911620d3429d854113b20aa450f87cd1282134c2d98a070b6a19244d089b9145a104c2bc914f105e22a42fc86a5267e19e44ad45b38a82276401980350dce19142d9885711c51f360d488b10f9a1f84490831f2db11f8626d83210d591f3645885490a0626e42a089d909be14ec2ed8601131626cc48c948d0cea28b2281c64f1b2a262c67f42a98a82276426f85470a9214ec0d48035009e00cc01882a912821f3445388a50f7e208c4cc8503140e1bac4bf9309044e1c1c7768d5112891f360d487cd0fc226e23e6c1a90a8227642a385490a761204209841f0f9a238c410881b229e15b44f747cd93b200d402780330dbe1b9c3758a0712fe4c2411387071276352ca7942a98d0e276426f81a9006a013c018829d061a0aa44dc841f082616c43e688232412140c8a786df0af2274c51683250e5a1c04a798ef88b630c34017803305490aa6186802f00660aa43f0434d835200bc019834d222228b42d889d913de211c4a0856f1382287c18691f505530aa445349c18b6a281c3f088a713ca176c3d34847869a444451681a91382287c4f786671102229c3df88472392281a423c63d108d27064f79111145a199c32785b519fe281c2ed856f21da279445345b1a22228b433380350fc2) (q (ReplayFast.packedGroup 6 0x1cb49ff81e29a1715242a38d0a9aa73e4478f819b1cc535461d3872d0681353637e94230191352e7aa900506ea40fa5a6d6191f6520c60b488309617196c893818c9443006c3898711161510ae6648a21169a1a342154d498e1a57a26a3c8252c1135160d08e40964f061c19e802a9617045c6838cd288572c9c7e1415d82ba549c2158b0a9a873eac79d83751f3934f61f784ea9a4333140ce8f64940734845018f1f03323b5269dca0b1a63291c51f8a3d14761b8cb4484e10ab6475a697ca47147e28f45008a3a840f081c1214d2d832a3dfa694c65b056e18e2671c14902a63d12476c8ed1db53376664895119ba065467149498dc62522692c4eb1049348e0d083471c213486501819503463e42501ca031ed9347e32d82ca9a2b068470f49438d1a41d2411c61d2de103664a180d886af208c1ab4d1386ea40ea688c0f322ba018401c4d0b80720184194469d8d3a3e42684c2ed21dd341e07980389a0b008cb934cff99fe3eea681ce411cce1a3472e4cffa54a3e1267bcefb1e461a3478c435f8de60d7c38b4cf5a12640bc346909e941b40bc77d84fd2045282e5058a0d1d0e06e47974cedae6a40ca675d1e1030528360da8a0c99cf03b401c4ce5a916334a443d775110d338e77d868d1e453356a588cd499c33f0c78c81951f11221e4438fc899bb254466481951e3133662fb807899af0ebc1e14ccb9df606547ba4cc99f9a3e9a663cf8f03663d5a662c1a303323b3a660cf9f19823bca65cd0912202007c65c4cc1834238ea65fc1db27b132eebc3836883d705040f54cb9a8d6078a651c26905ea03f2104d0fd04120daa476cca311da065c6fe4ca7878e47140e492eb194e0c2c80b8f9f03763cfa200c61f0c5e11f21fbc97508020fda65bc30b039132d60b493c294970104525442b82ba10aca934cb188860fbcac54cad9dfa06847224887910e3b440cb8e02995718fc1564ca391da3b2a5dace1503423b321adcca3146d08ee11d835b176926e613989b899530afc16183c104ee468c1254a6194fa298453a95b91505329e52387d314712756505888713a9328e5238a43147229042ee894a993b447c1d683c0906320c4a774c939dd63e5c0d08e3085830ad41608638991b021c08581909913188c9794c818c3a5b1263ecc7d1c9e068c0d28e0098fb389cb0e8ede901b0f340f4414d901a053260bc72d02c64ffa5ffc43d083d2ed60b4927c971b196c23d4b7381fa53d25b8d50303d12dbe330979487ef00ac4b683f6885710c4215907696c7058ca8140459f823a3c2478fbc808718fca2f93d0807f0114021803f1d292d8615c83249617420c212907e94af3ea412c8f9694970114525414d94ae3b040a68edc959f00c4019802f1bf51166252843d08b11b5e36186d68fcf16843f34a2f81ca01040a595312a4903a60748085145e4eda3dbc04116c11a061858ace88b31a0425483bb894a116420e415d81ca07e43db87b90d8205741dd4a9d80822d8a4a1c0e31539036606c8a9c901b0544585424f884e093a06cc0e701b100160dd89428007001400180350d821de4050800b1019000e3bc800296db0fb49b94b63808a010c79e4b61808600fc7384b578096099403c4b4d9f4e3a7c0dc8f4294af054c0a881491e6126e602389b8942b034c52b804700f101667ba80591c81284e5098a1496872cf484b842b21092cf621a8427211d12b6135827106c9116e22d84ac94af295c59e80e101b637d259ece2901aa3a3a52bc0dd01ca035c6fb45638a96158a4eac9d514ad2c9e75a81b91ea92c2e0ab814b1d852b5e02380e900f1274e4ea89d2953b3e8c7738e9c92cb09ac138836a8d33259449246978d32181434b4a8fa0523d0c298903094df0c341858b3a94d718849184a6589361b849ce4a579cd23b240dc8ebe81b303647474a4b807e39e2517c75b0199289e0b0950294433d740dc8ebc943f1934b8a498392ea260a50cc6550dde4352418c35b0475094e129883104be09447f8483184a63f9c12a900e84a7094c130825d1fd50bae175826504851f1e41887c6942b3cac7b381b91d05284e53581b5036639da508c197032a381a4eaca0b13aa28360d981b71cf5282e50589d5164d282e73f8f25038a3daa243ce0b090e37c2504c1d726e9281ebb28489090a3aca1abc75b06ae2964527975d14950a861509018940b3bfc76383751de115ae2b58e408c1f2a743f68a6486af456c528411b866e046c54986c72199046e19b811b152a0cb41ab8a890c1e2a2a1abc5650db61b3c36385410a3e0d5c5f94401880200aa08dc33702364444543411b940a0cdc367811b14c60f3cb7f411b866e1b3c08d833706724afc30b823905a2092c33884810d0e18fc185900b1fda0c945039003090a123cb4e917d05b1281e30b840d227e469c96b916728b62a32288c2390af6104c2884a058d9e1d5a501cfc9033a3b8a4ffc4e3250e5c424fec27f0c8e5d441ca49f782fe470c86f92e3215927c643f88a293d725d48bd49e98b1e162c292c16b01f214922a8c4e30ae21542423c28b0b3a195431c413f8db204fa422c55b2d0645249b043598de60d6240bc10b26e11446058867123e257243f486191a750816221870b0e22081436e8511108d000621680e1096e206440b8805246e000405048438ac6211442188050f320ff4005818293cf) (ReplayFast.packedGroup 6 0x1b045878ae105520c2c57b83a120311de6380872d0dda57a2360c0452222064c2c192bf17fe1c04074836488974444022870101d20e5c50592bf17fe49ac032844b148628ec51b841306163a6c81384892049112e88880450e0203a41cb92bf17fe49ac0328a0b08962b84185850b99963e9a225ca0719c10f465018a0b1a5e28ec2b68a3e832701141cb819322d2189c380931900ca1cb4043818b25b60f4408b4193872e16448888541095e45a430e873f257e2ffc935853b1406112c5478ab30eae0c2c0c98a68872f0114078816d00ca07fa1b2ca072ece5d92161cf4f20c609ce2989056829b0f0c1e082c306d5019603293df008a4afc3439319222245a41e68bff296618740f183972b0203ccac7832904e209cc3a293c7049a06bc1b294b3029a11ac2438cc314c1121e2859060829b05345258b4320b20fbe50395ff01ca036c749439780ca4f7c02291112966078c1f791690c4e1c04396870d022e0e5c02243ef808a0fbc8888447219e152407a806527be52cc0f19319079a121c65c450b9e0e068c7d94487808a021c8b486270e024afc3968191004a045ca7b86f30e2232a486843ef808a01949ef91112966078c04391690c4e4c641e687010e5a121c8b4804500ca4f7c88894b303c6021c3139319079a1c0439685470a92064451081170de6357a1e8c71121a101962c28541008a0fbc078816d27be4afc3439319222245a486781d117fe1624b05844300ca0c941948b5704e209cc15f824d1686112c82c8a070a161d5c736819d1d0d019695f804526321504888858922d2582c5ff81d1079a433c38083ef0e5a01941e842698eae309c2ae8c3080cb05b4078844304d21c343898d4b140e1b04a6a826f0bfa1114b0480230fce545c1a1829d00ca1d5c502819d1e5e3ddc1ba8f6e8d8326a44c289ad0f1226f21e8d319257e44445ff81d1219e150402283ef19ea0f443ab8a070d811d5e54b8aa10ab62a62360d0851eaa14c484a460f81b6039c74f450b940e036c50280311496281425b881919c61b02243c6ed2c7d0196032902e88973d6484e853121150fbe9ef81d729fe52ca032d0091f223ae47ac80651fc50f4667b8cf5033a25421cbc08726320f340c843578aca16421a0d7752d5909de79d8fcb038a3a4a127c3a121a108961e390d084330f0c868420581be038481540d181a21d5a090c1211f65047e7ee8a111a2a3b5207ec3cd181203463ac86cf26890116396870122d218b4313854106821bcc02280d12dfe237c19b83b1022e34f441140d1868203441c5871302de45a437980450686189c316926b22224c6438092bf0e5a1a1c0d883cd1ad2208c221811f064a081423280fc840b189c50a8cc919ee51744a8850b022e2dcc0c8411f9b3e089c10240fd98fa0d5a068c04522d20d0437983650d0e1c0438b92bf089609bc30185b710450116343911122d2150438086270682208c2218d6924d64afc0228325023e152486783c311be0cdc1f784eb2c12009400d801f0496034410c899701fa53da10cc8ad0716089413b411f808a4c641e680a3a19e0f0a022c687222245a42a087012632189c1a086f3182e208c2218d69068618b430e92bf24d62ffc396829d076a2ed41828b6121f60f4468581b11aaa034c26a80ed02e6045c0c8811f00f65824ac585a51ac2176c389832d008a046c1cb87f32402214c3078697008a053454e8acf1a8607e43da92370f1e028c25884872a4e04946ff82591bf501161278c93008a32b412c82190f821de40518e5c808b3a3c52b80451c5254249118218849f05346a18cb7049e068471c83751c91093e7768ef1049e3c5265bce0f03423b1a5dac6f305920d7411082270c061c5a1a0c3410a821a1c8b488230c5a18749358701064a2ed46cf826b065235b4a684ca7987611446314bb5a2220d0498c85410d0e45a4411926b26b6433c1e083cd1a124a3495f8ce916c2351c1fc8d6917fe14ec69d8fdd1422282c5da8ed50342348c70e8e191be6123c575450b83ba49fa1a0c701194e5bfc6539169068218b430e850b059635a493593190e024afc0ee87c706ad329e1a091690c5a187428582cb0e8a44446b4926b26320f34653927f0f8d329e6ae93188683329c8b4862d0c3a142c16587450a8244444118d4707f235a4935853b068232dc0c68d3a8683351c8b486270e021cb40f1811f2c121bbc1a08d60994f45a4316861d0a160b2c3a293190a82208c6a38d6924d60f346538cb79982358c340450ba2d21504411850b24d6444498c8cb71a4b433c1e04cb78e021cb41cf83cd01a2008c00f8d252c11208e315861d104627562c184788a1744448b485411ad2187498c926b0a760fe46a3850b08ca1cfc6748d310782275465b89d28a1715046a391691ad2142c6a88a0a9adb16dc7424d3183c6280c698450b8a82351c6a8850a9a8f1c0439681630282009c08a81131a8d35468b4862726321c0439683a107821bb46a8811f1ac25822285d16927ba142c2b483c08a1744448b485411ad2078c9ee83f90c4e18b430e93190e5a14ec1cf90cf1a620f1c66e82c90a164f126b4c5850b124f726b1ce8b2c2e39d44bf4d61822e2094aed963e9abf33a48684d5d879a329a6acc1571dfd35562a4926b0e0235540768d0a9aaf3cbc0dd8f92976b2ed40cb81951bfd35568b486270e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1854b1d488d847222326c4c45122b25c426c3c5991185361627392de9aff199ca694d7780220abc1e48c1126a61abc4ba4d7588121bec8524d7181b655bc9cd4d6da4ba176c1f74d63a0ba35867a7852920c5357e21a95fe903b137c40e4509882614226aec5db139935662a781990aad355e10690c69aab05f4b084d51846645826a5c33327660de2411c3330c7e1b941c193d310464aaa6a4c4af0d2d351e87996528ee7137c3b94d4582fa34526a1c3f9128528669568a18998b1c0c3779434903b1bac66245eb886a17ac40e84be98ff31fc6994ccd999a349a696c6790632573251bcf071a5a3eca442ca37110934ee2ac94169a6f08fc9fb4d318ec6226ca0b4ce19ca633848304d2fa40a2274a0b4c9b9a6a336c0d08c9a934b26947c94d2b8e26359a694c81b1f4d348e07982bb2f6134867bf8fb31a5a0664783850f20c12dc65b881e69a3300a4a82462ba0723d441ba8ffc8c47188c31586a49a2b157c43e4d118d9e1c5a685d46d23b134162af93148f831f04810415d82ba34142564d039eca07047994cfba54649ac9f2443f9eee0f6c7ba411992d604620adc15b087e55fa0adc677095255fc2f883ba82ab053c0aa815b1d85032e06580232a550b5680b8ea305aa3fda387c70f2a451e1635c878529bd33de2f7899a887f10fc2524cf5a0be3ec40d28e5099cf48d49cd4ce38bea1c0c20a92b299c306947d947e3869e1f8c2494cdda1323d64295908a908f1a14423492b8e0624aa664cc2717462574627420784ce081a663c66123e5331619896a89983198443e4cbf8c7e19844574cb98c8e22ba547c38d151d141612d8504851b0a340154cb78de24b7a41cc839111532c63b18556836b346469a81b51979016e02d83f6995b3e4c732819b1e4132a605383f689af02a426b8a9c993342a48d74c7d98fa3b84715819b1ed5324e72d8f1703363e1a63ecc7d1da6065c7024c7d8342065470e4c17a11a42842e2900a886312849ee4425809e10c42128dc2953b193454e4c09808e01342524bb586360c7403c4b7387862d8618f832100f11e461838790964f46bc8d48ba8959f46a461641e983d20e840f14ab382fa00ec9774a9da7e61aaa547c38b00f12996853888a94c30e0c4174a57a35e2eaa525c44f2e5d28de861933e94430dac1e34a159ff60b9a508c04719cd0bc617890ee940f18fc8c29416940b18fcaad941693773c2c72b819b1f0915ae2b58efa931b02043bb406980d2408240dcd451df50ffe2f383fe86b7206c695427784ee0d6ca08449f81ae127a3bbc0e50eed253e330894e8c63109c3184193a5ca064a4c2c185164d141e2838cb092a31c9cb4c49438c86299205cc0db017117f633b970086131b3418441158bfa0452456c6652c6d209e0d88ea0806f111c01b48238dca33ea284c6690a1118c60708630903736b40db8d0e8fcf185c2ee8c128f83250c83647898332065c64c47798d82063225dc08909751d5e0f495e5022200aa280c7390dc61402291cf210a46410a035c06b20411b0639793288d7302044134523868e3f9225dcd29220112b6229953c894f42549ed903088b3116467a42698eae09a42b0855f1845116667b81a71a05112e026802b12da0fb4291442b885615bc2bc8a9888572ae42b68aa287df45e48bf8c8e87a316842cf862f0c4e5ca21cbd76129ad0c560a8812685cb0c5c18a807881ab036c06a8e5a85870b0c76f8cc51e050b0e6908faf032a3dea129c25305863dac0ce8ee0858726ec0d18ed284a73e3c78e81951f8d08eea568d3484270da411d86210c6611d20c9c26304960ce41b3415d88a6129c23a414d931a34da08ac2231035044e33094090d2903a60748cc7036e06ec79640e99ed23cdc0e08fc680cb01947b68f3b03823f2a06cc0ef252d01966ab81b3036e3d6a022ce2d1f92398c0cb8f90807f45a401f86270e021cb42a08944807f444403292eb008a019416181930e0245a43138c170e22058c0a0872d280632fc012801f0226045441280e908de084ca5986870b064afc5ff824b007e036407980ab27120c9419484bb053a09340a68b431f660e5c6968d5881b30194109804529664afc5ff81630586064c0a08025049600fc0d8870122d2189c60b87110e5a500c074846f197e160c67b80d919923374129803102a20572161c58501d1084e9ef92ea8327497c9758b632d8103a6074806502c6011439686870e024c649359169028232fc35c8627004a007c08a8113182e44f441286f10e224e246a3960b0b12511c14e8a03029b3f7c7fc90371e0e084c7bf40e980ca058c022872d0e0245a40a0861d0c4e009c08a811327fa1cfc41286f10e225824b05858925d608ac0a690d080cb011407484730d0e064c23182e50d724afc2358065298a11645ff82c2872f0fbc67042e5a4be0b94aa7435b837a06ec73e40e9808a064c1cb911106b60f44ac0870101d22d321e8d1110e0203a4505435b808a064c1e895810d0e10ac223854922d2187439f926b0e0203cc1cb8065257e0ca468884ad0dde121c1ad43d1808a44442a091690c3a1cfc38080e9072e01941e8442b872e16420c9d111008a1c0407491690c4e0e5c032872d0326160c225877908561b023bcc0871a911b0602280650e024c648b48627032644442c1844b010e156407492bf17fe292c93581af0ef2) (ReplayFast.packedGroup 6 0x192205ec48b047e4a9c4b88549124224645da80bd1a1502ceb188b94801f003c0a780b317ee3074606803f08ae4f7c5c8445788a215b460e8663257e185c209823922c2216c430919910265c442488559045d02ce0598c3f031e319a059d3df03624afc0d7845712662eb40598b9c88af30ec6538c63176e138c0be856d2155053e007814f27be4afc30b845718162fd45c783998abe0e64b884457a57e185c8b4865d007e18fc124845708260ab45c5830b04723fb480193d5083d115e5f88b87056608e444c900b200e4804b2f439984725d6a144c6ef0e29053e00781b127be4afc0a7828907320ccc484975d17550e661878c60851330bc1cc8b9a829f4afc0d7803f0512053c22b80b32c625d745d044578c7e58c41568c4685134afc0d783550f42176c1c0828908ae0a6c059885b11421d8469d89e888af0ccc484942d17510a2614487f102f22e5a208c03b2ca50a264da8b991b1630b20a7c14f2c6224cc5ca414fac623092007c00f036210440a78c79188628b46108c7b18d602ce20986690b32138c2b684511aaa20f441d88112402482424c8491109a0a6c29985390d1612c42f19585127225443c182890165053e208800f08ae310463b84130cd228945148c6909c6157c2b684512e4624fc4ff883d10761d8c40892012412226c248829b22c214e4966843501b609540a7939688af115c5fc8617181e18fc2b69723107a4804ac9829b126a0c0460a85db180a1b7c92b453789be104c44c889724024824b48829b22c20ddc2ed92630a6d12aeac9829b284a317a22bc63f09560ab46328d9d0c7e0ab4411845717be317c92e85db0536216c860921d21922daa255c4051865115e370959322a6216a22ad05520a614a47a444118822115461f866d183a319cb688d5488ab003c2088b6f08aa2fdc60684510c2e273494f85db0fce157492e8c0288ab2dbc91390ed114e228c45587cf24021d948609199260e21e46318c3116d22734ac985db18ba49749848c4b103a2f72208c00f0822185c4fe86671792229c45288a32402466422a857908265c8c4e6959322c2176c603891724ba2fea22acbc917e215bc3b34411801e06bc20884570cda35142bc866d18c2104c496896f217e5a1c9c88c5b17b658d4b70441196de18fc6a284110af24ad435986b50dc61b943708455136e311c62289cd2d0e176c9848b5e88ab461c4529209248a229c408857928525a1ca29861908aa104c4e685330a7221342f185e11b1d11565b28bd921923162208c41108a9115e6828c2e88ab09a432444119a8a30b44b788af1dde2f2c5aa90c9185510162af8d9721be594a0bdc5ef14324682007c00f02f60f866218c2118d6063e6aa8841240a594a0bdc17b17f2307c31f82ad181d05ee0bd818f18d20c3e2af817d050f15b46a3418f8c7e0ab46ce863f055a150437889f913ea1c0c0d885652582317c3709165175e182426e851b07f24ab44a185db256505ee619817989c6157c559400f8822003c0bc8bf7180619b42bc90ed114646641fd8c0c82f3003c392922702f219b48c388a7114622ac3e7919921821d946aa8c4b18ce20745ee887916d2089c6cc4179984e063c618405b83ea42e2007c7030de21504913800f133a2fdc60e8c0d0cda138c2288881253e229c45188ab0ab2214c8cc87651ab24b0460995ad0c7a2e441f083e3178a0e04186871b16a2176c2fb82872dea18cc36984af0dfe02a45c6400fa44e003c61f8c672df63552007d2270a821bc4381866121da229c45188ab0f7e1f3c8cc90c10eca4c1c43c8c3113e65a3c5b4800f02f605e45d68565258219fc62e82870da612ac28d812b025a0fe4956840505ca174c2ec85db048216bc106805a850f19fc37887030b3e4ce422b84551256264c120896d11d505ee31e92c118b905e642987d905060c2cb4e872909065532007d2270cc243b44519199260e27bc86088a5248a1c942e1888517ba0b44198935d127605ec0bc828729a63f6c960830f001e317437484e4882310443af89e10cc22f245f788a323321d84b9196a317f527865fa89e118011d7e4fe86611792228c3b0875e979322048c38bf093fb2fd46ca8c0a8ebf126ca0b855f2582301a208cbc9082234143af8c49185e278633688d68ebf18fc330874d115e1b8c3708b5f044e3112208cbc90e06150427686f31a0a366c3368579230e42fc45388a5114622ac0bd817910a6491490490c10ec21d944fe849b1b3e18fc4a79417275e1acc35a8199050e50a429a882f07c60e1c1c08311198a1c6c4f085db2dea12c43b7875f082214ca6cfd6e118b6089e113976c9b3730bc31f86610e9a1b849608c2a9793366c4dbcd9f136e461c45187610daa5a8c5e949b79b465af419889b711ae2f226d1c6e30dca2f226cdc3331b365b7437286e125822f5a6d0c96f170135562b68d54910b489c5ee888517591a8e32d86a297df2fbcb5d8bf09b3f157c0be8d450ade42dc4db4d99a7460ccc4e890ed1896366462e4d9dac6231326cdc56f26413666373929a978b30843928bc497fb1b8c3708bfc978b30846098bc513e2461a6cbc891282d3656336836090eb459c43a96069b234cc487285fc9aeb194c6ba4d8f82721dba6c6c239240645822cdc3f90bba250a272c59b09ca48fa6c5c55f0551230e33e96028c2b1b9439d88c31122)) (q (ReplayFast.packedGroup 6 0x9ec18388a7114622ac3e791990eca0f8c6ac860b055606940cb887c8193584c1da828f19ea0324054830529f6098c16a40c9876a11047a6838106ea03241318ff68d471f3c3238723060e09ecb1e82a70132083432684d30aca431c23d8a4b18bd1a364fd849b0e72317c2ac90c70812087c28e93a1025a260a345c27b061a30cc33186470f9e214caee82170d2a1a4404c820d095e176c2b2847f27ba431c9568c5f0ba6174463245fd8bee5ae4a0e8baa8bef2cec5b380cf284a55622f5c9ad1312568c2ed86e1133630aa2d9cb97185619bc2d944b98de215042b290c7081212e224bd187114a491445388110cda534c7ed830504664fdc17c8c63015a2734209868d092d153e33f85d285271c0c33f829313d513de265849b09ee15642b0821d0c7e4f44a0e8bd717a60c2c6b6421d93da316c62486ef218e10242a0821d0d46146a27bd2fd282e2f6a1a8c6e50cde4de48d78c990e9a09a445281a30c861f7c1a88d571855132e44890a7230d131e10690c718e512ee5d88d75174510c62af84e30c7e22e41808c36882b1984acd43618ade278a16ec1232d9908464498b60817f216c25791992e62162a01dc59704222682007d0cf001e4444007960d007602fc610800f17220b7418d8c1c85bb02fc007803b06c2105430b8c030cde12040d8830b235e229c3ec8853181a1574b69929f0c32182c16e96072d3a17846b844159806137c337867d2c1e02b4606855d0ade43b445388a30fb246642a7861906360b741858c1c86c30d8430b91c90aca304c09484cb18390d86606856f09c619bc2cf867d267e229c45287d92412114c2608565098a583c93680ad081a47fc2998b510a76196c5c6858d03ae36b425d9048817f003c88880be8507067c7bc40bf801e583405f415d8d0a1c0cb36815c849308841b5423d8de617aa0aec68519c608fc4eb40c59cae41c40d38f0a817f003c260800f007602fc14183d3018a0924199836125ea08f2062c1fd181216142a389210636057406281d3039e12b4872926d0862545c08a82e102fa3e0c79585311f010b862638bac82bb54ec0ae4283817e224c199836105060f4c5b880ad047a08e433582e12e0a1f5211ecc7913a2318a05fc4c105d619f4381966d017e08f44eb85f729d2099c38e42eb8cfa10542fa85d2847b02fc0fe867d0e0659b42c289210bee08f4a7485d3116e42bc229960f018a54f205fc5930cfa1c0cb36854907a62dc405f89210bee08f4a7482eb04ce1c5c37983c121a108f638185f7047a53a211fc23f0bee580a265c5fd21ca287a263cc6b18ba319c0948c6286c30ccc5df89d1175900ee0079111001e0c6c01d415b86c21324063957d1812224c0ad84c717690d862648c091126150428184cb131613da18dc677098a19342648c09112650143d3403b801e0d8401d8c1f066658c462a8c690abe138c83486e1239231c201dc3610e46003c01d831b180a1b8c2b084df267a225c44e87652c1a2e4c1e9830b1b62412c81083e307be48fc1e182bf22e60dcca258f5286370d8401d800f09020c6c44c889d10a61d94b0689a3133e18fc5c98649aab20c2cb4e8633886a0f8c1ef817981ca07d41c395fe80770d84007803b02f117ae547871882f317acb0681788bd718fc14190672c621fcc499830b18a219f438188ac82f358c45d2403b8362583401d40b3895e129201dc03b02f22eba01dc4ed050600ec4fa80b28b5f05849ff4361801e0d842d7830f181516beb0696dd0d6a4ec46828baa86c3003c2d783612c1a45e445388a310a61d84ba686e30dca2ff45e08b892ab25ae42ed9309169516be1b0917911461d8418d436186c20f86adf889086c318fc3f5960d28390c6ea0b849b0abe4724603431989820d5a143c541252902ce141803b189a31a48d891c918bd00ee2af84e302fa00ec427400f801e4a8c00780b3050e0f8418c831b133a2fdc27194450aba04cc60142798826166427191fd127e362441e80ad04f248046a8830286370c6491389e2863330c46069187114643044539201243a2da432783191a363b5c1b042878cf20a1c18d8c0f17f2157cb91876311364b3460a84578bf20df218dc30f131e2fc433688d702662fea143c457063605f42af82870b5e594a18dc45713f658c462681338a8219e432684d3139e04cca3d831b13ad115e6828457230e22ac3b285790cda19e485f864903325cac1f14457ac6224b46119427185502ce00780b308ae30845fb8b9112ba0b8c30b44578166115c5df8c4318d635540be8841240a454222bc457244e17ac6aa87631152461a2f5d0db1739115e91384571759150e2a1813286c3176c14d8c628167003c34380b306c22e4c6078bf90ce2157c2b684512e4620f43b188112402226c9668c1510664ab43a8861708260a6c8b0932b0922095405785ea86c302cc3ae863306c22e2c46b8bfb0de215044b8895d0c2d18ce5f8830f8ade1d9c8aa40b3816618cc1878baf1b3a419c37885410fe625c4900865118c918ce6198b9f02fa45442d7c17d0abe1fd49028763113a4b344a0814f986e509c61440b387a602cc3368d45230e228c86085af20ce053a2d7c66d0a8216bc6d08649125a412c2ac9421174d16be2bc8457a67e5c1445140b381661bc42a08971049234147ff8b97047230b20a7d631174102ce13480b30cde) (ReplayFast.packedGroup 6 0x5b6c913976309c61c9c5e78b9d02674cfc45288a3248a3f6c11c887f09a630eca1f8c34817b026c04c80bd0266451c13cc325078e4062108c83d1196067c2ab414f85aa2d6a099d227026615742718727029e2fa45dd8a2318a64cfc32d88a3097221fc637414f88a2138c8c388a323323564ad68a61170504ce134865b187e2e744de96db244e12e461a830b0252110461d83810e062fca05ec09b01325b6cbb196db179e2e74acd8c3e8133026c007809902660c3c19b95d102e60f2496486f30022157c0a797230ec6226c96682110cf20f2415380cf141e191c05e827918d90a9e33c84568423157c1e492c90357505c43b8b7c829f157c4df89c316ba054c62081ab0ec6226c96695a1029d06ae49b844f1821054e323855f061a21dc44c8891113622743e7885323861e8c3b289370c32184440582ab231e1a5412d809d086a57fc0fa81ab02a60f9a099c00f01320f2414a809b06e208441d783c702e64a04196855f0e4e138c15397230ec6226c1a88132854f138c2af8bd116ba191c30a4211801e026c04c837107920844b918763113620f4408856d08a2157c15384951a36181433485f126262f9a153d7230ec6226c41d87df0abe125c989863b0c7e334451584b926d23152108cbd10dca27141088c4127a2225c3ef865b065e4da421884b9185104ce43b8b488133026c00782a7061e0eac04c97230ec6226c2af813310ee2d02099c0992e461d8c44d883d240215b406186f30abe04cc96680cf0ca22de4953870323425a9446f43ab801e02641da856d20c502662af83ab16ba21dc1d5855f11322e7c5ae827b060e1f3c987820d0c8e0aac04c88530fb212ac61e870305c60c946209559054246ec2ed835f103512ae3358fa08757138c2af872725921bf4b098c3703a2076c2cb86e1259a225c91f9613076a43841b6826306ef3fe41bb8f4e826711442af87270c8e49dc09986b3107a47f2153c09b06e20eac2af82a7170a2f44b91883d0ec6480444d92cd17c22f4441992ad0ea21b4a153c74b0abe2e7c1088b5d0c8e4c6c183827b11321f3c1538e17041a00b461b42118c9e138c2af821109a61e746c38c3c842327143218c3709a617e457f86ef080e08421d5c09b06e20eac5e8849799562faa1d5c55f0aaa2e7c3e98c4086e30c3c04d435191361b9498986070f1504ce93b86b121d1026e007809b18d630c44f992270cda04cc379833706a2004414a82af07925744964818716d20dc433c8c11089e461c45383ab017a318a1b8c6f318d627cc6339187114e22949008853241220d42ed899b18ba564c631867f0e06191426e88de86a304cc635922718622eb499f88a712ba318c1718c6b0cda37e41498bad18ce0c2c42987d916d20c9413d91ff0c8235f443384832d390a4e1da9062843b4b242d9413398d6489c6188bdd02660a541e4835118d6125c633413397ba31ac618866d244e2eb499f88a5248a25747ed8c630466122c083cc6b2b36319a01dc6eb0075026e007821d0526026c1e492c916d6041c62695a11132214c19b95d1030e44d41578c3301861cbc0998c690cf22404171837d09d631943878536826727ec61980c30de6198c8c785db1336317ca288c650cfe1c0c2e986c10e2a0fcca82410787924b245b5864709ee0f249648b6b1866226442986470aca27ec2a081330b1631a4257866322e9026e6198baf09562dac2658c4d12622dac5d7830704f6191c62695a111321f3c155809b261e22743b288970fb21b8c9ca867106861c8c8dd83df105606840cb837506e2041c27288b90f8516ce19290208997191c265889909ef150434644cb84f60c1c3e7930f041a431c2658c5e88f7134c326847a89971b8461986a30d1631a2255cbaf13f630cc061872325920ed437e961318be06140e885970dc24384626939506da24c410d8263259a27ac44c8897113a480491f87650ca231943398c6906160f7c1b88ff88757104c408920109325b248b04293801e087414983ab0956132cb518b5f0af25ae427b8ba08757308cb518891214e45e461782e3159d0a4e1d584ab230e228c3b088a710a615e414984f7879241ca149c49b0bfa1594171829318b225745d344ab876a13da1d5c337135a0eac5aa96b9172e0abcae881870bd604cc61743aba5921bf41e485b28527150470d943127c1087610e800f17be30cc19783830dbe2ebc1e482af052a2f7c9b38c4d0aca1b944fd80c30266150463486630c7e4f4444c88972402214c3ef84ab0696319408e8293238e0f1c1d546df97be0cbc1c18d8d2b3a31941718c688da719445f3421d843a003a1a8c9db078e35da10ec3510e520f2410e83c709ef15e4831421da30e228c3b0849b0cda08745eb8b8111ae25745e992c117b1087633686e50e9a18348c388a30ec24bf42ac93d12d8e126c27b82e3043a1b7c5d0421d8da60872394c3510af241ca10ec21d13b6509c5d346df92ba311a369c65b230e229c3ec866d043a3fbca13895d18b10d461a883c716aa5ae45cb83c920950d465e58351172e276c2868c2e86a30e0c1a844c7a18a4f445b342798ada1c9c3348278854b310c2288727054a20f43e792012e5e31cc863925d041a176c10b829b18f65c1c63c42a589c6310c2b6830708a21c9cb8885571ab2067c1f188010f9e5cbc26382a485ab138cb6d8b9d1102))) (q (q (ReplayFast.packedGroup 6 0x25c0ed81dd032606bc3db81070abe3fe40998bb309c60ddc45c413399a204cc11c8c76820f31a40838bae827f584c4d8815c818f0f240639171027e1342105d459282d06b65d5941d22d606b20f3c66f03ce5a8c24d91772d72229c5af88530bed079e44890a7235d06b68bc8a5682f34b24b0983c902e6025c4288d1525920f2404b88510dfa45dc45388a30fb2480442987610936316c5d380b318b1025e2cf809682bb19dc8d2414f8792031c8b884d1259204fe85182652e4a2dc2099c55f0902505c44c889d10a61d94324410798ca317c24d918310b9025e33e91a480b7025c008800f029e041cb06805b06362fa202dc05b06362eec63a8c670e8215bc92288a5267d016e392867d035a016c5f48bbb18ce138c2b7933f114a49142788fdb18de08ccb024107801e004404b814f0cc204fc0838be522f2229c3ec920110a602cc5c183c920e615bc5ee40b3861608e416c82db234e02b4306840d01661a52083c0112c1a003c0088097029e19843438133020d04fe0a7859f0cfa1c0c02d813f029e19f402d859f02ba15bc83191a5078d05763308687020d053e0a7831b18f5053e5f68a31145a12040d8814f18f20574b068bbe82bb197c1c1832f0616186c11c85e30bc23f6cae587e9248a0a143ec87ff05b20f740fb81f5101d053e343805b177e0c2c13c867d01864692099c6612d9e138c45281330fbe534c185936923922e8a09fcb8322f2229c97f91a5168d041e0838bac82671c9420a8bb113e245e204dc0ad081a5da204cc5471321025e008831b012e0c3c04c405b8cfa1c0cb36805a8133025c008800f0132026c0a79171060a057204dc0110a1a58340d7809b0021026604b8011001e167c33e81332c1a0262099c011012e1434b068973013704cc5c040978022583400881790636025c2af872301362fac63b86e525fa138c09f409b835e120404d4097ac1a025a0bcc011001e19f4381966d00b600440bc81ad89921e7424585f10c9e55f4b5886ac82f3004433e80c3001e46941e383252bc2406204bcbdf175e31a49e88891214e025a0aecbdb1afe31820a7c30f14ae22949228bab17b61d04630413fa6ca225a099c63f090246bc45388a51156568c42992450eca1ad4a14830b2d3a18ccb0340bd886a05e2057c1f72bfd026e2af9417113a1d9444c88530fb2138c31f809b1772361c5c2409b8cca0c2cb4e96072cee0f7c1f180e5086a0e1c1c495fe81330c3c52b88a30ec246942638bda80b70abc1e480c709a20574120805b03cd025e8d787d317bd016e0c38757082e116a008c00f04560042009d21108410046007809b0132004c00882af079202bc62184e308a215b404b83372ba205cc0c38557107a480402d867906fa176c14d82e318f1016e2718c430ada11442ab88410f4a20ec41e8727240231ec05e867f25920cdc519829519ee1c0c02d95fb11be24c4105896d18ad02f65198c790536176c4cd95f680b74b245bf8c7b061a1904331920910a61efc19b86f3146628c451682950cfe191467b87030bb631ccafd88df0d26165c8ce820b096212cc13e828112da00ac62b83e90dce261c91f829f041e0cd402d81ac812f2fb4621856d08a2138c51983c9052a1c9c04b83c7075e4a040b986c7130a155c201883b09e231ca04bcbed09c628cc393865b012e20ec3ef84f126d231cc25c8c56812f196c621856d08a2138c51983c9055e5c442ab8559126205cc62b95d105321b1c36d8977027e215c33f841f1952025c1fb40af8026003c04c83c9244e41ca009c0990136003c00980af188602f40a781332e21053e621856d09c620ec904883d24022efc62186f30ca2173463c40bd815e310c5df80bd1262315c0a782a516fd053e964961303a2438205ecc7b177e19c43939711107a1efc900830b017a2dfc192864104f635f46c440bd81864b241da86fd2c26074463981850c7a564c63c90e10e06315c1b688df0dce083413184eb07e6175c2d640af817a053c05742118a82162a0a7c55d029e19348f783511991053e2ac92c92c260744ab040afadb6489c05740bda44e138c05e8451029e451c8c388a3115646643b28d5907c5053e228961302e620e205ec2d505262d6a057d7632db6053cb09817310f9004e04c809b00262efc05e80af026724c41a88c56815f310cb88883b0fbe2fb40998c4309da5c4441d9209107a4804408856d09c628c451686f10a8225c463c8413053645844ff932b0a7210dc11a80af1b1d02f66218bbf0ce215b422884e30e4e31ec18580bd16fe0f1c192864104f635ac43382111b1102f65df8c7b06162fb42b68451017a24c462b865b09c628cc39384b918e60e0c197887f190e1ff441d8d5907b902f65f69711107a20ec90088530fbe02f4099d36918ad02f632d8bbf18f60c2c3388a330aca12e4378854118e618f4ac98c790a8a1c0c5f9871504ea176c4eb972d0d25004e04c809b244e003c27180bd054e15740998b9d1746114400983c706e2228c8c3437197061c9c8cc855702e64fbc43f84ba8027256c4b08b9d0d0e5b6c0098bb72d6e461c4ab88a7114a204490092090922126414d85390a66036c21b82552b0a496a099d2270e4e138c099855d12ba0dc2009c6730026273c18f8b6113ae150a1b8c4d30c9a1e74627835189a60a1a099c133179d0a9e05e809b0132) (ReplayFast.packedGroup 6 0x189c8b4862f001a26bc94e84a3002d00d62c2800d9b4e00d402783f90c5e187c061800d00a205a42008a67057e15046774051801a030c01a804f07f21b2c36186d71976100416b871709a62162006c0350d961b0c2a0800d00a20b4c01a4051a1f21c5a006c0350a82030c006862700a245a4169804f0c4e187c35384c1085637746f28cdb09fa5212064c0ff0281005e0068016818700d42c18051806a189c00686cb0ea60f4400bc42b1bcd003602783f90c5e187c006801700a2161423e405180a2005c2a08cb5001a013c1fc862f0c3e275416d40378e2a27a438c4017802e162c02886cb0d861c6401b861f0d86159c68640378b261b0c36587190c4e45a401b4051801a013c1fc862f0c3e11f400686cb0c4e187c02885850b061d4c14f83d10186326c0a686a5019202720a6c051001a161414f87130342364a064c1a119a5014601a804f07f20034317861f0b0e11e201bc71500b605ac313861f0626445a01ac593002f1b2c2ce861f0b3e1b0c38a8719245a0b5c13a928f1ebe136c1e2801719e5007e1ae82c8801b013c1fc862f063615042a4800d0262007c01a803701e21624a9e4037806a0c6c2a08549001a1b0c3658cb505c24e042a3823b197603d401b8a8f037235e201ac6c30d960c6c2a0800d196a52f42cf85a12e4e189c2c285830ea60f4406190cd00b64edc5058351160e2c3cb5d8b08801b06d418d826904a60aaca4f829d0b3e1684b938d65292e01442a38549009e00d436586270d8645a42c8805b0fee55844cb824d29161c5c212814d143a09b46a7800d10ca1da406481f527cd003687f8807001909a60da831b009e0fe42c4836884a731fc12981b98a82013c1fc86270c3e45a439f80c30af2479413441b58b3e168418d97270a8e152436586270c3e1b0c2c285830ea60f4406181b51aca433402d87f7276e0d4468387db19ca02745868d35197a06e467c41b58d960c6c31387530186160c1e885850b3e1684b93861f0d863334866805b276e33541a883350d4a1c5c42c8517013a06d4586433586361b0c8668585199a1c4c19a43519a8215e465e43359b260afc36c859d0b465d24510431b8d96189c36191690e320c6c07890cf00b6445a18dc59308d61b2c313859d0b3e1b0c38a85950e32112416b8cce85b70b6c6428d33033e3402189d5ed0d565e32175c68512a90b8e15d944c85c3006c02f8130834334e466f819503423474ac08c9e85b71e2468b81a519050b5634d869e842f085c7e242c592da147a155c04f07f257f41b442a783363b1a152d1ab0a3249f2116cc81058a32248b6822c853f52dc69342999ffe344c7a94293a252106a142cf0903423ee2140c679176a1f6a13ec3a1077909ee8308e53034e3c1a13cc46b023d0996235812083473bec7d381a3205d098e3dd9020846b18947e941979e5e065c70742179f1a065c72f420f88fe582c1cb960e83cf036c0d6c489273505e60bc8f3282a7054c7d6415d82ba40d20d5d24722ed064e2fa8cd882f33b140d08e0882bb3d1c1ba8ff482b7521c8d5938128fe593a0a9cf01034239320a7d05b0a563d3209fc0fd001d04ce03788c0820f0594a7740c98b5217a2009cbff0025031e37785fb080d02f629385311e9502ce2718cc6815b433c008409d8ade15e46174097812e02740d281991c2502767b981971c7d025e7b18fa5033e3892008c05b2222004202dc0110636003c008805b020e025c06380ad019221440d79147090202745d68bbb12be2edc59f856f0c8211040898313017a0fba04ec851026602745bd8c750ade223204ec48122ee229c45587cf0fb2480442987652cee02cc320888f2bba20d48f3869504c202740fa8d5e816702cc5bb413398c62da459391450955032604b80c7228e0c9433e8703019204cc5d6856f203d04ce80f856f026503262cf870311be025c0639147064a1bcc39787030cfa167c06441338cde319c5b4917725fe229a056c00f0022016c0838097018e451c19286f318f62efc5bf827b015a31e443785d10fae1f5463991670f96194c3f685bb042d02b6007801100b6041c63d8b7f0c8209ec3328a33146228b406186f3090219f4175870311be04cc6b9901f1ade404c63584c12c1e131480d80ad29ae2a3caa68e3d201a1f5404e8389070e1f2c43595ff042e1534219820d1ee2407418485bc82671c0c33e80c30e5e0326260960f24da535c0eb81dd082e0d5c476913709d5025e96486fd2c26025c1e481d103b60774170813310a2584c0b986fd22ee229c42980c917762edc5d8887d0c7a17742ae96f5174612bc1ab40c990a2584c0b996d30ab215bc064413398f631cc63c8bbf2bee18f443a95a6820f003c02d8011020e04cc264815b0b6a302409f886c82670044007814f0022003c0bc8133061e06b2099c30f03cd041e02d80110636003c0a7800f020e04cc2af83252bc212040d5889d02ba1d945de896312ce2d040a983e302e607b4665819728963904a6b81e282bb0c94af09019113222743e7876502ba191c13d82ab25c208741f183810742065c21f415d913a1d9444c885324021f6419295e120322df43329559043a0f8c2ed80b30742332c5bc870306bd04ce19295e116d631a45d7864704f6087480c83a11eea04ccb5184f7189904ce44c889d0f9e1d94ade4107801e4b241da86fd2c26)) (q (ReplayFast.packedGroup 6 0x45c0c5400d80d62ffc2a48547053e2d845da90f704324a8c2a08583035e08c439883d903620044215800d06fa00e43858fcb182e4284805904316864254072815711ce0954a934035882600d201cc73100721bcc1e390628073341c50880390b5a1c5c9f9813303c615340c28d3c801b1c3415283a70752061428b83f500190a9638389b90b5a078a14fc06b0a9215042c1873115fe0a7c2c186ad0e264a8c15282531acd0d669ab85bc854b00442158d6684a7554412983e8853f140c436421980d64a8c2a485470a82160c398864d050206845b983d32095068632682310d5a08d457f87130e0e262c10c80a903420b2c164844506b20f02129c56f2aa106a632784ee82c315c42b68b0682b72c2414d8b1e82a70cbc4a4414f85522e8208fc56d126903f61c3825506f10366537966280d715a41b092a300d501b60d4829e80d7164c1b0931900da4afc380806b0e5a03642b2846509aa133c11e83c102b602f40ed825281b310ec2ef407594e2298ca0d970914d101ae9ef83cd01fa53fc8de81872ad220345b8816126b601aa036c06d02f20d82036c361254615642c98361023e01b425792bf1fe60e44531807500ca1cb4380847c80eb291c5218a450cbe1002036c18d0b260d8495f911100da13648de91b7083e0e8405e406d8b260d8408f8ff308d64c648b48153074232040368a450d024062036c59306c245a498c83a108d6054c640861d0e0244447f980d9257e0f9c03a806d047a1194ad7967f28e21c749498b4c817b115405e814e82f31c04b7f415381f633ea08fc59306c24c649518701257e1cb42b284d5099e11ac11e815b08fa054c08f415b82b60a9437780730c06234a0a9d2db294625fc0bc852902a511f64a994630286051438e882528e10d861b0847d156e016c23e8361156e174423e83610b262c8c0f784c1186215fc7e545d188fa0d84635447d8b26134c23e43e98af20fa226dd24b05ee0e7224acaaf2d1a2a5216ccaaf1546292416c8ac687cf0f9c8b1827688fb0d842c985590aca130423e8ab5154a2ae454c863f0dc649a48c3447d8ab2016c24a8b252aa2136a1f3c0ef24e10d861b083e7159a164c2ac899509822a821f3c59309a60d842c985590aca1304215847d047e5d8c1f3447d955e2b2c5008aa288030c2c50243e7ad762a5a1b0c59309a615941f380ad0ab20d8423e8b3887ef2ce420083f685ab05dc0be8b02801b003416a42a5801a0a92083c00d020d16be00685ae8583003416045cd801a20c22dec00d0ef116ee0068b0a8b6700345b645ad801a4ffa1acc00d06b10e76006839c8b5300344f245a3801a547a2d0c00d125d0c2600683088b3f00344a2459d801a557a2abc00d2d69155600696ae8aa700349fc454d801a237a044c00d01111276006849c85cf00341734545801a536a08bc00d022d150e00691228a6f00349fd4533801a4dca293c00d2671147e00694028a3300349f84517801a4f12283c00d2799024600680908a0b003489b4297801a0a5a27bc00d22f513be006912689d7003431c4497801a1b7223ec40108f9124631f96f487cf0c3c2c984d3099e135426085650ab2124405683772aa20f9a248c0ad0ab25544275849116362c445008b368923124442087630f4a226c24b44eb8de62a3c38c871d0e06353427a8d6689cb05dc2a944db83de3f2a203d33d1122429cae98a3f235e0724b06840689af138c2b792bb256e1b94370889114f22a9c43b86fd14a5132eb6b8aca898f15cc86e920a89773124b2d8ba089735894a0b42d9802e457c14d409ba4021f6411c91a701360b62258d7732d411266326879c892f505c9a1965c86c3016c1b08b3503de05dc3d7436180b6198424b8b1906c20fac2708cc1253e4adc30c87c90fba1fec0b9936915e6584c56e830d2b79125e0bb8cc0892b0c3c1058c4916425a8c8b595d287cf43cc1f384910ec6226c159863f25de307a248c1770aa111f659c845b82ee07bc2a881c7a5d2071a22bc00d0e5e4b249fc83d8889f05dc57a429f853e2b0a201c35f08062922224cacd156e2654550443f8c4a18b4352443792ca575a218c57d080110962b88c68883705dcb158c0c882f1aec4164415a6665c42203d1871531100e2be856f147d10062b88c6a87ef306463543eb8ade2c8a1f4c57d16110d861b08b0287cf2c6cb188b0487bb18b44ac83ae82e304b40b843d18dc24c8a1e2c1ef1e750a7e14f86168757198495c9416872f49842a9437782ee27021b8c8b115210cd619a8b2086d3003439788df24f90d7e2be857115710d468d181c881db00340768a14866b07bc2be946486372c1458d963116710c4e51e8a4714921b8cad242db9416342467f42d79a0606dc0dd8f2885a7273452142ab966a2c5cb188b00853f239c1548a6c850b28f452386bf148909a61428e5484a73c1c82e8fb31efe13bc828423f8cc219b454f423b961e2b9c4ae8b30841f0f6466b41f58982083a059c56f016506e632d84b8836b139c65b41a18642135a0a6c665229503fe3628506818719fc11f407785d2328a028c07300ed013e0198504806f03844a640358ada27fa000c1a70001005e2bd89ca801b005c006858907d600d400bc017009a01246794017801a005c02786cb0d8600da00bc589002d013e0068587002f0fac01a86c30d961c6436586c30e2a) (q (ReplayFast.packedGroup 6 0x23e14b92c7041e37a41ec815c80fb34b46f483d90c5501ee269858b00a7007401686010bfe152438692a309a6014ca908d0723aa094c10e4053a546433c00e802d0c0217fc2a48ad70a8214ec2ed84d3093247a434c805304a627144d689a9053e243a029c04d06c900762698287005a17fc300823100f601f4951808f003a275c2e083d90309007601685f9219e134c03d92a3011e007402f91e92a362a74029805b2bd9014e170804d008e10ac46a8053119d023e269859280fb4a8c01685f9117a276c436807b09a6164c33c89cf063a0b442ac85ff0c02176c24c864d219e08c4343841f011e004412980ed2bda445c9bb814702ca02f41e183c7052a155c104830308be0e84649883701aa01f471b8e4706ea383203ec07d013210cc25f8819102a48ec3bf853d00a602da04ccf1b03363e2a047c42b0892023c47f89d705b1023e20f808f019a275a047c0ed1cca423484a86311d7501ee01685f9117a15642ff84d30932193486782310a761524383870d0b0a167c8e78d9100f6003414081eb089101ee008837d04a60d6463e400da19e37e401685f90bb6134c24c8075011e003403d88e9119e23fc35d89b2811f2b34550895d158901ee47b88e911c2235446786e10635014e029885f09f6421a016c02d2db2134c311807b08f603cc32684750d4a19e404780ab278e0264108831f124232bc38e4211ab060ddc2a0840b0046545a055c0f305c5026626996d90c9a1a9433c862300f611ec079808f0de602643678475042202ac15f80232b060ddc2a0958a81331c5404c87168423023c26996d90c4601ec23d80f306ce09c4490858a811f5b64269862300f611ec326847500c6007404793c70422102a047c05f00c2018c691402dadb2134c311807b08f6193423a85950a9215042a3808f00c20074b048d230059023eb6c84d300f616542a4854716c2188c23d864d08ea1504079892104d64f1c2058023288d01ee047871d00f6017c0b5806a83d723fc066c8d52d76236a03dd6d9011e134c1bc83210e3a159432686a50cf2188c3d391dd0932433c3438593222e004411d8b6100f61c748728421299e11e401382bf057604c40668f9b25190336b2383d303d501ee211842b0e3a445c14e844d08de0bc413480cd03ae01ec835934f1ca90bc665282b9885641ca134c1b10e3a4a34b0983d31caa20fc9df8ea68477012c0268268811f151c2a4853b0aca1564269864d0d4a19e4b6c87a723ba1264867823b01e62d5c15c83a700b6094c1788b612ae20f7404742f1924a25844de8315142d0ae62c28bff006a0b84134805b04a61fdc4d2423b8b0a1e9c269849917fe151c2b2864d0d4a19e4b6c91dd219e4fcc11d803500c20074025805d05c2102c191802d05720df4134c8e90856305a11dc5850aca1564269864d0d4a19e4b6c87a723ba126486783a700b60bc413494f92616282c11d83f684d31e9c26991dd219e15642b283a700b6094c2c2837d18fa4b6c13443a7959a2a8455b93a328890df602d825312fd0de6b6c864d0d4a19e42c9977724dd0dde38e97770b290dc67d995c31efe46dc5a64315890202c420990ef1d6e2ffc758421580d6163a100d0df02fe1adc4fb41ab8dc25d3209dc7230dca0cbc1c1837106ee4af424d84930e6e1814303917703562294455813b0fbe491491f876527520d2c7ed959921b2095c100821509e64f0418a4377912e224444e9245214e1d949a6874f037643621b8c3830dca534c1ef860528aa1ff21b0c06b0b190d360e89612866b43043b084e92df10c6e2cc8773053501d686780748627120c87441af835e01b459b42ab8aca130422985f3095255f489486290c5a16ccb05428d85220a32152cae906162cda142ca73152a0ddc607421d9a561ab204dc677095101b62be8424806b003403585490a8e15040368035007e087439880110c7e15641428ab9155e1b8c26588991122214c8e196891546583403a86650616581c3e9809b0bb62a1456386f30e0619f44618717098a25aa142c2852b4a1b8c26b4285880e2a9210ec00d00d600d401f806d0a82160c29d92eb0c7e1cc42ac820b050a0c4c5928b1b09c21404156811d02462c4457a845715be0c3415283d904390a9619b872f052a59ec3428519086e34a2142c13d2b820f1455c403580da003403585410e6200d4115801104332b2c55596bb156900d697585410a76156410c9111257e0a1401a8b20850b04f47ad85710af630ba10cc219054a5aec1428aaa854b0cd455a429f89be24144bc88290c224a22142c8b3162d086659b8acb116631a20d7c57d0ade2c8201acb0d006a2cba036c00d00d61504398855900da4afc10c8011035d09568398fbb03763d4a036c00d00d615043988559043200440d7870122221d6c01f8a9f00ea01b4bae8a90835f06bc1b88aca843305e4006806b25d61504398855904320f548398fbb1ea606ec1898285166d0866006806b0a8209542ac820b00d60f542a092eb0e62086418d425587aa4bac39882ab0433063467f41af84161252006c00d09161d442f8870300d6160c2a385490f3a1ab4327834d176a5ac4121957d1a31023e1eb83c32091003603585490a8e150414f8b61001a16d4436400d80d615242a3829f16c22ed410c8731001a06bc5b8931d011e540c1d741afa546061612990728073) (ReplayFast.packedGroup 6 0x74c74f860f0102122469f80b480b3002ca258f4280af002c7a1805728963bea02bc03d205e015c9cc8f7500b2002c6bd8f4280b300f429d858e80af14ec01e858f00163d0c01e902f09f21e5c3fc8d7b1eea067401e80ab205d00f601e902d00163d0c0b18143007a40b42c285832056002c7a194c91df6015c74f95010a163e9c072807b02a207e43dc880920620164041848108564f7ca59405980163d0c01e902d0b0a160c81594c91df6015c74f95010a163e9c072807b02a207e43da923700b1020e23794fd2045015e7d3903100163d0c0b180572a063dd202bc151032a2632029c00b26ee3d0a01ec00b1e86012429d806b02be542c01e800b1e86012429d806b0b0e014c7ba8e41205640c40058f4302be015c74f80eb03a607fa02bc1c32a19014e0058f43009214ec0358587205610cc6c185451d3e3dd481881c3091235c201ec00b1e86012429d806b0b0e40ac21990311b0600f42a28e9f0912014c7ba81c31ae1014e0888087039a062a01ec00b1e86012429d806b02be00f40e9930b22c615aa01ec00b1e86012429d806b1d3e00f46bd856a807b002c7a180490a7601ac818858720561224219930b0e6a06c46b88f748017015c01e800b2056160c029400b80a6002c02b803d1b06143c818853120524ef42cf843d004e53b2005c0571f4e039401e8559029601ec6c08d7d1df604040418e41103607e489d87b50f7248dc3c788071012049426f832f2e421bac3b88873104254dc74f804700d614ec27f842d145e545405284bd097e002c32083ff2ca1020e77d810100ae3e9c072803d0ab201ec6c08d7d014240b48188083059e51740ca87b30a6244ec3bf852d20520cbc375843d0ee2208427f8a2f049a0e14808816f15ae023a041cd831eea020c29b81dd2041020e02b803d20623dd429681011f4e03942ac814b00f636046be8e9f091202dc0fc913b0eee1ecc3da80830efe21243c780b9024a0cbcb9086eb0f16228c3b191af126e160205bc057007a40c42989029087a04dc6c19019016e07a41d28473232a14ca05bc00f0319028602b84af0a76164a047c1ad1d3d015e06980a100ae162a042c02307e254f202bc0b71df6059481780571eea0414050902b1b0640c40e0854b011e39040788531205210f44d380cd010a40bc7ba854b1d3e183c3c280bd815a07fa042c43d225a269c04294d72a7a196c28980bc819b03c48158d830902122474f80850a6e535ca5981d7051634dc89f903d2a7902de81880b70a6240a205bd02f00ae3dd408280a1016e13e481690310382152c0478e4101e205b408e8a0d09da360c4d38471017b0fb4a338443083a4ab429990af0bde53b438b88c30186081a05bd02f0292015c7ba8105033a049c3cb87f90157158c81840578156408c02b90310a624ab4814405781a602840559023016e3bec02b858a816f034c81780a1019a3a7c05e80ab2046360c0a48101016e3904230847109525da431684390b6503360e7818d20320e8481040bd8156408c0508d8309da567c77d80d3205e13e48168443017a073c2d1954108a611dc2f940bda06214c481480ab204613b4acf8efb01a640bc27c902d088602841f6953b2a0902ae1fc80ab017a5c6c2c28a0c817b02ac77d80a12056360c05e80cd0b463904000902f01a7161402940cd814240ac05e842d1d3e183c25b8819102a20143bf83fd001602d40e29030817b1204aa08e9f091240c205bc1a726be54e2055d0312b3e13b4050902b085a026474f860f038a122449440a18b12014a04cc10b039e4dba01ecfa700f6163c2c8803d0131026e1f6952a81333dd40828fa7011640bc818854b01323904002807f19d502668178f752062152c09b8d832ac2130404c8b21007e094a04cc1e503c652cc17982f70a0d023e102819f00fe4eec05040699eea00f60348099007a3bec2a09614807b07b42c89031011e00f4810408f82a202642238069011e022c03d8a271e860494298878f20521ed402681f901a62a3a047c08f204102660f6858e811f0d0c818803d80d200f47a1911b0116360c09994af0a5214c4816902902de1c4c388870b2a1e1f8408b94eb023228342df8ced004600a42258aa680d3023c03481ed0686434413e8c9119d1023e03481ed21a24b6c03481ed21a20e848088157011601ec0ee81db1d3e3d0c818849f0f661ed43c781251df6023c95f93df03b63d0c1d083751fda4fa4125408f8efe0f4c16888fb191a3902045c1ed034640bc0cc8f752032022c0d28e4100d20e84646407b80f63d0c0dd903080f706c481881bd036e3a7c7ba902102224a4404681ed049e0622029d02d0a5240c2016c0872a7e4b240c8401d8c8e24d2008cb1302762f4a006c0532546007401685ff0c0217e42ed84d30932433c1188011011e14ec2a485410e0e1c34389808900f624844eb8d070152273c33c800d2c1611140d0854d0449023e269808900f6275c2c9407b91d2233c4e688fe80a700b426980530e0e164c118801d005a4a8c02980890e12134c24c90cf00f5022632684530cee475404482c1288d01ee9bb80f109a601eca9f808e80f7094c696807c80a74a8c00e84d30c9a08c403d84630a6e026c1298053031a155c03ec3d920e5014e02984d300f64a8c118859326ee0074078853708c6026c129802d0932433c881816b00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2a940568b1324f606ce9518c48835b312c0778aa5015a0042077c74918961cbc37e8c4501de1b843218b13035a2e842a98c230afe4c8a0d6d2c90e9203bc16883d881df0ed437e8c45189a1bcc92180ef1895069e58987310022069c5fd81ad06662d7c1138aa52906311a0d3c0110de62c4c39786fd052a2d7c0d991772d66229435986b5248a48240dc8c472e6604f48f885390b8a104c4c481a6837319fcb02823323e106ce32e86610cce3124623887b0bda150c2e941ad989632e405c8661034f308c2da8c4881df126c44890a7125a2fec1da9135235e2e82048c62d0c4a03bc04841a58b0a00d2047c08f0806069c52381a51122429c047874f1491069e2b481a7146a5bf451c808f1492322cadd8a44834f196485941a5834a023c52481ad146a4af49c98a3d239249740d38a3b0bb60b4a0d6c1ad14724f440068a44835b06b48648a3d0ab628fa0d6c877259a06b451a8a4121924cf451e41ada5fa28e20d3c6e125822902025c04b0a4d069624d8a4083470c2c005408fa546291434390cf148e4afc52181791fe601d43e9830b011e28e40058a410dfa0c9200cc01906c1068600c821483370064146406b803201aa01ac0190069066600c823c832f0064292419580320b120c9c0190325062e00c81b8831300644eb418580322a3a0b7c01905c9058e00c8982828f00644f441418032325a088c0190a05034e00c9520819b006427a40bd80321bfa04bc019133501e600c899080c70064a6a40618032260202fc0191241017600c897c80a700644bd404d8032220a025c01912e9011e00c896c80570064015401b80f20066023804d00321294029804b0036243a025c019009a011c1b24019a19e006c0298925012e012c02f806100ba018c00c892712261ccc260890e812f014c0a340198e0a014c00d8925003253fc92f814080970034029891d0096288c00c95e50b12161c4f6855f01a501261328486803300643fb801b815a012a00cc04b00be017405e804b009a012400c846b0b06085c0888fbf0a52065a00cc019019a014c025801b121a2494489814702fa3e4200dc0470092078a00cc0470092058c0f1805f003600640b7856702610066029800d123a012c02e801900c21d1c880832b12060c3404b41638e560334025805f003604bc0568163077a05bc44382b7223a141a0b7c2790095058e02587c708d60b0a066c0470092078c2578053001a017c02e801b00c2058c097890b019a05bc9bf832a82df4dfc0b740cd80a6003448e805f00ba0184031892527a218fc372889910a65a7448380cd2b46249a0b7c053001a2474025805d00324404481830d11d9058e023804903c6014c006891d00ba0184b09890306560c34005405382c6006400d81b10316014a0b1c05f00ba54a20a3c04b0abe244a0a0c04b1236243c4838399122504ee1e6800e823318f49c64111809a0124084d09b2ebe4232076d199287103361e580cc81ab3fe41ba903681a701340248cdc819b1abc17d855480a701240238a0a8097012c86788f68097017c02e801b0032011c024806100a623fc00688ef009622d406681ff2c4e228c3b093d1118a034c5098189259222ec195830d1e81034e029804b07aa012c3fb800d11de033402988ff009622d4b1388a30ec24f44462805d00be07fc023804900c2584c45d832b061a274a066c04b116a014c47f857711b5012e02988ff11b615bc006805311de23fc0258075061603340b988db0cc218fc02680472c4e229c451885323321a54a1c84af08a21294467404b819a05cc06988c711b60034477805311fe012c26888cf08a202ca066c0d3019a231a069c00d11de014c47f917911461d849e888c50cc232e449686571176238486488d4819b0034477805311fe45e4451876127a22314b09967900af0c9405a800a80a7014c95188ee80a71c0402f804b0036006402380492222015c46380cd1176014c45f8683057a1d6caf6818905b622d2029c68700ba0184168830b00a5015e88888cf0e02011c1a8822b116a02c402b40cd87221c8c398805d009a012c00c80470092018414e827f0c8e44041e180cd0e0a23a42cc80d301aa23bc195830d1c763cfc74b8fe9202a171450386912f1221a443986b5091a4304a00839a81ab033402f805d01aa07fc07691bc81ab0e4402f805d00c2018c06a88b501da23e40f040ed819a1c1447483cf0f2201d206ac73107220a741e1804700922d32069c0cd0e0a23a43349111119d033602688ff1972199c33088e90ea223ba05cc66d197102de1838a5a816b0c2c03a40a588a60292055d42d07be1ad43be87fc814b196c27540a184fe34bc1ca408fab4e57cc42e408b97fe4f8c38a407b88a205fc1008891112a5d343fa86b3196101a6192800a80b33d340d98fb080af013475980491cfa14c475d40538652002a01ec2030b9d002e01e80531f4e002c7a181511df604240a38140807b00f40298fa700d2023c0298fa700f600f4045903100ae020c02c8e9e811f014c7d3807b007a022c818902f0a9628fa041c0d719ce127a02bc03d205e40c42a580531f4e022c03d8a3f00ae01660058f4303be408202bc48100ae40b4818800b1e863a7c24797452051014e02b902d20621624815800b1e8600f48178d7b1eea152c02c8efb033a040c0418052810f15f45ef40838362) (ReplayFast.packedGroup 6 0x512c240906301ae07647528489091e416482b80490876107c95f842a81af06c40ea8fb328963c1c0a884811efe28dc08180e301ae07e489d87b30f3208047838f7f0206075451b906320c213f42a59051030601fc2348e5281c70754240906320b2164c242820681af36ac07180dd01ae40647298ea52966117423682e6841306840ead37703aa412a103d74520ad081612c903684073484a5e8a368403160c03540e59b56039407180d720b2406475294d70cb6117415a849d05ce52ca0f9c27520ca10d40f8c58920b107ae19d836683d309bc2db95650f29078e02d842a83c306dc04741dda8c24af20b7c16f0516196c68f82c70152088400d41cd8de21c043d08355028e01ac93592bf263228242c3808b06c90726288813d0af6104c20b41238b06048a04fc5dd0a1101a652a8ab9002f262400b8069061a19848bb95a30b96027c45388a50d6a09841c483e30f9e214c92294290b6201548fb4069853a07240344159aa4e05640a591de8393433c0e48295002e023c1e4829d156e0ebc0b980b308a2583455041c9a2f2228c860921d0367433c549419d853a01a200bc09f002e1afc0ce4017a19e56ec54186f30cc25d4c45190c1243a2a4c4c485db061a0f7c1c08017157e177456287030e36153429d84dd12f1005e3309753114a48242be90cf0366137c35f813d0a7210348d086612ea6228c860921d114a482445387d915262b1400b8fa1154201d40a6c653029906ce4c490cf0bb6067492e8aac833b1984ba988a70f9e2624320830d0afa044c21a95a307c60f7c2d886b30d6a07c40f982612ea62294922897928521dba04fc6612e8501560729680801307042a5819d020601fc070818327725472003c04104b20d1c003812500aa1e4c004809e802b005456041a98856583420140fb80d603ec2ca417f841a44120a7c2e92c05048e2c3806a802b2ae4006801480774e04a528592802b053c0bf81a9219e00ec00a81b302462a540f083c105b906ce0a790cf12622b34bbc80ad167205dcb2e81cd0f3d048e498863d09c24f4444c889b10a61e8c0d980ad02460b7c2808ae9054a14ecb4e800b27ca12bcbda41b38fa6072201dc93118f62b2c3219313015a226c0d98b36802b433c0d4817f029e138401d8c1f184218f42ad81e103ba196c54a812326261dec00a889b07f211443d18bf9098212c20eecc210ab6138439381dd16a5078654a80ad050900ee0d4814f09c200ec2ad832f117100ee01d81a91886053c4988acd015a2ce4b32936b107500ee0d4814f03c20cbc397855316fe1384393803b159907860d481e1029d07760ee931a83c3156c0a6863b09c21c9c98981dd89e2225a0dcc0ad14bd06a60dc817f178e1cbc5f585a5029e26648678bed0ab6077457a8a85035207842a9839717a107865f68b490ae2481a0eec0ad150906e65f5814f170a2a14056855d15ea433c25c8bec82ff053c0bf81dd015a05f457a833103721f741c196f283bb053c2d289990b2e2a1456583310c7a433c56689310e76251c44b417f872206c40c6817f219e0f047bf41b9a386437c9a081b8829f053c5ea90cf18ae2abc321855f262605dc0edc891039b470c2a8414f829e2c6a0dcc4e10aba5a520d9c7a305bd06b62b8973a835302b422741a78556094a0a7c0ad155d053622985a0810f15bc0438aee81df21043d8967c818305dc2af855080d31a1c186806881431a140604061880a023a008c0ef189a003462490cf189605340088bfb0666003462490cf189603bc626806116be0efc18680a10de6356c2ac8701007e07b4005871924521652077c01117f60f848678c4b001a312431f801117f61fac5d0874909363114552805b034d01860778c4b00c21d0a077c00d01de312431f801117f6053c62687eb17420a2c330892d12de56fc6228bd310e250520a7c0ef189205369358ba10cca18fc0088bfb06160cd4ad487d510e62f4c0a686910466176c9849633188a56c462340ef989200445fd8b5f061a32fc6268069061a00445fd86830eb20f3c80c8b1305da356c0f6837080c3018462680ef0ad2312a077c559002222c45fd406180c2433c62540618ab200445fd89c713924a8c935814f1891004655281b300c2565c0d68ba1002201843258c49061601a2030c061035a00340de406183660044b09836d04361bf462292c9189606b424d889d0eca03bc6268701079a15345898061097619d40d440ef81de06ce0d98c4b00221d120d9c1b9189a06b45d08bd30fa606ca0dcc1ad17422f4c0568b1303de0e0c64c4011954a06e462681ad17420734056800d00223124625830b077201a20e6c1b9189a06b45d083b7076a312cb5c8b5e83732a948888c2304562c4c0d68ba103722f4c1da8b5f23a64d2c3ec87ac837b036403441b9835a2e848e99355248a1eaa0d6c1ad1fe631320d6caa5035a02b458941ad954a06e4624941f035a2d7a0dcc1bd03622a940e6801118960ee45af8bd307060cbc0f781b914c21ffc3fd857f0fbe429c611875523521324622943f188d07360de81b1076e0ed46258b5f034e191c62286e12e664c8a0dec1b10e922a940de8337259e05cc0f787ae837b06c4008864b189506e65e980ad0706566458941ada19e312c0d68c4d03724b2437e800d079a0f2c6228aa51626126c8dc84ba837306b46268c4b17a6)) (q (ReplayFast.packedGroup 6 0x10c41f58b3881bb583ca9d93f281b7094c056842a81af035c2be857116d5035e56f856f15a9035606a800d14b5035606a8a5f01ae444452840d781aa297c01f84810399035606a925d0bb647249608a51139a296206ad0cf14ba033c370800d2b46296a05ec5dd07dd02ee20490c7043e14749d0812d02c502e655a801714a902d627192b711221ce4302860b253d011e3798d850cb61bcc96280470522066c0958194808f196c96282c70596088405380a9008e02f202ad177114a4914a1488ab0eca229c4298c8f0d2a0f8c22080fd02ae0152055d0cf015629e405b8a75016a29dc53d8021150a2a0c05c8a65149a224424d80ba815729ec06a855b0155035653d8021150a02d42638a76816f02ac0108a8514f602d453b8573001a2a0431f8733126a156453c85410de202dc36786db238e279c1b4816707f21024b3a8a7d1116176c37087ee816f29ec0068a8100422a1405a8a770ae618fc49a8a790e6202dc03a829508a25b3c05988a302e61d841d883c7035602ee0c58a7c816f29ec05a8a7700422a148678a8301761ccc05b40bba19e2a0c53d855b14f2008454280b514ee222c45388a310a61d840068a812ab2176c92e81ab14f902de0068a80816b0084542800d150202d453a80b71506005c67e8a4c816f00345408021150a198453d863f016e15bc95a40b78dc61b8453c91c914f902d60068a8114f600845429179114643043b090cf150618fc3f5934700ea019eb06808e804302dc0068a81222202d40478a770af649cc541863f004229e449a8a7a804300345409111016e49cc541870114ee02d4047803f0f420d540da8a7b0702176c48a806714fe29d433d80911fe60d440108826816f00345409111016a023c53b857b0ad215945418a79140229ea05ac0b5222229da05ad3df257e01d453f975d045629d2055d0cf1505026e7db8f350a563ed204cc701051102462ec95b30ba9022637c923d2355021e192800b010b01d405a80b681071b1c688407b9416023a03cc749010d019e2ba807a80930c2c055403d8c6a024201bc5fb0e3900b61f680848037006c056910f0a6d002620d80088037006c022402389420e74048849c803741c46a980eb02ca0912004c2d51645001e07581d32f2d001609981fe8003035c6b180d71e9e00147838101029236a46d280011f6603740038009003644ec0fc87b50f1e049426f86eb065e0e1488690370fba1c4c1a4825b20c9006e011801b20ad008e83180d70a623d3a00dc005000228dc0908009087a006c37a80f300f208147ef401b8012002c128825f04ae3fe4832803d1fbd00260008fb301ba035c7a780051e0e0524018804100123a94011804920b2006c83184892bfd008e00380011f66037406b8f4f000a3c1c080814900620104a93801b20b2160c83190610a62533482b87d120a1002600380011f66037406b8f4f000a3c1c0808009003641642c1906320c2533482885310136415a00dc427086a415c06a90648013001c0008fb301ba035c7a780051e0e052401880412a4e02b40334007805a000606b8f4f000a3c1c0a48031008236ac0b685890b0a4164831906100125aac0e080eb1efe412c35085a32a8202ec17a8e5304f612040058ff901c2000412895ff20a2109c21a905720ca486488990371fbe0a8400340098b0a002400d808f20c6035c7a7878d0f3241840118f7f0a961ae475281d72095006e05680828013035c7a780051e0e04040a48099006e0264056816d013207f40028f070b0a418427e90510886006c12684ed20c6162482c80d71e9e05240188041024a00240e78ea501b61224a8685311ca6415ca9f9467044657fc0f98cc280130014783858520c213f482884ed20c6162482c80d71e9e36ac7bf854b0012394c298905728ce0fb43a2847108c22adc0448293257e50fc498850d1569022655b8089156a444428689308133023c041c58502da0014881827a80cf00146d580e2806f02b4093402d9f66035c7a781bb20c5008e0e8904a800b00b482e800503e2001401b858500ce3a9406d80231efe035c7a7803720c2418c2a5884b09121d243c280ad034e0392033c037000a1614830906300463dfc2a580d71e9e07040828dab01ca13b42899051085a210c0cf80ad0a6e394a01bd05d005b035c6b04023804612bc2c58005005a205c72990632b3e035c7a7851320a210b401b80991d4900b6011906302160014acf9719095e035c7a781d1039e162c752851320a210b401b802d1ca5008e00285652b3d00167d981a101ae3d3c83181bb02960394287859102620014013810b2a5654147bf8d211d4a12040414005a0c6068407281310a1e145429f8169025e001418c9504800b164483080d71e9e3ecc83181bb0296008c07a8e5319c2001404787b52cb248dc7bf953703223a9489a806681eb008c2c886f701ea440418c816f0026019c95f81e3034d04c683180d704e63d3a072c16901ae3d3c6d581310b3e009c13987032e4d035606b8f4f0e26446406a40d78412035c0ea8fb320c603940c192eb28962d8c7838f7f02a2020c75281df2095060e0ea8fb320c606c40db93d91efd03960ea8b630405038e29b812081bb03740728e5281af12040ea906301ae068489c80e3004e4164a82848520ad038ea2581d50092035c7d9906327b207847bf40d783aa) (q (ReplayFast.packedGroup 6 0x5c5278a8b2d762a240c5849b151900de05c8a8705fa017401b8a9526321c0495192bf03ae022c5488365007e065a01bc05d03f607f40838105023600dc0648547004e017c0c28248819302e4543866d05fa45dc453920110a60324953861701a200340878a91151a08bc08c40d181722a1c38e85db0535032605c8a8703320614381871d1aba185a01bc05d0366041408380b9150e19b40fd81fd0ab206948bb88a30ec24b345468115021e00dc0c4405d811e02e454395332bd6017454a857f0191017617e870124d64a8c02e807503462a4205cd111152a02e4047857d01930f5483940b9a2222a540d98107019202e426081fb0b1604442ac820b1521032605c84c1003102e68888a950366150421440878e020d42040ca55040a156c06a405183fa02b4068805102ba087cb3c8087033e132415c40518102014406d838320750206056816b01a20e440d890731f0a02e42c381f520da074c754808103ce1e043cd80c9030102e67c290710a96081c55c800d156a02e4286805101b507d62c28f530a5241ba0f5d75b2e2107260e48b208147023c54f8ac3014601d20afc15f26ea01aa0e4cbab185e028c630419f846a0c9c21f41658abe2b8a0aec141000104d655c813524ba47242ed8aa32e2220f4900829b25822b1a09ac5651572077c31f8ac10dc24b3444c88910f7e470c09381350b56196c1fc91e52e222a8a09acac1024e159452f830d0269049e56081270bba2b1a09aca5f03be4b3444c86e12756184c0ab41278bb603d2086cac10177150405d40f1876a02aa053c1df14362aba051c2390cd60722038c0f727c901be197966e80772ae402d802d805a068459281ef005a067c01a8541002259cc7e4402d801a31a401d805b00de00b45b5406f833e2c9493d8bdf0a82062c2b28c5f09362274037876502b901be378819f0d9a1c0c632859b0a3500ee02d8b2500762dac0cf80112ce64cf400088971122491486f93552d262f7c1da8c0e80a30d34964403b801a00b614e8c69061a002caf780ad1571009e2a0802d01d603dc07880f900de01c40b2959f03fa16149f694a5004e0094086805100761c043819385048e0f5409380e4807729ac01d4051861244cc1b180510e0e145c1b486210c6a0b240514051ab1611fa016c165049e16242c285410a8e017cacf8051026a33bc89993ed2ae6061408a80a7004e07acb048213049a12b401695330e0e10ac0fa81b1212a3e4c59e83651ae23aea028c54100be151c2c2858902ca44cc9f694a5004e0434184847f14d6014428b958a837f3e4c7ad81bf1d7507d611b81d7296606a4839402d887a00b40fa8418849f02b48a6424d8e5a1c042e6424b9e5e07147434245852a4b2a0cbc719032e1c52121c333034d016616b80591ef908f600b820484771c8c98840e1a19e0382118d0cf1cd500268678008844b433c16a4223a19e0eb2110d0cf1261087e86783ae843b433cb0d421ba19e248a10bd0cf123d085686788f08423433c5d6420fa19e2c3a104d0cf15cd081e8678ab6840b433c52e4203a19e2ab2100d0cf158907e68678ac883e7433c47a41f1a19e2c8a0f1d0cf163107868678b3883bf433c56641d9a19e2c0a0ead0cf166107468678b34839f433c5ce41cda19e30fa0ddd0cf177506de8678c7a834f433c60e419fa19e31aa0cdd0cf18cd06568678af28323433c56e4183a19e2caa0bad0cf157d05a606f924c82cf0cfc0154163a19e2e5c2af8b9c82bf492c9ba859482bb1bcc38c83812b3100ee01d93ed0de61412083d0cf020d0416867810482af214c6a4964a82a3200c3a740238046136a0a5c2d10339050686783c6819b0334914926680af1a1c02b41138af2044a099c3b5000104c62af817724a61542097c33309c622240d684e3054504b63218abc803f18b430e801f059504ae3798353092d035606a8a52824f411c1418e4a824b04946038175163904960bb817d15f9016e867805a8063052401841218e16125a087d30902824b5a083c3c3000104161e080008063010401886d081cb0be40724003885e000a080d723011d03f62af808e81eb1c0c48840dd82d603d206dc0ad015502260af8e0f02da397c2948e6480fb1db49c394b905da193c2ce4029815a07fcaf5953300c603d4014870100fa35a43a9407d89861c7437792a3257e5e2a014c0ad03fe03e407595eb2a6603d4af6810100525c64a34812f235604340879133004e009403e85a7020e1c0ca768247011232741ec82eb04a60422044c567011101f601280ad259e0f540ae82432286091c17f87030c6a125a014c00101ea040438e80ad2bda57aca9981ff00c603ac07c8029219e036c377807d07820f1c14780f901d634b4bc5911506de1dd206dc1430e321c0c38e80dd27c60422014c5a7020202b40ff80f901d657aca99806301ea57b4082871d02421bb439e80db0e3254ec26684a50e0653b4bc583bb00524654b3f884719fa03f2090c0f5020202b438e81ff01f203ac1e3814304a6129488c80a107b20a62082c101015a07fc07c858a820302b40ff80f901d657aca9980632bda16142a091ab219e041413d8ce9020104162c2827b219e02b42a085852bd6169c1e0800d20e604041d19357035e145c22c41019356094ca9d847e81fb0f5c4dd40f5815a0012079c16b0fc10396131807481c3) (ReplayFast.packedGroup 6 0x161401b8029009e0312014c05b0129007e00080412632007c0148037079a54ca014c03302da00dc1da838e803f4c64396803302da00a409d86f306a6440c090801f28ad00ce01980f306ba0002019c5890e26151c38580330b0a05b4027815d0716153403180ff08fd013e01b800f02f20f52019c033008303dc138805e8067021416880270b1202a47f08f0b0016095c019906d01ce36d41c087110e161c4c2d787c120ea3d4c21a8041029200c49cb804f0f8a0d1442a40a9810a4c640b6805b2bd654cc4b4810700c635a48b74085a632009c2c2816d010a016caf5953300c60312042d7770016003404240a780ee078204fc01b0321011e88880988027027c00981e104620264023818324ba4b042ed89cd03a9011e8c388a32332229c9008541011e1bcc2b2863d2b26075438180470bb61c6c0f8838109c611446ac882e808f461c4538853011e198c8c78c8f03220c1402381f1076a114411280b2813f004c0f08099032a461c4539201013e07544e695930bb649740c1409fa30e229439292c1030607c427184f08027004c04c809f28b2023c8c388a323325c8c24d8b1c813f4b040098099230e229c45192012332027c92e85db0202056a04fc0130132461c45187612332126c04797231639004e04c809f165a4b0404c8b2504a61bec2b28b330026104c07e9088813f1b8431f8b250602023a04dd369011d026604c8af7041e00345868061161102660068b0d041e0264575809f16223fcc099819d0135027e0068b0d011e083c31f917911461d841598b0881330034586820f0fa64f4457088911fe6429c8bc8b1080f700dcb3c814300f501de951926b043a07c495181d1007e0684888820f257e0754209856d00ee060c04c86ef0bf64f8c261804d204d01de2b684512b2602fc04f403b803600ec98c83cd020d00ee0dc801b80ee006c01d8a5f013615dc961803b01a901de01d8a548037006c01d8077013502467ac909d03823e4203bc077006e294c380808722b629442ba80b1127a19c4917860d0c7618fc2578c1b14b60c14468403b813600ec03b81770abe006c39681ef01224c6400081070742050499387011f221bccaf585a922b616142ef81610211024603b81770abe076cb51403b8122026c06b80a708b600ea053d34907561d8c8e0800d16cd024604d85610abe004401695d3114e228c90087610936024406740a18abe020200dc5652632026c03b84ed0f42518c00080d525b6157c00d869c8137029c569809b0936033c92e92c12392176c56c8ad105364944054409b81362b7c44891c3014202a604d8adf020201da053c09b15be01dc9518adb0c7e047c050d11115a1026e047830f15a9022e1d0800080ef01dc52a8ad503de041c52a808b10021ff4900876109365a8c06780110123472492e92c116aa176c14d8b6481170f8c9518ff301b101de380875b254606f202ec63f0c7a05d202ac56f016900de021800d03f201540ef91791146430401b805d20ce01d202ec043006e003402a810503f2077c0839179114e229490492010de6017403b817501161a3cac982010e064a9c3798719071a0a2c0cc8317015205bc1ae87748117154cb0683d51b6901de0639309044e176c10089cd0b921a3c11980a10aa61b240cc405d866600340fc86610a76150410184df12f21af404786e72c1a05d434782270af21e1c1004055808600dc888868f24d64afc03a975d0401012609789df0359010e021804900aa003456540558086012401b8107020a000405385410316159456081271a8650da024c001020a1bcc02e8481006e1cb4380800d00aa1e841aa85410b5e04ac27395b300922ad42b68108809301243d04055801a1c0408286f3006e015401f871900930e0402480c880ab00dc50d8aaa808700dc006804312de02aa021c107006e010c02a892d21922af202ac043006e2aac37196dc808701743368481020e45e445388a324021d8424d865700862a9c11393091552176c64a85c68087150401b917911461d8402e866d0c7e4ebc86088950726126c4529245114e214c9be8559020e062c0da804311ba56d42b9808f00aa062c31f80370fd601d433693af0a821864379848113ba2aec38180c30cfe02441198d4b06fe0e041ed81370e36176cad985f5092206242578171013601dc054819280cf18fc096405d806e041c006805d01160cccb6e892d12de1b8c9d880ab00ea02e40338010817300dc8648ab100cf56d4033408b953e1434ad1892d01561b8c54d90c9152d0176006810700ba15640459111159644442ac9673155e062c09397611a862b02045c00d153e2a8c01f87010002349437984c3028e1c5202ec037001a017454f88c9119a2a8c15480b92a9645a202ec05d006e003408391111596505c44890df25de022c56086e12e1200ea05cc00d006e017405c8a9f119a2a8c15480c9a4d601d205cc037020e444447e8acb0552505c32f807511322244145920121be4bbc0458ac10bba46345038233060a5b94142408b82e644441428655022a444408285b92612062401a87cd0342378c28f946a80bb003401b8701159604d405340438ec21b5424d80ab21922ac201bc00d00ba2a5438081b3006e02e454382fd1522198c01f87150032135426785db095e066402180aa80bb02e454381b3230e228c3b0800d1522)))) (q (q (ReplayFast.packedGroup 6 0x4749fb80c30a8214841cf822c8087029c8bc8013032a0e0c19788a50fbe5bcc0474025814e45e44529245032a4d34451872510fe229c90085dd0a5e1c82009c077014e45e44538853007e060c004872f0de60cdc0288295004a004c34280430e060754a2880a5013d010e03b80130902023c053917911561d944529209114e214c330821b042e125c26e80e10aa60644186883523ee14d40a885e70bca02ba012c0a722f2229c42987bf007e060c31e800903c6009403881d50086176c41a806c80e318f4a2885dd00db027c0bf8986808700940288009066e1bcc053803f0e5e1c0c33f80432c06584c0c8912f0b960e041b5871b0a0a55aa028c00900ee0f6410492c902960642021c72f0e061bcc08b8337092e19fc2a7960307e60904015809325b60002012c009066e1bcc03b80a7007e060c31e8305004a0fbc0ea85db0e0601449648043052a4a041ac83b280a30f64177814e807f029c0069179007e0644186864107de176c451919900a2026492e81e303e20fec0474051814e00348bc88a70fb200fc0c8805103aa12ac104814d001101460068077007e0644053866122f2229c42991f7061a19041f785db0fb21c9402889d911860f641048043013247fc6b7831280a3170c053800d22f222ac3b288a5248a00fc0c8830d0b4a08cc8c08191014e19848bc88a710a647dc4558765061a19041f7821b042e005c2e583e3070e07dc3b5403f80121bf40ca8383011e00fc3ef93690316078a01fc0a70ffe22941ef917722f246a4182866d03aa026401f8050801300340ec80a711c6002401b40298d0e00a2013c687004d019e34380cc803b1a1caf7400d801a0072031d5950039016e34395f880a31aa400e404f8d0e0872026d5ab003901268e7801c80871a1c19240418d0e428a01fc4c9003900ce19e816680533fcc0199111005201d400e803f008208ac0248d310085012631f82ad0131010e01480c100e90106014801d045600040de8ae3076a49ec5c0403f8052084401481cf00ea1d2411580a70aea07bc2728177038d00ce88880290e9208ac98c8ff3010e058c0198165014d00ce00e80330422000493d81bd0742584c5c0403382ee11442ba80ef287100a6168801d007e0c2c005802780e203ec9f240258c7a02f2010c13f00b50076013801d008600cc0108028803b00740198029004e00940268acb1122470c0604025804a00cc2b88028804b00cc0d8802900024c6496d8ff322224afc05181771f25007601980290aee009c00e8041004a2af403383d0808300cc01485770082009a00ec033005215dc00e8027155601062af93008067012405680331596010454f80492c1a009c00e8aab00ea013c8d7403380660126020809922220122020c051011e009c028801d162e00a42af8d95166e5c8c41e87632402226c96683551652176c2f7804080a300cc014801d004e01445558d9518a901462408029004e016c565823f1102013e45180250ec2126c55e404d804e126c00e8c55004a31c2020c29b165d00a60148b210082302c11580291642016c55a4041872200a4590800f156900a60208c69004e00a4ae94041803a00442a081b10f4244441c08c2f0082302c7f98bab02be209a020c01d00221e841c0813d06660dec3f290c12d262ad2014c8a30ec2007400880270936009462d401d803a13b40138219004e158400e8041005206c437181af264a181446b401d809a00dc00e80272c62302a026c029003a06c48888ff3257e072200ec029003a00860bb80270ae203bc060401d809a00a40d884ed004e00dc0108701222215c42a68a9f26ae0074b09801a809b00a4013857102a5010601484ed004e31a40208beb04320b7c9ac80c08083009c0148c6900da13b410c80270ab606c43718177240e04c4879801b0c1a334442786fd183d00a6020808f0052012401396312222026402692bf165d01365808ff315ca08e40f58b208093023c0138b37061e2c82020c02709da00cc02d821880674c641e6804e805359840134025804a10242b28862804b472401490c724ba09bc019809d031608a401292830f42577a019c18b24ba4b042ed802700662d9c5ba8b5901421052019c0330052497496085db004e01045ed8be3179a10542af80b68083009c32390c724ba09bc0148229004a009c37292c1005249742ed804110b6228c94187a1004e0124620881f1871012614d918718ed0106372945480674b04014925d0bb6009c019861717862d3c5fa829b0dca0772019d2c1023a00a492e85db218e083401387230066191c13f804117b62f8c5e685990cd20a6c22890d28083191c08e90c7041a1b9419887e28067009c5a28b7516b21b94198834f19420a6a014c5650175009e014802703a200cc11581b680671d2401381d100b607e2014c029036e069c121819b13a207e2014d111039a069c01b818f0335009e0d88029004e06da014c19b0afa07e40bb81ef2cfa551c3d4861101d9009e8888701039a07440cd857b263204f42718451004e0f2c0dd81f9016205dc0e540278e4e04f402481a6803f08845574015a54207a42914005800200cc0b68547009a009c1da80dd000a07f44b5801500a24fd407240158066009c1da80dd0a8e001400f8189022a150400a838103da0f2464c8074800b00cc01383b502da0012013c027003e) (ReplayFast.packedGroup 6 0x196c0088201224a05ec347805d02ea15e408996070b2e179c2f284b30bb6009c07a82070a76080c0ac91df0dce57641b983e4802300dc01481df22f22294922800500160f2402b807502521d040ba86fd0155002e0098011040e138c01b802903be08f496480ab22f22294392800b0d1e11444e680b3040205cc111832d02f6008a009c037005200440ef823d0cb6081c2b784e322f222ac3b288a52412229c4299201051e002c00281b10e5e12048928553040201d4b9c830b081e1a5c29a84bd07c5004600580370052004414a801702ba087c0b980690352005452f8845155e1594009810c802f00dc01492c901564f4444891c30a1a225c37280110e46002c55c84e3002e05cc111832d260613c48868ac7158217bc6f54017806e00a455c872f003d0046005803700ea015c4a592c90155002e01b8011001601d402b92c90049002e0058011000a00dc014872f2ba205cc00b92c901564f4428688911572470c00fc1a90aa650e42288aa2802f00dc002800b2ba2061c15780110bb600a40ae80690de6138c0d48097002a2b040d585dd112e2b1c904867f0c89005600b92c301a9002e01b8029066e1b1c36785db113e01cc041928d00161a24133801102ba045414780ab0c7e14349e8830b1582226403a85dd10a6571c56340118bb600dc01481df047a005c8bc92c9114a02ac922801111ca020c039826d251a3f6c9a68fe1001604e4188830b0f79004601b802903be45e44558765114a48244538853047a0a3c10a81f3000a06c439783b302e6081c2b784e30166182c228868f0cb644942a9820100ea178c2f095ad2d3a14d4b264005806e00a400281df22f222949228009003e00dc014800503be04cc11e4005806e0054000802d074200bc1da8057000a0044186800b00820bb403d402f801202ac9e88897248a4d52016c037005200241af9072804b1f4c0554023990e05d200ac0150001007e9aa80aa803b0e8400c401b811600668398ea9038a3d4a00ac037002e143405583b50035004600e803a800f0634001c0110012000c0e080190046007c29b8007096a03ac0ff8089054e00d400a40238012004400181c10386009473e401580120d7c2be81770059000e00c93770005001600d8204800741cc00181bf0011000e00c801f0a6e12d465680192a6601f400a8019003e14dc07581ff011200144b484b502aa54cc03e853b0012162c821800b1e420244011825d01be13e40018467210100560088019003e14dc07581ff011201fc0028969096a055446c853b0246002c38e8f211eb6040c821825d01be00bc29d90951e4210cca6e8169006213b414e8014800b0064a9995eb003e002484d8589000a017c02980eb007a1c1c38685a9037d00f6253804c80233e4c0088009004a092a008c019000e25a40088f2f1f0a3ddc1ba83d905ea3dba008c01102f100d60088036804b4ddc00c401fa21e36b400c80091a1e070c0e08cf1000e32ca00cc00900321cbc39683d506b500660d0800900324bac505401980324c2c00f40198032007e03280088033007c9758018803f007c08280cb006a009401e83b10046187485e810509ee050201ec105019600d40128009028a0e7c02c4025a6c6009200fc03d0b1e00f429b8887006e584c004854125d603a400680810022005c00f403d80120194975806a806b18b431b8245052a00f4251402599fe079400440118e0200a40244009801a002400880350052009457a93d1112e1f7c01f809b163500fe0048035005200940088af527a2225c3ef86e500de04749d4820d11321efc8638b2d008600fc5994043804a00d4014801115ea00249e888970fa62ba437287df27520834037811d218e2cb42cb86f111221c8c38180c3113e176c4a183f9221a137438f403f80121b9411d940d09ba0fe438f40258012004401295a300121b943718aec804b00fc33080090c7e00444c4874d013e1b843728024807f00fc2ed80110012253c37086e50dc62bc492e8aec807f00fc2868008807f004403c403580220412013c2d1004e068a009c30d0936226437081570c264e0a008c011006a004c0bc8b048027003401a801300220024ad186e10dc62bf405d8af8806b000400683b5013e00d400e809f061a002c0338356806b023c0098001076a027c186801d0016010401a80452e1e280a01ad57127860d02009c011006a2bec00880090ab20154582856515f24cf444891c3002500d6004803500020ed404f800d003b0c3400e800a802300441c8810480275c440234011802600441c880092dba0ccc01f8b251636156c14292a8807f0e440bc40138026027c8648011007e0ccc04780430722002458e81250abe4aa2021c701011e0024199872d0de6004c04f86432b724aac0be8ae30d06010c24b83390676012a021c00909ba182201fc011007e002424d889121be0e44adf828525dd00fe00496dd1659004601f80090dc61b84009809f00862c54008806100c5010e00486e10d660e440218b1d011e157c0928410808700fc00990c9013d00fe00486e30dca1b84009809f15da00960c58af080270a741c881068013003401f81830012029c39291791146004c0ca887f0dd2137401281d50086078c39787030de2125c19e80a7032a56ec04f828f22f222949228fdb04660e0c19787df0cc2534c1a58305009e)) (q (ReplayFast.packedGroup 3 0x2400d83370de6000c00585850e5e1a840758969011a0a54479836b00724b6c1da805b2be20ac438e400b801616440088d7b0042000a008c00b0b22162c00880ad001100460b681b1000e000ca9995eb27ea034c009400b89820044056800b0012001c16680031af6048caa08013803a09ea008c00b015a001c07c91172a66000cad78d7b0052048ca9f84692ec211742dd825322863d6c82183752015002e05680070006022c00481a125d60952002c00d006e001400583c900ea015c00880010fa603c2008c0370052001400583c900ae0a3c03a81b10e5e07cc10a81df22f20c2c45388a5114622ac42992090eca) (q (ReplayFast.packedGroup 2 0x400380ad0012000c8ca95af0742042c015808d0031002e0058007801e001a005c72f001602b40048003236e00441d080e304ed00460568003236e002412a800b815a000c8ca80110d420234019800b01164a02005c00300221a84aa0800b0e5e154c0a04011800635ec004800125b60062005c0031af6) (ReplayFast.packedGroup 0 0x2800d0002512c00540018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33213 : (runProg 6 (evenMask 217) (s33213,get4 s33213 0) p33213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h43 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33213 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z7611 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),Z5547,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u124 Z2710 124),(R Z6738 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u1 Z186 1)⟩,⟨(R u53 Z1033 53),(R Z4795 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z6920,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4050,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1180,Z4975,Z1180,Z1180⟩,⟨Z2159,Z6234,Z2159,Z2159⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7132 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z620,Z4306,Z620,Z620⟩,⟨Z1394,(R Z5200 u109 109),Z1394,Z1394⟩,⟨(R Z2425 u48 48),(R (R Z6491 u64 64) u128 128),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3384,(R Z7363 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z901,Z4714,Z901,Z901⟩,⟨(R Z1817 u107 107),Z5586,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2739 117),Z6779,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u38 38),Z3881,(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z250 u38 38)⟩,⟨Z1088,(R Z4857 u78 78),Z1088,Z1088⟩,⟨Z2013,(R (R Z6028 u64 64) u128 128),Z2013,Z2013⟩,⟨Z2901,(R (R Z6991 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,⟨Z1224,(R Z5032 u109 109),Z1224,Z1224⟩,⟨Z2186,Z6298,Z2186,Z2186⟩,⟨Z3105,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z663,Z4418,Z663,Z663⟩,⟨Z1476,(R Z5269 u109 109),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6558 u30 30) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3452,(R Z7425 u31 31),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R (R Z7729 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,(R Z4745 u78 78),Z956,Z956⟩,⟨(R u68 Z1857 68),Z5749,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,(R Z3985 u78 78),Z317,Z317⟩,⟨Z1118,(R Z4893 u78 78),Z1118,Z1118⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R Z6098 u64 64) u128 128),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R u121 Z2931 121),Z7038,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4181,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1282 u91 91),Z5072,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6362 u30 30),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R Z3206 u128 128),(R Z7229 u31 31),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z718,Z4550,Z718,Z718⟩,⟨(R (R Z1549 u78 78) u96 96),Z5330,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R Z6642 u111 111),Z2611,Z2611⟩,⟨Z3491,(R Z7476 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R Z4768 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1957 102),(R Z5828 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2808 53),(R Z6878 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1155 u31 31),Z4926,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2089 57),(R (R Z6168 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7079 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4248,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,Z5151,Z1328,Z1328⟩,⟨Z2367,Z6430,Z2367,Z2367⟩,⟨Z3331,Z7294,Z3331,Z3331⟩⟩,⟨⟨Z752,(R Z4625 u109 109),Z752,Z752⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5407,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2672,(R (R Z6698 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3568,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R (R Z7629 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4686,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1755 102),(R Z5561 u109 109),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u53 Z2723 53),(R Z6754 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R Z7827 u111 111),(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),(R Z4816 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨Z2866,Z6934,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),Z4058,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,(R Z5004 u109 109),Z1186,Z1186⟩,⟨Z2166,Z6250,Z2166,Z2166⟩,⟨(R u124 Z3087 124),(R (R Z7142 u31 31) u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z646 u78 78),Z4382,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5225,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 Z2498 112),Z6506,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3390,(R (R Z7387 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R (R Z7672 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z911,Z4719,Z911,Z911⟩,⟨(R u4 Z1827 4),Z5716,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z6787,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3885,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1099,(R Z4863 u78 78),Z1099,Z1099⟩,⟨(R Z2027 u111 111),Z6050,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2908,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z466,Z4120,Z466,Z466⟩,⟨(R Z1233 u96 96),Z5043,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u43 Z2196 43),(R Z6314 u31 31),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7178 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4516,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1487,(R Z5287 u109 109),Z1487,Z1487⟩,⟨Z2576,(R (R (R Z6567 u30 30) u64 64) u128 128),Z2576,Z2576⟩,⟨Z3462,Z7438,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R (R (R Z7738 u30 30) u31 31) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u91 91),(R Z4750 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5764 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2780 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z328,(R Z4005 u78 78),Z328,Z328⟩,⟨Z1125,(R Z4899 u78 78),Z1125,Z1125⟩,⟨(R u112 Z2064 112),Z6122,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2935 121),Z7053,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4198,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1310 u30 30),Z5087,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6374,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3211,(R Z7250 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z730 u31 31),(R Z4559 u109 109),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1593,Z5363,Z1593,Z1593⟩,⟨(R Z2635 u59 59),Z6658,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3527,(R (R Z7485 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R (R Z7779 u31 31) u111 111),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1963 102),(R Z5834 u109 109),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2818 53),Z6885,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,Z4936,Z1160,Z1160⟩,⟨(R u121 Z2119 121),Z6186,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z7088,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4252,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1337,(R Z5170 u109 109),Z1337,Z1337⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6450,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3351,Z7303,Z3351,Z3351⟩⟩,⟨⟨(R Z756 u111 111),(R Z4633 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1659,Z5413,Z1659,Z1659⟩,⟨(R Z2690 u60 60),(R (R (R Z6708 u64 64) u111 111) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3577,(R Z7568 u30 30),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7642 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z882,Z4693,Z882,Z882⟩,⟨(R u43 Z1776 43),Z5572,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u53 Z2728 53),Z6765,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R Z7834 u111 111),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R Z4822 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,(R Z5994 u31 31),Z1998,Z1998⟩,⟨(R Z2881 u64 64),(R Z6943 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4082,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1202 32),Z5011,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2176,Z6266,Z2176,Z2176⟩,⟨(R u124 Z3094 124),(R (R Z7151 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4398,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6526,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3415,(R (R Z7394 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z916,Z4731,Z916,Z916⟩,⟨(R u4 Z1834 4),(R Z5730 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z301,Z3966,Z301,Z301⟩,⟨Z1103,(R (R Z4877 u78 78) u109 109),Z1103,Z1103⟩,⟨Z2036,(R Z6066 u31 31),Z2036,Z2036⟩,⟨(R u57 Z2916 57),(R Z7019 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4146,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1242 57),Z5049,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2207 43),Z6330,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3158,Z7191,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨Z1498,Z5301,Z1498,Z1498⟩,⟨Z2584,(R (R (R Z6597 u31 31) u64 64) u128 128),Z2584,Z2584⟩,⟨Z3467,(R (R Z7450 u30 30) u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R Z4757 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5782,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z333,(R Z4009 u78 78),Z333,Z333⟩,⟨Z1129,Z4910,Z1129,Z1129⟩,⟨(R u102 Z2068 102),Z6138,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2939 121),Z7064,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4224 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1314 u30 30),Z5113,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2318,(R (R Z6400 u64 64) u128 128),Z2318,Z2318⟩,⟨(R (R Z3237 u31 31) u59 59),(R (R Z7262 u31 31) u111 111),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z734,Z4569,Z734,Z734⟩,⟨(R (R Z1600 u91 91) u96 96),Z5372,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2658,(R (R Z6672 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3534,(R Z7492 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,(R (R (R Z7793 u31 31) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R Z4782 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1969 102),Z5859,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2822 53),Z6904,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4041 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1165,Z4946,Z1165,Z1165⟩,⟨Z2141,(R Z6200 u31 31),Z2141,Z2141⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7106 u64 64) u128 128),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z595,Z4274,Z595,Z595⟩,⟨(R u27 Z1343 27),Z5181,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u43 Z2414 43),(R Z6458 u31 31),(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨Z3357,(R Z7334 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z764 32),(R Z4642 u109 109),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1698 65),(R Z5534 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),Z6714,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3593,Z7586,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z890,Z4705,Z890,Z890⟩,⟨(R Z1813 u107 107),Z5579,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2735 53),Z6772,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3877,(R (R Z7845 u64 64) u128 128),Z228⟩,⟨(R u117 Z1067 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,Z6014,Z2003,Z2003⟩,⟨(R Z2885 u64 64),(R Z6973 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4102,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5019,Z1212,Z1212⟩,⟨Z2181,(R Z6282 u111 111),Z2181,Z2181⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7162 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z656,Z4413,Z656,Z656⟩,⟨(R (R Z1471 u30 30) u31 31),Z5263,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,(R (R Z7410 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R (R Z7702 u31 31) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z935 27),(R Z4735 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1848 68),Z5743,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z306,(R Z3978 u78 78),Z306,Z306⟩,⟨Z1113,(R (R Z4882 u78 78) u109 109),Z1113,Z1113⟩,⟨(R Z2053 u38 38),Z6082,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2927 57),(R (R Z7033 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4166,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,⟨(R u121 Z1270 121),Z5056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u43 Z2215 43) u59 59),(R (R Z6346 u64 64) u128 128),(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7199 u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z710,Z4545,Z710,Z710⟩,⟨Z1535,Z5306,Z1535,Z1535⟩,⟨Z2607,(R (R Z6628 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3472,(R (R Z7458 u31 31) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R Z4763 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R Z5823 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z6859,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4018 u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1150 u31 31),Z4916,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u112 Z2073 112),Z6154,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2943 121),Z7069,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4238,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,Z5144,Z1319,Z1319⟩,⟨Z2348,(R Z6414 u31 31),Z2348,Z2348⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z742,Z4581,Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5392 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2665,(R (R Z6686 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3540,Z7514,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R Z7800 u111 111),(R u68 Z174 68)⟩,⟨Z1023,(R Z4789 u78 78),Z1023,Z1023⟩,⟨(R u102 Z1973 102),Z5868,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2836 117),Z6910,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4045 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,Z4969,Z1176,Z1176⟩,⟨Z2149,(R Z6222 u111 111),Z2149,Z2149⟩,⟨(R u121 Z2979 121),Z7111,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z605,Z4293,Z605,Z605⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z5186,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u43 Z2418 43),Z6478,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3375,(R (R Z7353 u30 30) u31 31),Z3375,Z3375⟩⟩,⟨⟨(R Z780 u48 48),(R Z4647 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨(R u124 Z2703 124),(R Z6728 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3613,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7617 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z4677,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z5549,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2715,Z6744,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z188 1),Z3839,Z7821,(R u1 Z188 1)⟩,⟨(R u53 Z1038 53),(R Z4797 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,Z5966,Z1981,Z1981⟩,⟨(R u117 Z2847 117),(R Z6923 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4052,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1181,Z4977,Z1181,Z1181⟩,⟨Z2160,Z6238,Z2160,Z2160⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7133 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z621,Z4310,Z621,Z621⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5206,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2491 112),(R (R Z6492 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3385,(R (R Z7367 u31 31) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7666 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z903,Z4716,Z903,Z903⟩,⟨Z1818,(R Z5709 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6780,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z251 u38 38),Z3882,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1095,(R Z4858 u78 78),Z1095,Z1095⟩,⟨(R Z2024 u111 111),Z6034,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2904,(R (R Z6998 u30 30) u111 111),Z2904,Z2904⟩⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,⟨(R Z1229 u96 96),(R Z5034 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2187,Z6302,Z2187,Z2187⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z665,Z4419,Z665,Z665⟩,⟨Z1479,Z5275,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6562 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,Z7428,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3742,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u91 91),(R Z4746 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z5752,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6831,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z321,(R Z3986 u78 78),Z321,Z321⟩,⟨Z1119,(R Z4894 u78 78),Z1119,Z1119⟩,⟨(R u102 Z2059 102),(R (R Z6100 u64 64) u128 128),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2932 121),Z7042,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4182,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1288,Z5082,Z1288,Z1288⟩,⟨(R u112 Z2281 112),(R Z6364 u30 30),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3207 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z720,Z4551,Z720,Z720⟩,⟨(R (R Z1550 u78 78) u96 96),Z5336,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,Z6646,Z2613,Z2613⟩,⟨Z3495,(R (R Z7478 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3792,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R Z4770 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1959 102),(R Z5830 u109 109),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2809 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4029 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1156,(R Z4929 u109 109),Z1156,Z1156⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6170,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2952 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4249,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1331,(R Z5166 u109 109),Z1331,Z1331⟩,⟨(R (R Z2370 u38 38) u48 48),Z6442,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R Z753 u111 111),(R Z4629 u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5408,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2673,(R (R Z6700 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3570,(R (R Z7563 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u1 Z14 1)⟩,⟨Z859,Z4689,Z859,Z859⟩,⟨Z1762,(R Z5562 u109 109),Z1762,Z1762⟩,⟨(R u53 Z2724 53),Z6757,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R (R Z7829 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1988,Z5982,Z1988,Z1988⟩,⟨Z2871,(R Z6936 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z418 65),Z4060,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1191 32),Z5007,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2167,(R Z6254 u30 30),Z2167,Z2167⟩,⟨(R u124 Z3088 124),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4384,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u124 Z1435 124),(R Z5227 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z6510,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3405,(R Z7389 u111 111),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7677 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z913,Z4720,Z913,Z913⟩,⟨(R u4 Z1828 4),(R Z5726 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z6790 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1100 u30 30),(R Z4864 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2028 u111 111),Z6054,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2909 u128 128),Z7009,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,⟨(R Z1234 u96 96),Z5045,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u43 Z2198 43),(R Z6316 u31 31),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7179 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4521 u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1495,(R Z5288 u109 109),Z1495,Z1495⟩,⟨Z2581,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2581,Z2581⟩,⟨Z3463,(R (R Z7443 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3754,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u91 91),(R Z4751 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5766 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),(R (R Z6839 u30 30) u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z329,(R Z4006 u78 78),Z329,Z329⟩,⟨Z1126,(R Z4900 u78 78),Z1126,Z1126⟩,⟨(R u112 Z2065 112),Z6126,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2936 121),Z7056,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4210,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1311 u30 30),Z5105,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2299,Z6376,Z2299,Z2299⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7252 u30 30),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z731 u31 31),Z4565,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1594,(R Z5365 u109 109),Z1594,Z1594⟩,⟨(R Z2639 u59 59),(R Z6662 u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3528,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R (R Z7784 u31 31) u111 111),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R Z4778 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1965 102),(R Z5837 u109 109),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2819 53),(R Z6898 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4033 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1161,Z4941,Z1161,Z1161⟩,⟨(R (R Z2131 u107 107) u109 109),Z6190,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z2956 57),Z7089,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4258,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1338,(R Z5171 u109 109),Z1338,Z1338⟩,⟨(R u102 Z2391 102),(R Z6453 u30 30),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3352,(R Z7304 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z757 u111 111),(R Z4634 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1663 1),Z5414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u60 60),(R (R Z6709 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3579,Z7576,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R Z7643 u30 30) u31 31),(R u65 Z21 65)⟩,⟨Z885,Z4701,Z885,Z885⟩,⟨(R u43 Z1782 43),Z5575,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u53 Z2729 53),Z6767,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R (R Z7839 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R Z4824 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2000,Z6002,Z2000,Z2000⟩,⟨Z2882,(R (R Z6945 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z427 65),(R Z4092 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,(R Z5013 u109 109),Z1205,Z1205⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨(R u124 Z3098 124),(R Z7155 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z651 u109 109),Z4402,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1464,Z5234,Z1464,Z1464⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R Z6530 u64 64) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3417,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,Z4732,Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5731 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z302,(R Z3974 u78 78),Z302,Z302⟩,⟨Z1104,(R (R Z4878 u78 78) u109 109),Z1104,Z1104⟩,⟨Z2040,(R Z6068 u31 31),Z2040,Z2040⟩,⟨(R u57 Z2917 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4149,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5050,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6334,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨(R Z3179 u64 64),(R Z7192 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z706,Z4533,Z706,Z706⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨Z2585,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2585,Z2585⟩,⟨Z3469,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R Z7749 u30 30),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),(R Z4758 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5784,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z334,(R Z4010 u78 78),Z334,Z334⟩,⟨Z1130,Z4911,Z1130,Z1130⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6142,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u121 Z2940 121),(R Z7065 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4230,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨Z2319,Z6402,Z2319,Z2319⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7264 u31 31) u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z736,Z4570,Z736,Z736⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5374 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2660,Z6674,Z2660,Z2660⟩,⟨Z3536,(R (R Z7500 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R Z4783 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1970 102),Z5862,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2833 117),Z6905,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4042 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1169,Z4950,Z1169,Z1169⟩,⟨Z2143,Z6206,Z2143,Z2143⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7108 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z599,(R Z4281 u109 109),Z599,Z599⟩,⟨(R u27 Z1344 27),Z5182,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2415,(R Z6459 u31 31),Z2415,Z2415⟩,⟨Z3359,Z7339,Z3359,Z3359⟩⟩,⟨⟨(R u32 Z766 32),(R Z4644 u109 109),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1700 65),Z5537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,Z6715,Z2698,Z2698⟩,⟨Z3594,(R (R Z7587 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7654 u31 31),(R u65 Z25 65)⟩,⟨Z895,Z4706,Z895,Z895⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z6775,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z236,Z3878,(R (R (R Z7847 u64 64) u111 111) u128 128),Z236⟩,⟨(R u117 Z1069 117),(R Z4853 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z6018 u111 111),Z2004,Z2004⟩,⟨Z2892,Z6975,Z2892,Z2892⟩⟩,⟨⟨Z436,Z4104,Z436,Z436⟩,⟨Z1215,Z5020,Z1215,Z1215⟩,⟨Z2183,Z6286,Z2183,Z2183⟩,⟨(R u124 Z3102 124),(R Z7164 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z657,Z4414,Z657,Z657⟩,⟨(R Z1472 u30 30),Z5264,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6546 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,Z7411,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R Z4740 u78 78),Z940,Z940⟩,⟨(R u68 Z1851 68),Z5745,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6819 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z307,(R Z3980 u78 78),Z307,Z307⟩,⟨Z1114,(R Z4889 u78 78),Z1114,Z1114⟩,⟨(R (R Z2054 u38 38) u48 48),Z6086,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z2928 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z505 27),Z4169,(R u27 Z505 27),(R u27 Z505 27)⟩,⟨(R u121 Z1271 121),(R Z5065 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R Z6348 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3183 u30 30),(R (R Z7201 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z712,Z4546,Z712,Z712⟩,⟨Z1544,Z5308,Z1544,Z1544⟩,⟨Z2608,Z6630,Z2608,Z2608⟩,⟨Z3475,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R (R Z7760 u30 30) u111 111),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),(R Z4764 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z5824 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6871 u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4020 u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1151 u31 31),Z4917,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u112 Z2076 112),(R Z6158 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4245,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,Z5146,Z1320,Z1320⟩,⟨Z2354,(R Z6416 u31 31),Z2354,Z2354⟩,⟨(R Z3263 u111 111),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z743,Z4582,Z743,Z743⟩,⟨(R u32 Z1623 32),(R Z5393 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,(R (R Z6688 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3550,(R (R Z7521 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7801,Z175⟩,⟨(R u53 Z1027 53),(R (R Z4791 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1974 102),Z5871,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 Z2843 117),(R Z6914 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4046 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,(R Z4971 u109 109),Z1177,Z1177⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R u121 Z2980 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z607,Z4294,Z607,Z607⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z5188,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R u43 Z2419 43),Z6486,(R u43 Z2419 43),(R u43 Z2419 43)⟩,⟨Z3376,(R Z7358 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u112 Z791 112),(R Z4648 u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1726,(R Z5543 u109 109),Z1726,Z1726⟩,⟨(R u124 Z2706 124),Z6734,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3614,(R Z7597 u31 31),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R (R Z7622 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4678,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1749 102),Z5550,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u53 Z2721 53),(R Z6745 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R (R Z7822 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u53 Z1039 53),(R Z4798 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R u117 Z2848 117),(R Z6929 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4054,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z4978,Z1182,Z1182⟩,⟨Z2161,Z6242,Z2161,Z2161⟩,⟨(R u121 Z3036 121),(R (R Z7134 u30 30) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z637,Z4380,Z637,Z637⟩,⟨(R u27 Z1396 27),Z5207,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2493 112),(R Z6494 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3386,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7667,(R u65 Z31 65)⟩,⟨Z905,Z4717,Z905,Z905⟩,⟨(R u4 Z1822 4),Z5712,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u38 38),Z3883,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R Z1097 u30 30),(R (R Z4860 u78 78) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2025 u111 111),Z6042,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2906 u128 128),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z461,Z4116,Z461,Z461⟩,⟨(R Z1230 u96 96),(R Z5035 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2188,Z6306,Z2188,Z2188⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7173,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z667,Z4513,Z667,Z667⟩,⟨Z1481,Z5276,Z1481,Z1481⟩,⟨Z2560,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2560,Z2560⟩,⟨Z3458,Z7430,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3745,(R (R Z7732 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4747 u78 78),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5762 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6833,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z322,(R Z3988 u78 78),Z322,Z322⟩,⟨Z1123,(R Z4896 u78 78),Z1123,Z1123⟩,⟨(R u102 Z2060 102),Z6106,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z2933 121),(R Z7043 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4186,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1296,Z5084,Z1296,Z1296⟩,⟨(R u124 Z2282 124),(R Z6366 u31 31),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3208 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z723,Z4552,Z723,Z723⟩,⟨(R Z1551 u78 78),Z5338,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2623,(R (R Z6650 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3498,(R (R Z7482 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3794,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R Z4773 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1961 102),(R Z5831 u109 109),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2810 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4030 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1157,Z4933,Z1157,Z1157⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6174,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4250,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1335,(R Z5167 u109 109),Z1335,Z1335⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z6446 u64 64) u128 128),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3339,(R Z7297 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z754 u111 111),(R Z4630 u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5410,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2678,(R Z6702 u111 111),Z2678,Z2678⟩,⟨Z3574,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7634 u31 31),(R u1 Z17 1)⟩,⟨Z864,Z4690,Z864,Z864⟩,⟨Z1765,(R Z5564 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z6761 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R Z4820 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,⟨Z2878,(R Z6937 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4068,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1197 32),Z5008,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2173,(R Z6258 u31 31),Z2173,Z2173⟩,⟨(R u124 Z3092 124),Z7145,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4390 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u124 Z1436 124),Z5230,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6518,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3412,(R (R Z7391 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R (R Z7681 u64 64) u128 128),Z35⟩,⟨Z914,Z4729,Z914,Z914⟩,⟨(R u4 Z1831 4),(R Z5727 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z3894 u78 78),Z281,Z281⟩,⟨(R Z1101 u30 30),(R Z4866 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2029 u111 111),Z6058,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2910 u128 128),Z7010,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z482,Z4126,Z482,Z482⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨(R u43 Z2202 43),Z6322,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7184,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4524 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1496,(R Z5290 u109 109),Z1496,Z1496⟩,⟨Z2582,(R (R Z6592 u31 31) u111 111),Z2582,Z2582⟩,⟨Z3464,(R Z7448 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R Z7741 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z4752 u78 78),Z970,Z970⟩,⟨Z1865,(R Z5767 u109 109),Z1865,Z1865⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6843 u30 30),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z330,(R Z4007 u78 78),Z330,Z330⟩,⟨Z1127,(R Z4903 u78 78),Z1127,Z1127⟩,⟨Z2066,(R Z6130 u30 30),Z2066,Z2066⟩,⟨(R u121 Z2937 121),Z7057,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4214,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1312,Z5109,Z1312,Z1312⟩,⟨Z2310,(R Z6390 u111 111),Z2310,Z2310⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R Z7254 u30 30) u111 111),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z732,Z4566,Z732,Z732⟩,⟨Z1595,Z5369,Z1595,Z1595⟩,⟨Z2648,Z6666,Z2648,Z2648⟩,⟨Z3530,(R (R Z7488 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R Z4779 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1966 102),Z5856,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2820 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4034 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,Z4942,Z1163,Z1163⟩,⟨Z2136,(R Z6194 u30 30),Z2136,Z2136⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7094 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4270,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1339,Z5178,Z1339,Z1339⟩,⟨(R u43 Z2412 43),(R Z6454 u30 30),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3353,(R (R Z7306 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z4636 u109 109),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5417,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R (R Z6710 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3589,(R (R Z7577 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7645 u30 30),(R u65 Z22 65)⟩,⟨Z887,Z4702,Z887,Z887⟩,⟨Z1797,Z5576,Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z6768,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z4825 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2001,Z6006,Z2001,Z2001⟩,⟨(R Z2883 u64 64),Z6964,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4098,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z2178,Z6274,Z2178,Z2178⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7157 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z653,Z4404,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u31 31),Z5258,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R u112 Z2506 112) u128 128),(R (R Z6532 u64 64) u128 128),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3418,(R (R Z7397 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R (R Z7688 u30 30) u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,(R Z4733 u78 78),Z924,Z924⟩,⟨(R u4 Z1837 4),Z5741,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6806,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z303,(R Z3976 u78 78),Z303,Z303⟩,⟨Z1105,(R (R Z4879 u78 78) u109 109),Z1105,Z1105⟩,⟨(R (R Z2051 u38 38) u48 48),Z6074,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u57 Z2918 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4150,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5052,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6338 u111 111),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7193 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z707,Z4535,Z707,Z707⟩,⟨Z1531,Z5303,Z1531,Z1531⟩,⟨Z2601,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2601,Z2601⟩,⟨Z3470,(R Z7454 u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R (R Z7751 u30 30) u111 111),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R Z4760 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5785,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2786 117),(R (R Z6853 u31 31) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4012 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R Z4913 u109 109),Z1135,Z1135⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6146,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u121 Z2941 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4233,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,(R Z5140 u109 109),Z1316,Z1316⟩,⟨Z2320,Z6406,Z2320,Z2320⟩,⟨(R Z3259 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z737,Z4573,Z737,Z737⟩,⟨(R (R Z1602 u91 91) u96 96),Z5381,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2661,(R Z6678 u111 111),Z2661,Z2661⟩,⟨Z3538,(R Z7502 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R Z4785 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1971 102),Z5864,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2834 117),(R Z6907 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4043 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1172,Z4951,Z1172,Z1172⟩,⟨Z2145,Z6214,Z2145,Z2145⟩,⟨(R u121 Z2977 121),(R Z7109 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z602,(R Z4282 u109 109),Z602,Z602⟩,⟨(R u27 Z1349 27),Z5183,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2416,Z6466,Z2416,Z2416⟩,⟨Z3372,(R (R Z7342 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z770 32),(R Z4645 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1703 65),Z5538,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2700 124),Z6716,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3595,(R (R Z7588 u30 30) u31 31),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7655 u31 31),(R u65 Z27 65)⟩,⟨Z897,Z4708,Z897,Z897⟩,⟨(R Z1815 u107 107),Z5582,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2737 117),(R Z6776 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z242,Z3879,(R (R (R Z7850 u64 64) u111 111) u128 128),Z242⟩,⟨Z1076,(R Z4854 u78 78),Z1076,Z1076⟩,⟨Z2007,Z6022,Z2007,Z2007⟩,⟨Z2895,Z6976,Z2895,Z2895⟩⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,⟨Z1218,(R Z5030 u109 109),Z1218,Z1218⟩,⟨Z2184,(R (R Z6290 u64 64) u128 128),Z2184,Z2184⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7167 u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z659,Z4416,Z659,Z659⟩,⟨(R Z1473 u31 31),Z5266,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,(R (R Z7422 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R (R Z7711 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z947,(R Z4741 u78 78),Z947,Z947⟩,⟨(R u68 Z1853 68),Z5746,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z6820 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,(R Z3982 u78 78),Z315,Z315⟩,⟨Z1115,(R Z4890 u78 78),Z1115,Z1115⟩,⟨(R Z2055 u48 48),(R Z6090 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R Z7036 u64 64) u128 128),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4170,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨(R u121 Z1279 121),Z5067,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6354,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3204,Z7220,Z3204,Z3204⟩⟩,⟨⟨Z714,Z4548,Z714,Z714⟩,⟨(R (R Z1547 u78 78) u96 96),Z5309,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2609,Z6634,Z2609,Z2609⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R Z4766 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1954 102),(R Z5826 u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2806,(R (R Z6873 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R Z4025 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1153 u31 31),Z4919,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z7071,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4246,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1325,Z5147,Z1325,Z1325⟩,⟨Z2355,Z6422,Z2355,Z2355⟩,⟨Z3317,(R (R Z7292 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z745,Z4585,Z745,Z745⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5395 u109 109),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2667,(R Z6690 u111 111),Z2667,Z2667⟩,⟨Z3563,(R (R Z7522 u30 30) u31 31),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R Z7805 u111 111),(R u1 Z176 1)⟩,⟨(R u53 Z1030 53),(R Z4793 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z1975 102),Z5954,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2844 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,(R Z4047 u78 78),Z384,Z384⟩,⟨Z1178,Z4973,Z1178,Z1178⟩,⟨Z2154,(R (R Z6230 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z609,Z4298,Z609,Z609⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z5189,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨(R u43 Z2420 43),(R (R Z6489 u64 64) u128 128),(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3378,(R (R Z7359 u30 30) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u112 Z793 112),Z4673,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1734 u38 38),Z5545,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2707 124),Z6736,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3615,(R (R Z7602 u31 31) u111 111),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R (R Z7626 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4685,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1750 102),(R Z5560 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2722 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R Z7824 u111 111),(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),(R Z4815 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨Z2859,(R (R Z6931 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z410,Z4056,Z410,Z410⟩,⟨(R u32 Z1184 32),Z5002,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2164,Z6246,Z2164,Z2164⟩,⟨(R u124 Z3086 124),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z639,Z4381,Z639,Z639⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5224,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2495 112),(R Z6498 u31 31),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3388,(R Z7385 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7670 u111 111),(R u65 Z32 65)⟩,⟨Z908,Z4718,Z908,Z908⟩,⟨(R u4 Z1825 4),Z5715,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6783 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u102 Z264 102),Z3884,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1098 u30 30),(R Z4862 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2026,Z6046,Z2026,Z2026⟩,⟨(R Z2907 u128 128),(R (R Z7006 u31 31) u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z462,Z4118,Z462,Z462⟩,⟨(R Z1232 u96 96),Z5042,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u43 Z2194 43),(R Z6310 u30 30),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7176,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z670,Z4514,Z670,Z670⟩,⟨Z1485,(R Z5286 u109 109),Z1485,Z1485⟩,⟨Z2575,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2575,Z2575⟩,⟨Z3460,(R (R Z7433 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,(R (R Z7737 u30 30) u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),(R Z4749 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5763 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6836 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z327,(R Z3996 u78 78),Z327,Z327⟩,⟨Z1124,(R Z4897 u78 78),Z1124,Z1124⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨(R u121 Z2934 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4190,Z546,Z546⟩,⟨Z1302,Z5086,Z1302,Z1302⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6368 u31 31),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3209,(R (R Z7248 u30 30) u31 31),Z3209,Z3209⟩⟩,⟨⟨(R Z728 u31 31),(R Z4557 u109 109),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5339,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2634 u59 59),(R (R Z6652 u64 64) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3505,(R Z7483 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R Z4774 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1962 102),(R Z5833 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2817 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4031 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1158,Z4935,Z1158,Z1158⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),Z7087,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4251,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1336,(R Z5168 u109 109),Z1336,Z1336⟩,⟨(R u112 Z2386 112),(R (R Z6448 u64 64) u128 128),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,(R Z7298 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R Z755 u111 111),(R Z4632 u109 109),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5411,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2679,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2679,Z2679⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,Z7641,(R u1 Z18 1)⟩,⟨Z877,Z4692,Z877,Z877⟩,⟨(R u43 Z1773 43),(R Z5565 u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u53 Z2726 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R (R Z7832 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R Z4821 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,(R Z5990 u30 30),Z1995,Z1995⟩,⟨(R Z2880 u64 64),Z6940,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4080,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1200 32),Z5010,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2175,(R Z6260 u31 31),Z2175,Z2175⟩,⟨(R u124 Z3093 124),Z7148,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4392 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5231,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z6522 u111 111),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3413,(R Z7392 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z915,Z4730,Z915,Z915⟩,⟨(R u4 Z1833 4),(R Z5728 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z6796 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z291,Z3934,Z291,Z291⟩,⟨(R Z1102 u30 30),(R Z4867 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z6062 u30 30),Z2030,Z2030⟩,⟨(R Z2911 u128 128),(R Z7013 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4134,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5047,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u43 Z2204 43),Z6326,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4530,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1497,(R Z5291 u109 109),Z1497,Z1497⟩,⟨Z2583,(R Z6594 u31 31),Z2583,Z2583⟩,⟨Z3465,(R Z7449 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R Z7744 u30 30),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),(R Z4754 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u117 Z2783 117),(R Z6844 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z332,(R Z4008 u78 78),Z332,Z332⟩,⟨Z1128,Z4904,Z1128,Z1128⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z6134 u31 31),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R u121 Z2938 121),(R Z7058 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4222 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1313 u30 30),Z5111,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2316,(R (R Z6398 u64 64) u128 128),Z2316,Z2316⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z733,Z4568,Z733,Z733⟩,⟨Z1599,Z5371,Z1599,Z1599⟩,⟨Z2649,(R (R Z6670 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R Z4780 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1968 102),Z5858,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2821 53),Z6902,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4036 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1164,(R Z4944 u109 109),Z1164,Z1164⟩,⟨Z2138,(R Z6198 u31 31),Z2138,Z2138⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7095,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4273,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1340,Z5179,Z1340,Z1340⟩,⟨(R u43 Z2413 43),(R Z6457 u31 31),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3355,(R (R Z7331 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u32 Z761 32),(R Z4641 u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1694 65),Z5532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),(R (R Z6712 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3591,Z7580,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R (R Z7649 u30 30) u111 111),(R u65 Z23 65)⟩,⟨Z888,Z4704,Z888,Z888⟩,⟨Z1803,Z5577,Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R Z6769 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3876,(R (R Z7842 u64 64) u128 128),Z225⟩,⟨(R u117 Z1065 117),(R Z4849 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2002,Z6010,Z2002,Z2002⟩,⟨(R Z2884 u64 64),(R Z6972 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4101,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1211,Z5017,Z1211,Z1211⟩,⟨Z2180,Z6278,Z2180,Z2180⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7160 u111 111),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z654,Z4406,Z654,Z654⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5260 u109 109),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6534 u30 30) u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z7405,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z926 27),(R Z4734 u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u4 Z1838 4),Z5742,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6815 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,(R Z3977 u78 78),Z304,Z304⟩,⟨Z1110,(R (R Z4881 u78 78) u109 109),Z1110,Z1110⟩,⟨(R (R Z2052 u38 38) u48 48),Z6078,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z2926 57),(R Z7028 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R Z4158 u109 109),Z493,Z493⟩,⟨(R u121 Z1268 121),Z5053,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6342,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7198,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z709,Z4538,Z709,Z709⟩,⟨Z1533,Z5305,Z1533,Z1533⟩,⟨Z2602,(R (R Z6626 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3471,(R Z7456 u31 31),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R Z4762 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5788,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4017 u78 78) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1136,Z4915,Z1136,Z1136⟩,⟨(R u102 Z2072 102),Z6150,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2942 121),Z7068,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4234,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,Z5142,Z1317,Z1317⟩,⟨Z2321,(R Z6410 u30 30),Z2321,Z2321⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7287 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z739,Z4574,Z739,Z739⟩,⟨(R Z1603 u96 96),(R Z5391 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2663,Z6682,Z2663,Z2663⟩,⟨Z3539,(R (R Z7511 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,Z7797,(R u68 Z173 68)⟩,⟨Z1018,(R Z4788 u78 78),Z1018,Z1018⟩,⟨(R u102 Z1972 102),Z5865,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2835 117),(R Z6908 u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4044 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨Z2148,Z6218,Z2148,Z2148⟩,⟨(R u121 Z2978 121),Z7110,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z603,Z4290,Z603,Z603⟩,⟨(R u27 Z1355 27),Z5185,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2417,Z6470,Z2417,Z2417⟩,⟨Z3373,(R (R Z7352 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u32 Z772 32),(R Z4646 u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨(R u124 Z2701 124),Z6725,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3596,(R (R Z7594 u30 30) u111 111),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R (R Z7657 u31 31) u111 111),(R u65 Z28 65)⟩,⟨Z899,Z4713,Z899,Z899⟩,⟨(R Z1816 u107 107),Z5583,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2738 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,Z3880,(R (R Z7851 u64 64) u128 128),Z249⟩,⟨Z1082,(R Z4855 u78 78),Z1082,Z1082⟩,⟨Z2010,(R (R Z6026 u64 64) u128 128),Z2010,Z2010⟩,⟨Z2898,(R (R Z6981 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z452,Z4113,Z452,Z452⟩,⟨Z1221,(R Z5031 u109 109),Z1221,Z1221⟩,⟨Z2185,Z6294,Z2185,Z2185⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7169 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z661,Z4417,Z661,Z661⟩,⟨Z1474,Z5267,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6557 u30 30) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3451,(R Z7424 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z950,(R (R Z4743 u78 78) u109 109),Z950,Z950⟩,⟨(R u68 Z1854 68),Z5748,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z6825,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,(R Z3984 u78 78),Z316,Z316⟩,⟨Z1116,(R Z4892 u78 78),Z1116,Z1116⟩,⟨(R (R Z2056 u38 38) u48 48),Z6094,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z2930 121),Z7037,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4174,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),Z5071,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2279 112),Z6358,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3205 u128 128),(R Z7228 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z716,Z4549,Z716,Z716⟩,⟨(R Z1548 u96 96),Z5312,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2610,Z6638,Z2610,Z2610⟩,⟨Z3489,(R (R Z7473 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R (R Z7763 u30 30) u111 111),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R Z4767 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1955 102),(R Z5827 u109 109),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2807 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1154 u31 31),Z4920,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z2946,(R Z7072 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),Z4247,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,(R Z5149 u109 109),Z1326,Z1326⟩,⟨Z2358,Z6426,Z2358,Z2358⟩,⟨Z3325,Z7293,Z3325,Z3325⟩⟩,⟨⟨Z748,Z4586,Z748,Z748⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5396 u109 109),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2670,Z6694,Z2670,Z2670⟩,⟨Z3566,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,Z7806,(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R Z4794 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1976 102),Z5958,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2845 117),Z6917,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R Z4048 u78 78),Z387,Z387⟩,⟨Z1179,Z4974,Z1179,Z1179⟩,⟨Z2157,(R (R Z6232 u64 64) u128 128),Z2157,Z2157⟩,⟨(R u121 Z2982 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z615,Z4305,Z615,Z615⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z5192,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2421,(R (R Z6490 u64 64) u128 128),Z2421,Z2421⟩,⟨Z3382,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4674,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1735 u38 38),Z5546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2709 124),Z6737,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3616,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33213 ok33213)

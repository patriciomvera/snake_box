import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25888 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135032459349426276) (lf 155655) (lf 155655)) (node (lf 1035920284480454790) (lf 9371981916323250487348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295916739) (lf 7010456380421731205134) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902398014)) (node (node (lf 9597722763) (lf 1135009369000722460) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 963886874932985940) (lf 1466419) (lf 1466419)) (node (lf 977398781112287384) (lf 7305658333195195957270) (lf 977398781112287384) (lf 977398781112287384)) (lf 3309873)) (node (node (lf 83417800140907063963435012) (lf 1134993975837900830) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855787295844221098) (lf 1044959918052671508) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1071984270166999238) (lf 17181409440) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424627)) (node (node (lf 17044242358287) (lf 1135001672419639340) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023044291) (lf 124807321976894) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 1044938479991849016) (lf 679987) (lf 679987)) (lf 116557158711342))) (node (node (node (lf 1204363) (lf 1026907583170199580) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1144030862041055286) (lf 12416524455) (lf 12416524455)) (node (lf 119311307530437) (lf 7674638246268285353998) (lf 119311307530437) (lf 119311307530437)) (lf 3211529)) (node (node (lf 1171471) (lf 1035945568885194780) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 9372081014206750490710) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690001999) (lf 855771900465889306) (lf 53332690001999) (lf 53332690001999)) (lf 3506491)) (node (node (lf 84023517546408279848181766) (lf 9371873817837565493278) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341791) (lf 140752723329050) (lf 4228341791) (lf 4228341791)) (node (lf 1908905) (lf 990910676015480920) (lf 1908905) (lf 1908905)) (lf 3473791)) (node (node (lf 88521357582479) (lf 954865381221548078) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047094345) (lf 1044959921273897028) (lf 7047094345) (lf 7047094345)) (node (lf 2072821) (lf 140750777450566) (lf 2072821) (lf 2072821)) (lf 1144013270325116980))) (node (node (node (lf 188423) (lf 113254932529180) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 8486430117691059191866) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 828750302298963988) (lf 52232775721031) (lf 52232775721031)) (lf 3195157)) (node (node (lf 3288473615) (lf 7822194193255813709854) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 1022413881831981068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457348696) (lf 855774099891798052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244369)) (node (node (lf 10268893333) (lf 9372080983420424912926) (lf 10268893333) (lf 10268893333)) (node (lf 12819316894) (lf 1022413883442593828) (lf 12819316894) (lf 12819316894)) (node (lf 8523735143) (lf 140748494979108) (lf 8523735143) (lf 8523735143)) (lf 117656804573212)) (node (node (lf 88521290481808) (lf 125351037239342) (lf 88521290481808) (lf 88521290481808)) (node (lf 14765654212) (lf 140752723869788) (lf 14765654212) (lf 14765654212)) (node (lf 17248985321) (lf 1153035867104346182) (lf 17248985321) (lf 17248985321)) (lf 1035930175722176519))) (node (node (node (lf 1646727) (lf 1135006070465789980) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 9298194943326812946490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 7674701299961603538964) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 1204243) (lf 810734797969588254) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 1022418280012775438) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644005) (lf 990888685782925360) (lf 134705812644005) (lf 134705812644005)) (lf 3375457)) (node (node (lf 10671579283) (lf 1135001672419295276) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 1022435873809694758) (lf 1613893) (lf 1613893)) (node (lf 17248936113) (lf 140748629196838) (lf 17248936113) (lf 17248936113)) (lf 94561087356933)) (node (node (lf 125905692565667) (lf 9297996781644673400884) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071971074416623758) (lf 990879888347725836) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1040507) (lf 1144030862645379156)))) (node (node (node (node (lf 548875) (lf 1135033558256893957) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 963872580610506806) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 828750301896310798) (lf 14430134419) (lf 14430134419)) (lf 17181958382)) (node (node (lf 11476787339) (lf 1026933971449659420) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 1035944469373648980) (lf 12550840499) (lf 12550840499)) (node (lf 1802394) (lf 1153022669743390742) (lf 1802394) (lf 1802394)) (lf 3473717)) (node (node (lf 117108257235091) (lf 7896044219945569435678) (lf 117108257235091) (lf 117108257235091)) (node (lf 855786745484361882) (lf 1022418280549646358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 972881983854805054) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 52228882915343) (lf 9371981911925203976236) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466154191170060422) (lf 120958896332892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007219) (lf 855785090578890808) (lf 2007219) (lf 2007219)) (lf 138547391594542))) (node (node (node (lf 1597587) (lf 810742494416699420) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 1135024762163740726) (lf 15637749925) (lf 15637749925)) (node (lf 134705007239381) (lf 140750105985038) (lf 134705007239381) (lf 134705007239381)) (lf 3326217)) (node (node (lf 81605370723237347941498886) (lf 126450683084828) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 1144052852273938528) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332689936415) (lf 990879889287249946) (lf 53332689936415) (lf 53332689936415)) (lf 3408193)) (node (node (lf 711652314142883974) (lf 9298113863140357341214) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341879) (lf 124806919094328) (lf 8523341879) (lf 8523341879)) (node (lf 893003) (lf 140752253616220) (lf 893003) (lf 893003)) (lf 94567060045852)) (node (node (lf 105014032031895) (lf 963883575726948398) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270279) (lf 124807858077766) (lf 14564270279) (lf 14564270279)) (node (lf 16980549861) (lf 120958896291932) (lf 16980549861) (lf 16980549861)) (lf 9060483126))) (node (node (node (lf 1237127) (lf 125351036829724) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 8486457139288823463994) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151174) (lf 972865490375082004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211543)) (node (node (lf 5436219409) (lf 9297933719155262193694) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 1022425976460066828) (lf 34638441930775) (lf 34638441930775)) (node (lf 827491) (lf 103365234393126) (lf 827491) (lf 827491)) (lf 3539285)) (node (node (lf 10805780629) (lf 810742494550982700) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044446) (lf 1022425978070679588) (lf 139650796044446) (lf 139650796044446)) (node (lf 8523735087) (lf 1153018272770555942) (lf 8523735087) (lf 8523735087)) (lf 126452897726492)) (node (node (lf 11476967587) (lf 1144039658134208558) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 720657313635139596) (lf 1695823) (lf 1695823)) (lf 16443580601) (lf 1144016568994218042))) (node (node (node (lf 1646725) (lf 116553870131228) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 954876377143345230) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332287348761) (lf 140747421237268) (lf 53332287348761) (lf 53332287348761)) (lf 3309861)) (node (node (lf 10134659219) (lf 7896017198347805163550) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1022431474152505358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099005867797004452) (lf 855785095008075832) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3514795)) (node (node (lf 12550627475) (lf 8486340038001930223660) (lf 12550627475) (lf 12550627475)) (node (lf 15369543875) (lf 1022418282294476848) (lf 15369543875) (lf 15369543875)) (node (lf 15638077617) (lf 140750106263600) (lf 15638077617) (lf 15638077617)) (lf 963864887317676076)) (node (node (lf 6641602578041397330052) (lf 9371873829932193398836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12396644407632502259728) (lf 1153018271025725452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1711436586065756268) (lf 1144031962022789206)))) (node (node (node (node (lf 1138821) (lf 1144052852743716988) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1135009369000722486) (lf 3288670245) (lf 3288670245)) (node (lf 46734814781461) (lf 972865489972428814) (lf 46734814781461) (lf 46734814781461)) (lf 17249067261)) (node (node (lf 80999653353768227677749252) (lf 963886874261880860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 9371981933915436531796) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 7674701301061115166742) (lf 68725987057749) (lf 68725987057749)) (lf 3522871)) (node (node (lf 954846693886673028) (lf 9297996769550045495326) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100905971885) (lf 1022425977131155478) (lf 139100905971885) (lf 139100905971885)) (node (lf 1621353596925313064) (lf 140750240350270) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3441021)) (node (node (lf 52231030431767) (lf 1144013269854748718) (lf 52231030431767) (lf 52231030431767)) (node (lf 4899528773) (lf 1022424880303865918) (lf 4899528773) (lf 4899528773)) (node (lf 134155586912434) (lf 891817192441036862) (lf 134155586912434) (lf 134155586912434)) (lf 954862085975212084))) (node (node (node (lf 172037) (lf 94564442800156) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 139646433230902) (lf 1400875) (lf 1400875)) (node (lf 134704738771093) (lf 1153025967741452302) (lf 134704738771093) (lf 134704738771093)) (lf 3260685)) (node (node (lf 113810124955787) (lf 1144039658134208540) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025317) (lf 124809066274904) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364418591) (lf 1153018271965249562) (lf 69825364418591) (lf 69825364418591)) (lf 3195205)) (node (node (lf 963857191810515078) (lf 9371909846634584522782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705591) (lf 124807858618438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958115) (lf 7010510435711887654948) (lf 1958115) (lf 1958115)) (lf 9060073500)) (node (node (lf 855771900802187414) (lf 1144027563506122798) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15638012101) (lf 1022438075651555408) (lf 15638012101) (lf 15638012101)) (node (lf 16443547829) (lf 882809986878046270) (lf 16443547829) (lf 16443547829)) (lf 138547525812278))) (node (node (node (lf 598033) (lf 98959670804508) (lf 598033) (lf 598033)) (node (lf 103915460059301) (lf 8486466146488078221370) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311441748119) (lf 140748226986004) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 14026940559) (lf 927828389891784734) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 1044959917515800588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859779) (lf 990883188224786470) (lf 1859779) (lf 1859779)) (lf 3227993)) (node (node (lf 14563942553) (lf 9371756731943835041836) (lf 14563942553) (lf 14563942553)) (node (lf 21475344440) (lf 140752723410980) (lf 21475344440) (lf 21475344440)) (node (lf 1958095) (lf 855787294433984550) (lf 1958095) (lf 1958095)) (lf 810734803405406238)) (node (node (lf 12013887651) (lf 98962489393204) (lf 12013887651) (lf 12013887651)) (node (lf 52232104501263) (lf 720660612170072076) (lf 52232104501263) (lf 52232104501263)) (lf 17248755897) (lf 1135020364721520718))) (node (node (node (lf 1384601) (lf 126450682740764) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 8412679181188222074958) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12691760790363645214744) (lf 828750302433181718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3309863)) (node (node (lf 10403111059) (lf 9371756724247253647390) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1022407285298987028) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273252903) (lf 101165807943736) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)) (node (node (lf 51129237069845) (lf 954857685445673004) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670170696942895236) (lf 1022431476434206768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857454665904) (lf 1153025970023153712) (lf 130857454665904) (lf 130857454665904)) (lf 1035922481221517356)) (node (node (lf 8412526040113757855876) (lf 8486457135990288580660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448465) (lf 7969849200743446724620) (lf 14027448465) (lf 14027448465)) (lf 1711436585663037532) (lf 126450683084805)))) (node (node (node (node (lf 1138823) (lf 810734797835190300) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 1135020364117164086) (lf 7046832169) (lf 7046832169)) (node (lf 64327135043605) (lf 140748226936846) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 9887652997286160605188) (lf 1135023662652096540) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11363716797751741530148) (lf 1135024762163822678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810645) (lf 140747555454998) (lf 1810645) (lf 1810645)) (lf 3359035)) (node (node (lf 47832447049751) (lf 927828391100006430) (lf 47832447049751) (lf 47832447049751)) (node (lf 138551150149804) (lf 124805308432410) (lf 138551150149804) (lf 138551150149804)) (node (lf 1908965) (lf 972891879459455056) (lf 1908965) (lf 1908965)) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 6442893358) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5436416069) (lf 1022431477776384068) (lf 5436416069) (lf 5436416069)) (node (lf 8389566517) (lf 1044939579771912254) (lf 8389566517) (lf 8389566517)) (lf 1026919680013271092))) (node (node (node (lf 1220741) (lf 1144008871808172060) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1144052852273938486) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834406036) (lf 720658413683654676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687)) (node (node (lf 927828394321764486) (lf 774706000413687838) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 6936804533563976614036) (lf 1022401787203895308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690051153) (lf 7969849208440028119066) (lf 53332690051153) (lf 53332690051153)) (lf 3260743)) (node (node (lf 5972893719) (lf 1144001175227203614) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 15235022942) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389501029) (lf 1153018272636338212) (lf 8389501029) (lf 8389501029)) (lf 8925921308)) (node (node (lf 88521290481808) (lf 1144030862041055278) (lf 88521290481808) (lf 88521290481808)) (node (lf 14832771269) (lf 1022438076188426328) (lf 14832771269) (lf 14832771269)) (node (lf 8523800631) (lf 140750239809598) (lf 8523800631) (lf 8523800631)) (lf 963872583899070522))) (node (node (node (lf 1106053) (lf 963869282075574300) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1135009369001033786) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761685926038) (lf 855787293226024980) (lf 118761685926038) (lf 118761685926038)) (lf 3490077)) (node (node (lf 11879587985) (lf 1026907583170330654) (lf 11879587985) (lf 11879587985)) (node (lf 31339772813353) (lf 1022401787338113038) (lf 31339772813353) (lf 31339772813353)) (node (lf 107598678076773038304280644) (lf 103365905481776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244383)) (node (node (lf 10404098780955983101962) (lf 963864884029079596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 1022421580158320678) (lf 4765294659) (lf 4765294659)) (node (lf 17248936169) (lf 7969849215037097885734) (lf 17248936169) (lf 17248936169)) (lf 1035914784774340638)) (node (node (lf 88253503491431971867082756) (lf 1144013269854765108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131405666967695) (lf 855771899526365196) (lf 131405666967695) (lf 131405666967695)) (lf 140753864687800) (lf 1026937272199315540))) (node (node (node (lf 1138699) (lf 963872580610506780) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 1035941170838765646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384981) (lf 990879889018814486) (lf 14564384981) (lf 14564384981)) (lf 3359023)) (node (node (lf 14161240211) (lf 963857187447685150) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1022424877485293588) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407277777095) (lf 118759873577048) (lf 131407277777095) (lf 131407277777095)) (lf 3309929)) (node (node (lf 1279072873654468620) (lf 8412679162496524402732) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 98531217821732469624815622) (lf 1022421581366280248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958547) (lf 1153040263674527792) (lf 958547) (lf 958547)) (lf 8925921326)) (node (node (lf 88859811084653856798556166) (lf 9371909858729212428340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 720658413281001486) (lf 1728595) (lf 1728595)) (lf 139104597278908) (lf 139646903238752))))) (node (node (node (node (node (lf 286727) (lf 1144039658604183652) (lf 286727) (lf 286727)) (node (lf 126455112851590) (lf 9372080995515052818484) (lf 126455112851590) (lf 126455112851590)) (node (lf 14295916691) (lf 738678309348737038) (lf 14295916691) (lf 14295916691)) (lf 14093884496544365527102)) (node (node (lf 10403029131) (lf 1144016568389681180) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 9298122900026426048596) (lf 3691421747) (lf 3691421747)) (node (lf 14832787611) (lf 1153012774138593302) (lf 14832787611) (lf 14832787611)) (lf 3326257)) (node (node (lf 83418980732527781374738436) (lf 1144001175226859550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221082) (lf 140752723279892) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1071984270166999206) (lf 882809991307231294) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3252619)) (node (node (lf 34636696870935) (lf 1144008871808598060) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023109831) (lf 124807724630084) (lf 127008023109831) (lf 127008023109831)) (node (lf 111830139851395718072385586) (lf 140750106329144) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 117656804573230))) (node (node (node (lf 1335435) (lf 1134993975837704220) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 117654187327542) (lf 15637749927) (lf 15637749927)) (node (lf 119311307530389) (lf 1153018271159943182) (lf 119311307530389) (lf 119311307530389)) (lf 3227913)) (node (node (lf 43433863667727) (lf 1135024762163740700) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 1144039658134208608) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701911) (lf 891800697484918810) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 118207768879251) (lf 954849988864278558) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 124805576917028) (lf 8523341883) (lf 8523341883)) (node (lf 909421) (lf 118757993988184) (lf 909421) (lf 909421)) (lf 3506559)) (node (node (lf 105014166282391) (lf 102261024309294) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047159881) (lf 140752723673156) (lf 7047159881) (lf 7047159881)) (node (lf 2007269) (lf 140751448539216) (lf 2007269) (lf 2007269)) (lf 1144013270459334708))) (node (node (node (lf 319495) (lf 116553870065692) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 9298086856935755857978) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775720983) (lf 103364831641620) (lf 52232775720983) (lf 52232775720983)) (lf 3227925)) (node (node (lf 5435957263) (lf 7895981169550786134046) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 1022418279878557708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457348688) (lf 90170691665956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342673)) (node (node (lf 10805780631) (lf 94561624244268) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 1022418281489170468) (lf 17047216314) (lf 17047216314)) (node (lf 7449927759) (lf 6789194543922755797030) (lf 7449927759) (lf 7449927759)) (lf 9060483100)) (node (node (lf 10805772432) (lf 126450683084846) (lf 10805772432) (lf 10805772432)) (node (lf 13960249484) (lf 17181728862) (lf 13960249484) (lf 13960249484)) (node (lf 17248985305) (lf 140750776680518) (lf 17248985305) (lf 17248985305)) (lf 1035930177937129530))) (node (node (node (lf 1187973) (lf 1144013269854748700) (lf 1187973) (lf 1187973)) (node (lf 846773498580123788) (lf 9371981919621785370682) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287348821) (lf 7969849205141493235732) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 1543675923) (lf 6862999530218191224862) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1022421578547707918) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 96767761432624) (lf 128108474179749) (lf 128108474179749)) (lf 3408225)) (node (node (lf 102815008776331) (lf 1144008871808253996) (lf 102815008776331) (lf 102815008776331)) (node (lf 11953868501719538221060) (lf 124805710594086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040730801) (lf 8560118009296671146032) (lf 16040730801) (lf 16040730801)) (lf 94561087356935)) (node (node (lf 125906229436579) (lf 9371783757939645825076) (lf 125906229436579) (lf 125906229436579)) (node (lf 130855844044942) (lf 87970326233100) (lf 130855844044942) (lf 130855844044942)) (lf 1007675) (lf 117656804655190)))) (node (node (node (node (lf 286739) (lf 1135033558861054054) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 102261024309302) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 103364831592462) (lf 1728707) (lf 1728707)) (lf 17181958334)) (node (node (lf 11476885643) (lf 1035941170838618140) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 1135023662652194900) (lf 12148170915) (lf 12148170915)) (node (lf 14765670554) (lf 855787293360242710) (lf 14765670554) (lf 14765670554)) (lf 3522869)) (node (node (lf 117110136283283) (lf 837756398552432670) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399665325) (lf 124807187447830) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273498697) (lf 990896382364319806) (lf 57731273498697) (lf 57731273498697)) (lf 3375485)) (node (node (lf 52231030431771) (lf 9372080991117006307372) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486466157489772093574) (lf 15235252318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859795) (lf 1153025970560024632) (lf 1859795) (lf 1859795)) (lf 139646903238702))) (node (node (node (lf 1597603) (lf 94561624227868) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1144031961552699446) (lf 12416589993) (lf 12416589993)) (node (lf 121510599237781) (lf 7674701296663068655630) (lf 121510599237781) (lf 121510599237781)) (lf 3178765)) (node (node (lf 81605370723245044590043142) (lf 138546787385372) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103916265447589) (lf 9371981942711529554020) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701855) (lf 87971265757210) (lf 69825498701855) (lf 69825498701855)) (lf 3440961)) (node (node (lf 7895918115861830975622) (lf 9371900839435329765406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 15235252384) (lf 4228243487) (lf 4228243487)) (node (lf 892971) (lf 127554087092318) (lf 892971) (lf 892971)) (lf 3087237125)) (node (node (lf 105014032031887) (lf 113256140750894) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012103) (lf 1044959921408114758) (lf 15638012103) (lf 15638012103)) (node (lf 16980549845) (lf 140752253845596) (lf 16980549845) (lf 16980549845)) (lf 125353251864630))) (node (node (node (lf 1368199) (lf 126450682675228) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 9298113878533520130106) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 990879888884596756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 9731956877) (lf 9371720695450234617886) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1022431474018287628) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 855775199403425830) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 12416393365) (lf 7822230229749414133804) (lf 12416393365) (lf 12416393365)) (node (lf 4228325425) (lf 1022431475628900388) (lf 4228325425) (lf 4228325425)) (node (lf 7449731119) (lf 7231952430489609371686) (lf 7449731119) (lf 7449731119)) (lf 138547525812252)) (node (node (lf 12013838499) (lf 1144052852273938478) (lf 12013838499) (lf 12013838499)) (node (lf 52232238784583) (lf 6051198665889813790732) (lf 52232238784583) (lf 52232238784583)) (lf 16443449529) (lf 963883579015348302))) (node (node (node (lf 1253521) (lf 117653515976732) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9298113889528636407886) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287332425) (lf 720660612841160726) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 10403094675) (lf 810734800788160542) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 124804099981326) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1044961022799544484) (lf 936849888300892216) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424613)) (node (node (lf 12550627467) (lf 7896134299634698403884) (lf 12550627467) (lf 12550627467)) (node (lf 14295834821) (lf 1022421580829409328) (lf 14295834821) (lf 14295834821)) (node (lf 17248690353) (lf 7674701315354766327856) (lf 17248690353) (lf 17248690353)) (lf 1026915279751708677)) (node (node (lf 8412490009117514285188) (lf 7896161325630509187124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1513254010252492816) (lf 855787292689154060) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1711436586065756252) (lf 1144031962157006934)))) (node (node (node (node (lf 1204357) (lf 1144052852877934716) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 1144016568389681206) (lf 3825541157) (lf 3825541157)) (node (lf 51133264076821) (lf 990879888481943566) (lf 51133264076821) (lf 51133264076821)) (lf 2105599)) (node (node (lf 9887580933094851559428) (lf 116554675683356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837768498751226002) (lf 9372081013107238862932) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332555767837) (lf 7969849206241004863510) (lf 53332555767837) (lf 53332555767837)) (lf 3178809)) (node (node (lf 7822230218758660702340) (lf 9371783745845017919518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916332548268) (lf 1022431474689376278) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638257893) (lf 107762877710404) (lf 15638257893) (lf 15638257893)) (lf 3473789)) (node (node (lf 52231030431759) (lf 102258474139694) (lf 52231030431759) (lf 52231030431759)) (node (lf 5436416071) (lf 1022431477373730878) (lf 5436416071) (lf 5436416071)) (node (lf 2007157) (lf 936853188714823742) (lf 2007157) (lf 2007157)) (lf 954862086109429812))) (node (node (node (lf 303109) (lf 1026915279751708700) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 1135032458745249846) (lf 3154485291) (lf 3154485291)) (node (lf 121510330671253) (lf 1153030365788028942) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 711647915559436422) (lf 1135033558256893980) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025301) (lf 1022395190134030348) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364353055) (lf 855787293628678170) (lf 69825364353055) (lf 69825364353055)) (lf 3342661)) (node (node (lf 1253401) (lf 1026907583170740254) (lf 1253401) (lf 1253401)) (node (lf 34638576082975) (lf 124808529707088) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958059) (lf 1153012775078117412) (lf 1958059) (lf 1958059)) (lf 98964972404764)) (node (node (lf 855771900802187406) (lf 963886874261880878) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14564335817) (lf 124808529166416) (lf 14564335817) (lf 14564335817)) (node (lf 16443416757) (lf 1153035866567475262) (lf 16443416757) (lf 16443416757)) (lf 139646903238710))) (node (node (node (lf 598041) (lf 837768490630152220) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 9298122885732774887482) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 7231862348601457147924) (lf 119311441649815) (lf 119311441649815)) (lf 3162395)) (node (node (lf 10805715085) (lf 954849988058660894) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 140752723214348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859747) (lf 91270203293734) (lf 1859747) (lf 1859747)) (lf 3277145)) (node (node (lf 14564139161) (lf 837764092583657516) (lf 14564139161) (lf 14564139161)) (node (lf 21475344432) (lf 1022413883576811558) (lf 21475344432) (lf 21475344432)) (node (lf 17114718439) (lf 140750106181670) (lf 17114718439) (lf 17114718439)) (lf 963857190736281630)) (node (node (lf 8338730055520019054755) (lf 1026919677798301748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 747685508469276684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15638143161) (lf 1144027563976278094))) (node (node (node (lf 1646745) (lf 138546787041308) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 8486466157483194499150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12691792317210438467608) (lf 103364831658006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326247)) (node (node (lf 12013723795) (lf 837756396002263070) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 1022408384810631188) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798918) (lf 140749837697080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383)) (node (node (lf 51129237069837) (lf 8412670155297269645356) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 1022435874480783408) (lf 1630279) (lf 1630279)) (node (lf 140753461969072) (lf 1153029268558086192) (lf 140753461969072) (lf 140753461969072)) (lf 1135001673023848492)) (node (node (lf 1368103) (lf 9298113875234985246772) (lf 1368103) (lf 1368103)) (node (lf 14027448465) (lf 855760901323079692) (lf 14027448465) (lf 14027448465)) (lf 141304224522429) (lf 126452897726560)))) (node (node (node (node (lf 1204359) (lf 86865042718748) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 116554675683382) (lf 7046897705) (lf 7046897705)) (node (lf 102762974726248130400632900) (lf 846767998940528654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3547567)) (node (node (lf 11610988683) (lf 1144030862041055260) (lf 11610988683) (lf 11610988683)) (node (lf 11363716797751741530132) (lf 1144031961552781398) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16980353237) (lf 747685509408800794) (lf 16980353237) (lf 16980353237)) (lf 3391803)) (node (node (lf 84022336846697872777953286) (lf 8412643126002923978782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1022413882771505178) (lf 1564735) (lf 1564735)) (node (lf 15638241481) (lf 990906277968969808) (lf 15638241481) (lf 15638241481)) (lf 3383707)) (node (node (lf 88521357615255) (lf 125351036895278) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286981) (lf 1022435875822960708) (lf 5973286981) (lf 5973286981)) (node (lf 7852564565) (lf 140750240579646) (lf 7852564565) (lf 7852564565)) (lf 1035926877187244037))) (node (node (node (lf 1351813) (lf 98959536537628) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 7822347331036307374138) (lf 12550774955) (lf 12550774955)) (node (lf 9002984002601856041108) (lf 720660612706942996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 927828394254614662) (lf 6641602572536254922782) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002857885867424759972) (lf 124805308317708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690018385) (lf 855768597904474138) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 3825410069) (lf 9298185920734395400222) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672799) (lf 127558583844968) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693613) (lf 8560118002699601379364) (lf 7315693613) (lf 7315693613)) (lf 9060139036)) (node (node (lf 88521290481808) (lf 117654187327534) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027366541) (lf 124809066037336) (lf 14027366541) (lf 14027366541)) (node (lf 7986798679) (lf 7969930296323065118788) (lf 7986798679) (lf 7986798679)) (lf 1026922978548154426))) (node (node (node (lf 1187975) (lf 98962489376796) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1144016568389992506) (lf 103915728511117) (lf 103915728511117)) (node (lf 972895731106496662) (lf 990895282047385620) (lf 972895731106496662) (lf 972895731106496662)) (lf 3522845)) (node (node (lf 14027071633) (lf 1035914782559289374) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 124805308334094) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280612) (lf 855780696961564720) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277151)) (node (node (lf 10404224882845128286226) (lf 94564442882092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 13356277955) (lf 1022424878693253158) (lf 13356277955) (lf 13356277955)) (node (lf 16040927441) (lf 855775194974240806) (lf 16040927441) (lf 16040927441)) (lf 1134993976576671774)) (node (node (lf 88255274414891845003001860) (lf 7822257255745224917044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532684431) (lf 891800696545394700) (lf 131405532684431) (lf 131405532684431)) (lf 134155989614776) (lf 1035944469373550597))) (node (node (node (lf 1006739467) (lf 102261024309276) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1135020364117311566) (lf 11879686313) (lf 11879686313)) (node (lf 14564384969) (lf 87970997321750) (lf 14564384969) (lf 14564384969)) (lf 3440943)) (node (node (lf 7748434236364146507923) (lf 86867861487646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1022425976996937748) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777063) (lf 120958896832604) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 9371909854331165917228) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768226848774) (lf 1022424879901212728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958515) (lf 1153042462697816112) (lf 958515) (lf 958515)) (lf 9060139054)) (node (node (lf 88859811120682653817520134) (lf 1135006070466150452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 6789077437138304417806) (lf 5839167571) (lf 5839167571)) (lf 2089087) (lf 139647037456480))))) (node (node (node (node (node (lf 155659) (lf 1144039658134208519) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 927843783054671926) (lf 126455045701766) (lf 126455045701766)) (node (lf 1761491) (lf 747685508603494414) (lf 1761491) (lf 1761491)) (lf 115457101795695841518534718)) (node (node (lf 11476770955) (lf 963883575726948380) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 9371909876321398472788) (lf 3959857203) (lf 3959857203)) (node (lf 1802450) (lf 1153018271696814102) (lf 1802450) (lf 1802450)) (lf 3375413)) (node (node (lf 83418980840614172431630340) (lf 7600896314765679738910) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844155546) (lf 124805308399638) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1044962122311188646) (lf 891817190561988670) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3449251)) (node (node (lf 52228882915351) (lf 9298185928430976794668) (lf 52228882915351) (lf 52228882915351)) (node (lf 7896134315035445444742) (lf 124807858847814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007267) (lf 7674701319752812838968) (lf 2007267) (lf 2007267)) (lf 125353251864622))) (node (node (node (lf 1597579) (lf 1144001175226662940) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1026938369496236086) (lf 11879653541) (lf 11879653541)) (node (lf 121510330785941) (lf 7010591488410552565774) (lf 121510330785941) (lf 121510330785941)) (lf 3260681)) (node (node (lf 81604190059559036492267526) (lf 1144031961552699420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996995749) (lf 1135033558256894048) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690001951) (lf 936836693758705690) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)) (node (node (lf 118208171548823) (lf 8412670147600688250910) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 124805711134758) (lf 4228309039) (lf 4228309039)) (node (lf 893027) (lf 140751985180760) (lf 893027) (lf 893027)) (lf 3539327)) (node (node (lf 105014166282383) (lf 1035930175722176558) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512069) (lf 1022431477910601798) (lf 13490512069) (lf 13490512069)) (node (lf 2007253) (lf 990910677894529112) (lf 2007253) (lf 2007253)) (lf 116557158711350))) (node (node (node (lf 581639) (lf 117653515911196) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 7896161328929044070458) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 855771900063236116) (lf 48934106488855) (lf 48934106488855)) (lf 3277077)) (node (node (lf 3288473613) (lf 774706003769131038) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 1022421578413490188) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457315920) (lf 1044925284241702948) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375445)) (node (node (lf 12416393367) (lf 94564442816556) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044446) (lf 124807187562532) (lf 139650796044446) (lf 139650796044446)) (node (lf 7449927727) (lf 846773498109362214) (lf 7449927727) (lf 7449927727)) (lf 125353251864604)) (node (node (lf 2617548835) (lf 138546787385390) (lf 2617548835) (lf 2617548835)) (node (lf 14765654156) (lf 140753059471464) (lf 14765654156) (lf 14765654156)) (node (lf 17248985273) (lf 8560262142076933308496) (lf 17248985273) (lf 17248985273)) (lf 1135009369605242938))) (node (node (node (lf 1253509) (lf 102258474139676) (lf 1253509) (lf 1253509)) (node (lf 846771849111306380) (lf 9372080998813587701818) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603545) (lf 855765299369590804) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 1812111379) (lf 7600869293167915466782) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1022424877082640398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134705543946405) (lf 140749300826160) (lf 134705543946405) (lf 134705543946405)) (lf 3440993)) (node (node (lf 10671579275) (lf 837764095133827116) (lf 10671579275) (lf 10671579275)) (node (lf 11953940565910847266820) (lf 1044959919260631078) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248886993) (lf 1153022671488221232) (lf 17248886993) (lf 17248886993)) (lf 94566925910060)) (node (node (lf 99517413531813) (lf 7822347327737772490804) (lf 99517413531813) (lf 99517413531813)) (node (lf 130855776862350) (lf 1044923083876270092) (lf 130855776862350) (lf 130855776862350)) (lf 2072701) (lf 1035945570965700694)))) (node (node (node (node (lf 548883) (lf 1144040758115811430) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1026922976333217846) (lf 3825541159) (lf 3825541159)) (node (lf 1728659) (lf 855771899660582926) (lf 1728659) (lf 1728659)) (lf 140754603065534)) (node (node (lf 765696608578928779) (lf 1135020364117164060) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12148170899) (lf 1144030862041153620) (lf 12148170899) (lf 12148170899)) (node (lf 1720474) (lf 990895282181603350) (lf 1720474) (lf 1720474)) (lf 3424567)) (node (node (lf 117110136316053) (lf 8412553054010376405022) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100906021045) (lf 1022421579084578838) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498665) (lf 104464342827070) (lf 57731273498665) (lf 57731273498665)) (lf 3391869)) (node (node (lf 34636696838159) (lf 954862082686615598) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466157489704943750) (lf 127558584074344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859763) (lf 140749837156408) (lf 1859763) (lf 1859763)) (lf 139647037456430))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 125351037239350) (lf 15637815465) (lf 15637815465)) (node (lf 134704738771141) (lf 7969849201842958352398) (lf 134704738771141) (lf 134704738771141)) (lf 3195149)) (node (node (lf 81605370723245044522893318) (lf 139646433230876) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447573) (lf 9372081021903331885156) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364418639) (lf 1044923084815794202) (lf 69825364418639) (lf 69825364418639)) (lf 3522881)) (node (node (lf 963853893275631750) (lf 963857188119035934) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 124807321747518) (lf 8523341871) (lf 8523341871)) (node (lf 909355) (lf 17181179998) (lf 909355) (lf 909355)) (lf 8925855772)) (node (node (lf 105014031999119) (lf 1035941170838618158) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399365) (lf 140752723689542) (lf 14027399365) (lf 14027399365)) (node (lf 16980549813) (lf 17181409374) (lf 16980549813) (lf 16980549813)) (lf 126452763508790))) (node (node (node (lf 1630343) (lf 138546786975772) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 9371900854828492554298) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511432038389123694614) (lf 87970863104020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3277079)) (node (node (lf 10805715087) (lf 810734797835321374) (lf 10805715087) (lf 10805715087)) (node (lf 30239992635415) (lf 1022435872064864268) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876195) (lf 891803996422455334) (lf 1876195) (lf 1876195)) (lf 3178841)) (node (node (lf 14563877013) (lf 8412526040109193527340) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652528) (lf 1022435873675477028) (lf 175926021652528) (lf 175926021652528)) (node (lf 1958119) (lf 8560118003799113007142) (lf 1958119) (lf 1958119)) (lf 139647037456412)) (node (node (lf 11476983971) (lf 954862082686631988) (lf 11476983971) (lf 11476983971)) (node (lf 44535523106831) (lf 846758103201513484) (lf 44535523106831) (lf 44535523106831)) (lf 17248887001) (lf 113258758144078))) (node (node (node (lf 1384593) (lf 6442893340) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9371900865823608832078) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287332377) (lf 7010456384819777716246) (lf 53332287332377) (lf 53332287332377)) (lf 3227943)) (node (node (lf 12013707411) (lf 8486313008707584557086) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 140752723230734) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003056068993060733092) (lf 972878685319921720) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457381)) (node (node (lf 837756402512576650) (lf 927836087681400876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369576645) (lf 1022424879364341808) (lf 15369576645) (lf 15369576645)) (node (lf 140753462165712) (lf 7969849220534656024624) (lf 140753462165712) (lf 140753462165712)) (lf 1026915279751708679)) (node (node (lf 8412526037914533249156) (lf 954862083492184116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513262256791027728) (lf 140750105968652) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1711436586065690716) (lf 125353251864672)))) (node (node (node (node (lf 1335429) (lf 774706000279355420) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 954876376337989686) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 87970460450830) (lf 48933972254741) (lf 48933972254741)) (lf 2105597)) (node (node (lf 9887652990688889487364) (lf 1026937269984591900) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1026938369496318038) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 855766398881218582) (lf 68725987057693) (lf 68725987057693)) (lf 3277113)) (node (node (lf 954862087049461892) (lf 7822347315643144585246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150198964) (lf 1022435872735952918) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257893) (lf 108862389338182) (lf 15638257893) (lf 15638257893)) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 116553870131246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5973286983) (lf 140752723623998) (lf 5973286983) (lf 5973286983)) (node (lf 8389566565) (lf 972881985733853246) (lf 8389566565) (lf 8389566565)) (lf 963869285364187188))) (node (node (node (lf 565253) (lf 1035922479140667420) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1144039658134208566) (lf 3959791659) (lf 3959791659)) (node (lf 134705007206549) (lf 1153035863346249742) (lf 134705007206549) (lf 134705007206549)) (lf 3211535)) (node (node (lf 7600770206283894702214) (lf 1144040757645852700) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996881045) (lf 1022398488668962828) (lf 103915996881045) (lf 103915996881045)) (node (lf 12913153249393488019486) (lf 140750106083354) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211591)) (node (node (lf 1677910037) (lf 1035914782559698974) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 124809066578008) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859755) (lf 6789194542823244169252) (lf 1859755) (lf 1859755)) (lf 98959536390151)) (node (node (lf 855771900802154638) (lf 116554675683374) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638077641) (lf 1044959922079203408) (lf 15638077641) (lf 15638077641)) (node (lf 8523800679) (lf 972881979425620030) (lf 8523800679) (lf 8523800679)) (lf 139647037456438))) (node (node (node (lf 598057) (lf 927840484519739420) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 1026922976333529146) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211661586583) (lf 8117306064141126238228) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 11879456909) (lf 963857187447619614) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 1022398488803180558) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1044926383753330726) (lf 1876069) (lf 1876069)) (lf 3293529)) (node (node (lf 1269787) (lf 927836086473244716) (lf 1269787) (lf 1269787)) (node (lf 175926021652528) (lf 1022418281623388198) (lf 175926021652528) (lf 175926021652528)) (node (lf 16040911055) (lf 7231979452087373643814) (lf 16040911055) (lf 16040911055)) (lf 86870479077406)) (node (node (lf 1351717) (lf 1035926877187260468) (lf 1351717) (lf 1351717)) (node (lf 100949364644899552838074382) (lf 792721504743063564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140753864818904) (lf 1144027564110495822))) (node (node (node (lf 1646761) (lf 139646432886812) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 9298122896727891165262) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 855771900197453846) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3457325)) (node (node (lf 14161207443) (lf 927828389891850270) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 1022413882368851988) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798886) (lf 104466222415934) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539303)) (node (node (lf 51129237020685) (lf 9371900847131911159852) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753059315888) (lf 1153030368069730352) (lf 140753059315888) (lf 140753059315888)) (lf 1144008872278605868)) (node (node (lf 56628540203047) (lf 9371900851529957670964) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712329) (lf 1153025967607234572) (lf 1712329) (lf 1712329)) (lf 140754468896988) (lf 138547391594592)))) (node (node (node (node (lf 1335431) (lf 954849988058529820) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1026937269984591926) (lf 11342766245) (lf 11342766245)) (node (lf 102762974726248130400632852) (lf 1153012773601722382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3383707)) (node (node (lf 11611021453) (lf 117654187327516) (lf 11611021453) (lf 11611021453)) (node (lf 11363716796102272647188) (lf 8486529212276024311894) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2072797) (lf 792721505682587674) (lf 2072797) (lf 2072797)) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 8486430102297896402974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341815) (lf 1022418280818081818) (lf 4228341815) (lf 4228341815)) (node (lf 15638241481) (lf 114359947477072) (lf 15638241481) (lf 15638241481)) (lf 3408255)) (node (node (lf 88521357615247) (lf 138546787041326) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028805) (lf 1022438074846249028) (lf 7047028805) (lf 7047028805)) (node (lf 7852564533) (lf 140750643232836) (lf 7852564533) (lf 7852564533)) (lf 1035926879268028468))) (node (node (node (lf 1613957) (lf 3624255516) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 7896134307331279798330) (lf 11611234443) (lf 11611234443)) (node (lf 9003002017000365523092) (lf 747685509006147604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 1187857) (lf 774706000950558750) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1022407284762116108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555800657) (lf 1153025968546758682) (lf 53332555800657) (lf 53332555800657)) (lf 3457359)) (node (node (lf 5972893717) (lf 9371972897029367824414) (lf 5972893717) (lf 5972893717)) (node (lf 69823216607263) (lf 17181728928) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389500973) (lf 855787294299766820) (lf 8389500973) (lf 8389500973)) (lf 102263641554972)) (node (node (lf 10805821592) (lf 1135024762163740718) (lf 10805821592) (lf 10805821592)) (node (lf 14832771213) (lf 1044959922616074328) (lf 14832771213) (lf 14832771213)) (node (lf 7986798647) (lf 8560226106682844512324) (lf 7986798647) (lf 7986798647)) (lf 1035930175722176517))) (node (node (node (lf 1253511) (lf 1026919677798285340) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 8486529196882861523002) (lf 103915460010125) (lf 103915460010125)) (node (lf 118761685827734) (lf 103364025892884) (lf 118761685827734) (lf 118761685827734)) (lf 3359007)) (node (node (lf 14027202705) (lf 1134993975837835294) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 1022408384407977998) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 936845490254381104) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)) (node (node (lf 10404224882845128286218) (lf 1026915279751790636) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14161600707) (lf 1022425978204897318) (lf 14161600707) (lf 14161600707)) (node (lf 16040927409) (lf 1153025969352065062) (lf 16040927409) (lf 16040927409)) (lf 1144001175697211422)) (node (node (lf 88255274414894044227608580) (lf 7896044232040197341236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 130855844044998) (lf 936836692819181580) (lf 130855844044998) (lf 130855844044998)) (lf 140753059381432) (lf 1035944471454072916))) (node (node (node (lf 1812045835) (lf 1026922976333217820) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 1144027563506270286) (lf 11879686289) (lf 11879686289)) (node (lf 14564384921) (lf 1044923084547358742) (lf 14564384921) (lf 14564384921)) (lf 3457327)) (node (node (lf 1220629) (lf 1026907583170396190) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1022431474555158548) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608413863) (lf 12617777246) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 1279072873654419468) (lf 1026915279752134700) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 118211393151171) (lf 1022431476971077688) (lf 118211393151171) (lf 118211393151171)) (node (lf 974931) (lf 140749300285488) (lf 974931) (lf 974931)) (lf 102263507337262)) (node (node (lf 92370185240710) (lf 1144013269855109172) (lf 92370185240710) (lf 92370185240710)) (node (lf 14430150867) (lf 7010438366023221690382) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902529118) (lf 1035953265466703877))))) (node (node (node (node (node (lf 286731) (lf 1144039658738401380) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 954865381221548086) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 792721504877281294) (lf 14430134467) (lf 14430134467)) (lf 141304358887615)) (node (node (lf 10403045515) (lf 113256140750876) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 1026937269984690260) (lf 3959873587) (lf 3959873587)) (node (lf 14765670554) (lf 7010591492808599076886) (lf 14765670554) (lf 14765670554)) (lf 3424565)) (node (node (lf 83418980840616371656237060) (lf 7822257243650597011486) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846779546229620890) (lf 1022413882503069718) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1071983720075411622) (lf 936853186835775550) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)) (node (node (lf 34636696870927) (lf 9371972904725949218860) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486430125394151096454) (lf 124809066807384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 7969849224932702535736) (lf 2007251) (lf 2007251)) (lf 126452763508782))) (node (node (node (lf 1335443) (lf 94561087356956) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 1035945568885194806) (lf 12416524453) (lf 12416524453)) (node (lf 121510599237829) (lf 855787292823371790) (lf 121510599237829) (lf 121510599237829)) (lf 3293449)) (node (node (lf 81605370651179753903570950) (lf 125351037239324) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996995733) (lf 1144040757645852768) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825498701903) (lf 972865490777735194) (lf 69825498701903) (lf 69825498701903)) (lf 3375425)) (node (node (lf 118208171532435) (lf 8486457123895660675102) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 124806382223408) (lf 4228309023) (lf 4228309023)) (node (lf 1007725) (lf 120957017243740) (lf 1007725) (lf 1007725)) (lf 86870478536732)) (node (node (lf 87421577519247) (lf 1144016568389681198) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399367) (lf 1022435875957178438) (lf 14027399367) (lf 14027399367)) (node (lf 2007221) (lf 140751985410136) (lf 2007221) (lf 2007221)) (lf 116557292929078))) (node (node (node (lf 1171591) (lf 6442827804) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 954865382027067450) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 936836693356052500) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 5435957261) (lf 8412490003615593103390) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1022424876948422668) (lf 34638441930791) (lf 34638441930791)) (node (lf 1585320401323098192) (lf 140748495519780) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424597)) (node (node (lf 14563877015) (lf 1144008871808188460) (lf 14563877015) (lf 14563877015)) (node (lf 17047216286) (lf 1022424878559035428) (lf 17047216286) (lf 17047216286)) (node (lf 8523735119) (lf 8560081975002093977638) (lf 8523735119) (lf 8523735119)) (lf 126450682527749)) (node (node (lf 11208532131) (lf 139646433230894) (lf 11208532131) (lf 11208532131)) (node (lf 14765555852) (lf 720654015100207116) (lf 14765555852) (lf 14765555852)) (node (lf 16443580633) (lf 140751447769168) (lf 16443580633) (lf 16443580633)) (lf 1144016568860000314))) (node (node (node (lf 1384581) (lf 113254932594716) (lf 1384581) (lf 1384581)) (node (lf 846773498580074636) (lf 7896161339924160348238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287348809) (lf 1153025968144105492) (lf 53332287348809) (lf 53332287348809)) (lf 3260709)) (node (node (lf 1812127763) (lf 7822230222052832739358) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1022425976594284558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099005867797004484) (lf 103366442352696) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490145)) (node (node (lf 12550660251) (lf 8412553061706957799468) (lf 12550660251) (lf 12550660251)) (node (lf 14295802051) (lf 140752723427366) (lf 14295802051) (lf 14295802051)) (node (lf 17248886961) (lf 855787295105073200) (lf 17248886961) (lf 17248886961)) (lf 954857687928700972)) (node (node (lf 125906229502117) (lf 7896134304032744914996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 140748226920460) (lf 1712209) (lf 1712209)) (lf 14020088513050675347548) (lf 1135024762902249558)))) (node (node (node (node (lf 548899) (lf 1144040758250029158) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 1035930175722176566) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 936836692953399310) (lf 1744981) (lf 1744981)) (lf 17114710206)) (node (node (lf 1155085) (lf 1144027563506122780) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 9371972926716181774420) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 140750106050582) (lf 1810525) (lf 1810525)) (lf 3473719)) (node (node (lf 810731505810817156) (lf 8486340030305348829214) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 1022424877619511318) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621353597059530792) (lf 1044939577892864062) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3416479)) (node (node (lf 52228882882575) (lf 98962489376814) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 17181728956) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 882809993186279486) (lf 1728691) (lf 1728691)) (lf 98964972421172))) (node (node (node (lf 106501) (lf 954857684640038940) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 138546787385398) (lf 15637881001) (lf 15637881001)) (node (lf 119311307415701) (lf 855762000834707470) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 113810124972175) (lf 1035953265466703900) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 9372081023002843512934) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641437727) (lf 140748227035162) (lf 52232641437727) (lf 52232641437727)) (lf 3547567)) (node (node (lf 963857191877664902) (lf 9298122870339612098590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341855) (lf 124807724400708) (lf 8523341855) (lf 8523341855)) (node (lf 811051) (lf 6789149506826970382372) (lf 811051) (lf 811051)) (lf 3087237127)) (node (node (lf 720663361889681550) (lf 1135020364117164078) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564270277) (lf 1022435876628267088) (lf 14564270277) (lf 14564270277)) (node (lf 16443547861) (lf 140753059151976) (lf 16443547861) (lf 16443547861)) (lf 138547391594550))) (node (node (node (lf 204817) (lf 139646432821276) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 963872581281824826) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 1044923084413141012) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 11879456911) (lf 86865042849822) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 124803965763596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892579) (lf 936839992696242214) (lf 1892579) (lf 1892579)) (lf 3211609)) (node (node (lf 12416458905) (lf 9297969755648862617644) (lf 12416458905) (lf 12416458905)) (node (lf 175926021652528) (lf 1044959919126413348) (lf 175926021652528) (lf 175926021652528)) (node (lf 2089199) (lf 1153022670817132582) (lf 2089199) (lf 2089199)) (lf 774706006386376734)) (node (node (lf 12013854883) (lf 963869282075590708) (lf 12013854883) (lf 12013854883)) (node (lf 52232238784527) (lf 720658413146783756) (lf 52232238784527) (lf 52232238784527)) (lf 17248886969) (lf 1026933973664432206))) (node (node (node (lf 1646737) (lf 125351036895260) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 963883576398102606) (lf 34637770711055) (lf 34637770711055)) (node (lf 103971162662587912732344344) (lf 792721505414152214) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260711)) (node (node (lf 14161191059) (lf 9297969747952281223198) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 124805308383252) (lf 105016045559979) (lf 105016045559979)) (node (lf 1099004218327990436) (lf 990893083829436472) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 15944730714125) (lf 7896161321232462676012) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674949) (lf 1022425978875985968) (lf 15369674949) (lf 15369674949)) (node (lf 140753462165680) (lf 855780692532379696) (lf 140753462165680) (lf 140753462165680)) (lf 1035922479140667397)) (node (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712335) (lf 7674701295563557027852) (lf 1712335) (lf 1712335)) (lf 14020088513050675347548) (lf 125353386082400)))) (node (node (node (node (lf 1597573) (lf 86864505847836) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 963883575726948406) (lf 3825606697) (lf 3825606697)) (node (lf 51132995510293) (lf 1044923084010487822) (lf 51132995510293) (lf 51132995510293)) (lf 3416479)) (node (node (lf 9887652997285959254020) (lf 1035944469373550620) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 1035945568885276758) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556701) (lf 1153025968278323222) (lf 68725718556701) (lf 68725718556701)) (lf 3309881)) (node (node (lf 954862087250813060) (lf 7896134291938117009438) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150198956) (lf 124804636852246) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908967) (lf 140750777221190) (lf 1908967) (lf 1908967)) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 117653515976750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047028807) (lf 1022425980218163268) (lf 7047028807) (lf 7047028807)) (node (lf 8389566549) (lf 990896384243367998) (lf 8389566549) (lf 8389566549)) (lf 98962489376775))) (node (node (node (lf 1155205) (lf 1135001672419213340) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 1144040757645852726) (lf 3959808043) (lf 3959808043)) (node (lf 9003002018649834406084) (lf 140747018584078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 927820697673220230) (lf 1144052852273938460) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322458773) (lf 1022399588180606988) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690051161) (lf 7674701303260138422298) (lf 53332690051161) (lf 53332690051161)) (lf 3227975)) (node (node (lf 3825410071) (lf 1134993975838244894) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705567) (lf 124809335013468) (lf 69823216705567) (lf 69823216705567)) (node (lf 15973761194) (lf 8560081973902582349860) (lf 15973761194) (lf 15973761194)) (lf 98965106622492)) (node (node (lf 855771350710796430) (lf 1135023662652096558) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638143177) (lf 140752723771472) (lf 15638143177) (lf 15638143177)) (node (lf 8523800663) (lf 1153040264614051902) (lf 8523800663) (lf 8523800663)) (lf 954865384510095418))) (node (node (node (lf 79791760605869320014184452) (lf 954862082686615580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1035930175722487866) (lf 103915728511141) (lf 103915728511141)) (node (lf 118761685926086) (lf 1153018271562596372) (lf 118761685926086) (lf 118761685926086)) (lf 3277083)) (node (node (lf 14026940557) (lf 86867861422110) (lf 14026940557) (lf 14026940557)) (node (lf 3825655861) (lf 1022399588314824718) (lf 3825655861) (lf 3825655861)) (node (lf 57731139018789) (lf 140748629737510) (lf 57731139018789) (lf 57731139018789)) (lf 3342681)) (node (node (lf 32437673631771) (lf 954857684640120876) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475295280) (lf 124807187578918) (lf 21475295280) (lf 21475295280)) (node (lf 17114718415) (lf 7674701309857208188966) (lf 17114718415) (lf 17114718415)) (lf 1026907585519583262)) (node (node (lf 55528894341157) (lf 1135006070465806388) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912858267791) (lf 103364831576076) (lf 114912858267791) (lf 114912858267791)) (lf 140753864818872) (lf 963886877550231636))) (node (node (node (lf 7379454317793767374980) (lf 954865381221548060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 9371909873022863589454) (lf 3288719405) (lf 3288719405)) (node (lf 119311441764553) (lf 972865490509299734) (lf 119311441764553) (lf 119311441764553)) (lf 3522861)) (node (node (lf 12013756563) (lf 954849988058726430) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 124807187431444) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563297027211302) (lf 114361827065936) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211625)) (node (node (lf 1279072873654468628) (lf 963864884700430380) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 98530627489893313900199942) (lf 124807187726392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974965) (lf 1153035865627951152) (lf 974965) (lf 974965)) (lf 98964972404782)) (node (node (lf 88858040197222780681601030) (lf 9298122882434240004148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712273) (lf 720657313769357326) (lf 1712273) (lf 1712273)) (lf 140754468896956) (lf 138547525812320)))) (node (node (node (node (lf 1597575) (lf 86867861291036) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1135023662652096566) (lf 11879653543) (lf 11879653543)) (node (lf 102762974726246480931749908) (lf 846773496498749454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 1026938369496236060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447603) (lf 9298194958719975735382) (lf 103916265447603) (lf 103916265447603)) (node (lf 16980353237) (lf 103364831690778) (lf 16980353237) (lf 16980353237)) (lf 3473723)) (node (node (lf 84023517546404981246148614) (lf 9298086841542593069086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341807) (lf 1022424877887946778) (lf 4228341807) (lf 4228341807)) (node (lf 1908937) (lf 140751448309840) (lf 1908937) (lf 1908937)) (lf 3441023)) (node (node (lf 105014166282395) (lf 139646432886830) (lf 105014166282395) (lf 105014166282395)) (node (lf 5973352521) (lf 124807723860036) (lf 5973352521) (lf 5973352521)) (node (lf 7852433461) (lf 990900782289879110) (lf 7852433461) (lf 7852433461)) (lf 1135006071070359604))) (node (node (node (lf 122887) (lf 102258474074140) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 927843784262795322) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 792721505279934484) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 1140973581) (lf 6862963501421172195358) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 1022408384273760268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12986944728738600517712) (lf 747687708834709540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178833)) (node (node (lf 5973155865) (lf 9298194927933650157598) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866527) (lf 1022408385884373028) (lf 140200551866527) (lf 140200551866527)) (node (lf 1957999) (lf 140750106165284) (lf 1957999) (lf 1957999)) (lf 113258757996572)) (node (node (lf 10805821584) (lf 1144031961552699438) (lf 10805821584) (lf 10805821584)) (node (lf 14832672909) (lf 140752723837016) (lf 14832672909) (lf 14832672909)) (node (lf 7986667575) (lf 8560262135479863541828) (lf 7986667575) (lf 7986667575)) (lf 1035930177802911802))) (node (node (node (lf 1384583) (lf 1035926877187244060) (lf 1384583) (lf 1384583)) (node (lf 846773498580123812) (lf 9371972912422530613306) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 118211594469526) (lf 140750106034196) (lf 118211594469526) (lf 118211594469526)) (lf 3490079)) (node (node (lf 7674638256168252850316) (lf 1144001175226794014) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 1022413881966198798) (lf 12416622745) (lf 12416622745)) (node (lf 134705812644037) (lf 972874287273410608) (lf 134705812644037) (lf 134705812644037)) (lf 3342687)) (node (node (lf 102815008776339) (lf 1035922479140749356) (lf 102815008776339) (lf 102815008776339)) (node (lf 1017928977795809475) (lf 1022431475763118118) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 17248936145) (lf 1153029267886997542) (lf 17248936145) (lf 17248936145)) (lf 1144001175831429150)) (node (node (lf 99517413499043) (lf 8486340042399976734772) (lf 99517413499043) (lf 99517413499043)) (node (lf 114363102445710) (lf 972865489838211084) (lf 114363102445710) (lf 114363102445710)) (lf 1024123) (lf 1144030862511161428))) (node (node (node (lf 1812062219) (lf 1035930175722176540) (lf 1812062219) (lf 1812062219)) (node (lf 97318323159184) (lf 9372081009808703979598) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564368537) (lf 140748227002390) (lf 14564368537) (lf 14564368537)) (lf 3244337)) (node (node (lf 46732801187861) (lf 1035914782559354910) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1022435872601735188) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143297191) (lf 127555966599272) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 1302559) (lf 1035922479141093420) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 140752723574840) (lf 127007486173379) (lf 127007486173379)) (node (lf 974899) (lf 1153049059767681072) (lf 974899) (lf 974899)) (lf 113258623778862)) (node (node (lf 1035920284480454790) (lf 9371972909123995729972) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1745107) (lf 720660612304289806) (lf 1745107) (lf 1745107)) (lf 14093884496544902529086) (lf 1035953267547095140))))))
set_option maxRecDepth 524288 in
private def p25888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1642376c7251cf91a6e29d84c90b3a0a0c16b84db05321a2637686fd0d1119ee11a8ebe8c07180c28b880b0f121514284803d1e1620042648d4b0f5e16f40fa84f50dde1bc4379870f0e0a1bf434d867b0d1e3c4c3cf8f151e1a1dcc3fac2770fe93c563c48063006e00ec033827504fe09c4118823704ca0c2c3e24f1385060b5c1684f118a6615ca787cc09052e2fda713ce270b053c3601b803b04c208c411d87c51d7e1eba77ec20916c93ad602b8efd0131352e18d832d0c1a2042697c03b007a34bc6a684d71a951f462a685028c07180c75488108c07180c3e88d5f8aa20fbc2b64d33899200ec01e8d3309ea135c6af47f5846609c2301c603094e1fd2301c5470bc21e243d785b90672181438c871b0d4e1e2419c86031d6a15d2785c4cd1e15180e3fa83ef0fa20f9c3014f0b8b4614642734603894e151c2f08037007a0f1c7858603065a1e22785c48f0e321c6c37084c29e1311e422b4f078dfa1bb2311c7030c46015a770cee100ad3b8e02b8ee303b13c162ca853909920afc0ea84db0bd21bae37587050e213c0e0a280769e033bac77485d89dff1b34323c7070c8d3ba60a78ee88c831c243204efd8c5a188277dc6810dba18ea77cc0e302393bde1ba8aa69deb051c0944ef187120f92773cee71de22992773cee7063a28e2346c7050d191c0638287010b051b4638186d08c671c1c3194ef386463bc61948a109ddf3b1c34f462d8e1218b2776c1f5145d3bae0a88ee981b201da773c331066a2672772c3b30ba91fbe06d80768fdb1fb43f780769dc7198c310462580ae18943694ee18c461c0c36046658e06199276fc803100e01da76ec0d100ed3b6e6eb834e9db3054c03b4ed784b60c5a76ac40506ba0e12769c5570c1d3b4611e8239005916ae24d85aa9d9f03640e046cb8e0a1b2a766c1530456037403b4ecb8d5e1a8a764c68f1d8f1bf43794e678bc60cc47334ec58706140234cc7190d323b0e2f085ff0afe0b92760ce190e153afe2f1831d1ccd3af673c85369d771c3c3714e6b899639aa75cc5b50a8217f275bc58b09153ad613a835289e70dd42794eb38b120a3c21b836700593ac638d86a69d5f0fbc1f04ead876201da6e7c3ff0932122a6e5cdcb1b9d194e38386529d57189402b4dcb847e09046e546978dba1a5a754c54f0c113a9e2c384849d4b177c2db86009d47385c1844ea1881600b274fc3ff0909185e30b870c8c3b165430e870b0bd13a762f086029d3709040b583069d3301bc03981ba9d2f151c301460d8a9e183274ac5df0a7a09dc2f68e9386a63a46386870f0d513a3e2a88cd48dcf16e430046198c321b9a746c0f102613a2e231844a9d131004201802c9d0f059c0df4e85815e09fa741c5490bc216e419c85fe9d03154429b45e78bc2179c73fce6f1cfb17842da85410bfd13de26584f68be3165c2f84e7b8446087427441ff899e134c0ff4e6d9cda1c7a73cc4d109a600b273bc5b7095a17f273ac15f02c600b2739c5e10bfd39c62668cd49cdf398438c4e698bc208cc7344e6d8e0a1bc2735c37509ed39a619682770c0a397c1384e67850e0b92732c3fb089137261ff8dc88bfb17842fe4e63891e12122d5c5ab0be9398638d870a8cfb1bf433e4e5f8cfa1bf43904e5d817602e4010806b0255396e02581fc9cb3015c34a86258df6189272bc35b070d13ee02584fb03fd0b0e01d821d038e07b215cc2b90b120b0a243c0d90385027e01b825b013d0576202848682b70574002815a81df03bc07685909cab0a241804e53807216942d381169ca300e40a580769c8313f41d58e4089ff133c27f85369c9f071c0f54e4d8b4e0af2725cd05072e343a724c3a5074e0f0266ac23b0a6d33162aa8536997f32fc66a8209198932fe1078215197d39060258e409c8f012c11080769c8b03ac0874e4381d6052c0874e41840200ac1c44e3f809a0eac03b4e3d84ba38c271dc5a7058138e607582af021d38de12f8e309c6b0bc40b64e3381a606e2718c037013d198e38486629c5b08747164e2f829e0702716c04b038e0802715c3b500ed14be385861d0d321bfc172852f0b0538a6292852b0b060b94713c7010e0a1a72712c0e90229380e2f083371c0637a43024e2380d61202710c3fb08c6112270fc4630981387623d84569c3705840b2802c9c331c6c34c42eb8bc20a1c2dc82eb1bd217fa70bc58f0919385611f8241037f06fc2464e1386fa00b2708c49d0be9383e13b83529c1b0b5c1a84e0b85120b02704c4cd09cd381e32587030c6d381624784889c07178419b81571c0308d417446ad8e4a0d4c30dc61b0d5937fe1d785d49bfb37543704dfb837a33f26fcc5a10bf1065608c81949bef17b429582e49beb0da40164df383ce13341b784ee9be3166429e85e89bdf0ffc2454ded8bc237b26f2c5e11bca18743858de10d36185c38e8ded8c02180c2bb85230bd13786173857b1bc137ae25585e102ae12546f2861d0e1617ac2bb857b0c020b9c6f4c71d1bcf1c3c34d4de58bc21a6438c82e70afe18026f1c28505c93786174852b0bd11afe31987070d7d377e0b38ddd880a12326edc35b074a168c2d283709bb309dc2a4832d069e17fc6ebc6a71bab1c6c38c4dd38a7a17b26e8c5ab0bf1373e245858f060d373620284849b97122c0dfc40b081a00b20dec1bd00d606fa6e4c49b0909) (q (ReplayFast.packedGroup 6 0x177c6e946e7828a0b8236fc0491cb91b762f086e68d73052c71c42e98bc60ba226cc4c909b10406018810083b700cc0ed41d9806607621b1c03506c502560178094812f00bc04b4091805e0242049c02f012502660178098823f010408f411d80820472090c0410241046e020811a820b00c408240a5807e0292054c03f0151029e01f80a6815b00fc05640ab807e02aa0fcc04303f107ee02181fa83ef010c0fb41078062041a1b2c03506c9077601981dc820700c40814379808a0de21bbc04506ed0dee022837a8c03178430045838e36160a32ec71b0cb919be37d866e8ccf1bec33346318df618c231cc6fb0c711ade37d86b88cdb1c0c336464b8e06192a321c7030c851abe38186b68d171abc34546778d5e19da32dc6af0cb5197e374865e8cb31ba432c46878e0a1a1a363c7050d8d1a9635286de8d671a9435946d78d4a1b5a361c6a50d851aee35286ba8d631b7437c46818dba1a02338c6dd0ce119a636e86688cd71c2435846298e0e19aa2c1c6ff0b05015e31480568c4f189c02b46218c42015a30fc61f00ad3a5e2f08e9685cb178c17242e78bc60b9a2f7c5df0bdd17b62ef85ec8c0b178430244db8992136a26ec4c909b934ce2688d329deb012477a47d1899e1f42798c3ef10053b560268ed489f7087c27d4f2f843a396a04fc0d5013d39ee2668e7a9caf013472b4e8d80923a3273bc5471ced393e10e8e4e9c8700e47214e4184463902722c0391c893cb60418e3c8403012c1004205809608121c4c04d07110e36026838c870f01341c34385809a0e121c5c04d0715080e025820283d700ec0f541d389a6074a1afc4d106bd045601c8114822300e4088410f8072043a05bc047016d02ee02380ba8a0f133c2834e2580723892095c049025504b6024812c82630124098412f809204ba05cc047017102ce02380b2816b011c05a41138072044a094c0490251045e01c811689d3133427444ed899a13b2282c4cf0a09140e26785028a03133c28041e9807607a20f8c03b03e107b601d81ec83df00ec0f74371807a0dc26f8c5df1be113ae26684ea89df1334277401d807600720ffc04b03fd376e01e8dda9e5702cc794c0890a6d0d761c484d106ba1642793c59101f63c92204c535048208fc2c88407880e10240164f258a6a023473c44f58a8213d2791c5850ba93c762d185190ba93b162a884cf0a2e3b126eccdd9009a117278cc4d30a6a07b41304a9f8b6a16dc54f4c31986209ac6ae4dff9bfe129c2518a749bff29ec2568a9889cf168c6ff84e69de31164777c5870bb13aee2d284790bb139860128ef09bb3117422c835d070d35560a881c29a670ea41d7835e9a5f051c0a285d8998717542eb815305c1200e2a883e2900316941ff85908fff330c626829719e1007602f801d03d91e765ec8c4502ea342a3bbcca918f2060460947718aa20fbc2b946ed846a0cc473386a38d461abc3764719899615142de87188e731ce424b87a48ecb165411b870f866a1c3a386cebb0e191c660fa84f48e1f152437ec5df1cc11bce2c384510bb119e62ca85390bd3177c2f44675899e3c6230ec5df0a7216542f4870d0e1e1aa41a84603865e20021a6c6fd0ce907f669f8c5f052e360a02cc03d1e1607f402c84cf069a1834401877d17290d36754834280b307f42678603007a3c2c01c80370c3a1bcc1a6860d067e19e402c87771d620bc439686f595de2aec0b78b188cf3019403181b880b3016403381ff099e018c3b2867916ce07d43ce830b04fe1dc413b8b268cf3133c5ab8eb103ea1e7230ec1fd099e180c01e8f0b1e46133c37a45ff86ea2ea20fec603007a3c2c69786791bb217ec02c801500ce1df40fe83431e32357469985490bbe35542dc81f50bfe1ffc38c85390c39376633c803d1e16016400a806703fa3c64379c6f306520cb43bc46f380b2019c00a81fd0de634ce3c287870f1f14e42ca88008de7177c01c803b0de61e743d685a705123ac42dc82bf06160b546ec87708de7152401c803b0b6a39f438c87210e361bf435386f30f1e169c14482bf05aa0d423c7c7990f1e07d46994eb1807200ec2d38e0a9aab1eac2ca8f1c8cf319e402c8067002a07f478c803d1e163aa4401c05900ce00540fe803b007a1ecc3c58803101a0d0c3e38325099215142de81f51aaa34c411b84d71d7e3bbc27a467980b2019c00a81fd1e323aa41a6c03900761ecc3c587a1101a0c942d382890a8a07d416082bf06160b543ba823304ee09c41a68eb10cf11d960318039006e00ec033878f0b4e0a24160830b05e209fc3b2873904ee327461f816f17a934be301803d1e16016400a806703fa3c646978f238b323c8c2cc85df065a152478e85b905ae17fc6ebcdd706a13c8e3c287790f0e3c8629c8f1f8652200278ec7ab0f5a14e44004d2f80b2019c00a81fd1e321bd601e8f0b1d52019414a806705c2016400a81fd0f661e2c4018691901a0c9414182d7099215142de81f51a5e0b44284869109ea1abc37a4f1b846e3afa2f5c5df0bd5378e11b8de298a331440b78be69e33145c3e84f17849a14da78acc5117ce05bc6574f0d8a2e15342b74e618bd21a6673086989cff39fc6cc46bd8dfa1af23bec32d06461df273fc4d71b1d352e5eb816f193d202e38b861b069d20062ef8e7f0bd11bc622785908d37075c34d46ef8526) (ReplayFast.packedGroup 6 0xadc27081ec89cb40b466080b5071e2cb467a82b5022600a41b884e501dd40ce2178110a05b4044816503182020014048502d848e023c80b8d0900a2343c725839d1a0640b421784270f3a40c43178098a063023c80b8d09073a340c213842f0f3a311420780b500a6190c08180e101c631d4817c453025940b67258d0f073a340c1ad81d5071e40ae1b890298b4613a2813c0eb0221409604790171a12014c028840f085e109c622879d020619143188098a023405c8088d08a047164407b8ca0816b02d46849017873e341c1d190171a1d407e1dd879c816b02d468383a11a1e0e6468183931a0a11f41c7847f204102d60a6814718ea02d4808901e83f70b2c0e281faa0430d6c71c851506e1407e1e480511a1e392c1ce83d71a063434606818f07760ee45ec879d203701ec05380930c5a18d27e1cc4500a601441dd8bd90f3a01ec0818fc3012502d623e838f016a340c1ce83911a1e341428b838a816b406c015847d2032341c0a38c75029a3114071815319d201c402983b907760da43ce80b50c5e190c0808295052e07b466040b5829a11f480c8d0707720eec3ce8bd920360da40158025071e3d6c682814718ea3114071815319d201ac038805300a2024c04c807b048a30340f580b5198205fc6868297088e40760808fd10239406e1c7847d1eb6392c80c8d07028e31d40a68c4501c6054c674805300a201541dc83bb17b21e7423f837109aa138c66082970202191431886670126001c0ed5019871e0e4c1cc8d051eb6340a80bc5651a21405603d805300a210fc2298c75031e029c31b864b023a1bfc0708c45202710ac08850118b9a3442807c499090119560738159023a192c32a4f29871e0f245968393073e0e846828d091a1e013472b835b070a13e421f844f08a631d468683cf181a137c2c8900f03623ca405d500f807a014c0288f43010e03dc0bf80b7005a01ac06780cb0516072c66d8bd91982091c04a862f0c961bfc622842f0225137e26f842d06e1403604080cb01693b0e6ea8e191d85402e7398e139bd20b92203c4071fc6115c0938e12a01308940f65007844e07aa802c28305ae0a62801c597092217aa756c03d1d5906b61f78551035a40062e785709fff389c3814ffd8dd613627fdc57f05c90b061438a2c835b15441f783e3035a08ac1608cd51ff3184c1a14ff7818233727fac07f014d3fce0618c06835b173c267858507de15442b883dd0c2606b27f8c39f17693fbe5d38b6109e22ef27f6c41302053fae0678de09fd3189c35885109fcf101422c4fe58a7a165c2f44fe3880e11627f0c58f08b13f7e07d802c9c730e9471c4fdd838a07627edc25903d50b06067827e835b08ac0268343068e0b040d6853719aa0be417782fd04fe0d740318fa8835b13442c5838907c606b422c42c184560134034806f00e60e9413f82e10786335411d830b0512026c12c8e79058203ac1834fd9829a045a226c5bf064e04640cc83cd08993f5e73785ea883b118c07f83fb08393f560a1812e9fa704047e8c6410c913f3e0c08c0c9f9b1a1c14d4fcb8b3e0b5c1418fc981fe0a6a7e3ce911c193f162cb8f3c9f8718c43224fc181fe107a372c6e509813efe18785f69f7b03c409542d385ae0a0c1694273865608cc1394fbb8e461c5474e86010a4615dc2f74383870614027dcc33b0db93ede19e8fb58a923a727d9c5970bd53ec62d685f69f5f14ac2f74fad83ce0b027d5c2f50b213cfe2d88f3e9f5310241834f698aaa3da27d3c5991e793e96040802c9f4705040944fa185120c1a7cfc1e709d13e760fa82709d933b241684f9b899616f43804df38b5e37ca7ccc5990bd509ce051854b04e53e5e31186369d170fec7454f95850e0b9a7c9c147025d3e4606983c29f1f08841014f8d80da01c40dd4ebd82d605a417e8ebc9f17169421c4f8987fa10e27c3c367086d3e160ab82e69f070a2415e4f6589663d927c0c15509193dfe0a181289efb16dc2318dfd8c0237ae6fe84c0866f0cdc6f54e2987fe373c24c816b1c513dee11d83009ef30a242c84f558b2e118c7aa85ea9dc33b841f54f778a7216542f74f75811202ea7b9c23b1ca93dc611f82411d113dbe0428e309edb077c12f4f6b829e01da7b4c38307b93d9e2cb85b708c61b842604f198a2a3c627b2c32f1d2d1b8e29e85e88dc31b8c37086171baa3d8e2f785230bf93d860de8d109ebf0ffc21b4f5d9cde17a27adc35b07093d662f48f579d820b9a7aac7150c3213027a9c2231cb51ace1b983dc8a3b0d8c359805689cf1474273436d86da38227a8c08701653d3e0788f4d828a04a27a5c22b05c13d26313867103ed3d1e0a5810e9e8b0a141734ca3994611146534f43810e02ea7a0c0ef021d3cfe0f382ba9e7b14f42f74f3b87fe12641b784369e7316a47044f37810e02d279ac0f102d93cce24c8e9e9e5716bc78cc36f1c113c162d08e109df33b041744ee981a202e275ac49f0be93ace06d81ba9cd3127c1b84e618b42175a72ec0f1025138e61ad83888aaf155c3044e2985223aca700c02f1d6937de2ef8f049bc7177c6fb4de1808e3caa6e9c4cd1e311c6e00c8e608a4f149c71447098bbe3782273c4cd09cd13ce2dd84f28e0f125467d47058a9239a2175c33105d513d626584f48e07178c6f146ff80823be237dc22b1dd11be62f18e008dd3))) (q (q (ReplayFast.packedGroup 6 0x41846dc473182ce3854184472d9ed2213c423838320da160442285b70636180441e871f0e3a1a1c30b907905e21cb483b884c8e5b127c186830f0b4220ec6a0882720c640121c1c581108a16dc39687310c2a21340b38e151c2e0c2418d90771cde0e0a82cc0d91aa916062c08846a0af16e473945819ed2213c836905720b2210c1fe8581109a398c83f50598b0221348018f69109e41b482bc70b1baa3ae44258ec51082151c82b4f698c263aa22c0d059108e41b430a85a11f7e17d42fb848f061a41a44258eb90e3e1b1c3438d410baa3da423c85811085350641d88270a32164c42481d71a81160641d8827093e36348418f0b0a323c741b0906308c2106c2c08298a10720ec413884903ae350411381f0a0d319d47869081043e41a27dfc5a11f7d42062a685170ad941fe24f85eaa0fb10ec1df84388caf18e432b5079a0f2213483dc5a10bed41e60b39077a006373c42150758e3a185c24f85e889e7132c279412f828a04ba839c06b02513d767ae8e72a0e3077c82e5057a0ae17f2837ce6f1d2d17e624e85f8a0db128c83688449ba3126c6e8506d8956377c40b4cc5899e3312835cecb0e4a39ca78fc1670919079e0f3851920d621220f3cf1f0a7214f442488270b4613a40f3883b05ae20f2835c5391e3d3da616a86151cc13c7e24f8f1f10790e0e7398e7d0c0214fc2a3884b094621044228f690aca0e0a7b4ce7d0c02212c2518f69108941a606e827ea0cb39cc29682e4a0c707540eb84e91091164e11481f0893f127c42343d386ea39dc25687210d7a0f4a24fc59320c621342cb85951086419424f8ea9109d418e24f9059909e3c663088ea89d6b08d4172449f8b26127c38e8eb5109a165c2ca884310923c644258eb90946211423c90589d6b18542c98e10893f164c6f390691086418c4268eb5093e20ec2ce9065909241642e68f2a893f127c83250699bce165c2cf884d10761274832c5930bf241941868311107e419e11a8826a0cb15ec2c985f9061a20fc19182e4a0c71654424836f86de3c2a830c3291079417e19d8194a0bb0a2470582bb0296044282dcdd51ce5416679d8848a0af16e441e505582ce0d1a829c1671b9d41460aa8dcea09f10142c8504d891e37322f8c4910be1412e290805900ed03d607980f50b8f171c2c84fe382e6060480d4123804e00840918fe2a09303bc8115047852e0762822c389198a0e12821c12d208303d40798590a07f020406580b2801b003400283cd014e40ee1bb90398d7618f281bc42b2045407e80f861ea05b1054815c0e302094096147823f060d408e0a4811083f313c40fc467389e207e41bd86bb0ce5407e323811b02fe02ca1b2c62d0cd602541b2824509aa07c280cc5b109dd405e35d8650a02b189c3408278a0230cb418f832514253f0e1da83b300ea01cc17085a70ba93ca608d800b03ed392e0a781c29a0b0eac1c547b180de070a3d4c4bb1aed1e9e70c86a706a116b6202845689cb03c477a44df80e2070a227c0d31aa910b67ec81110b4e03ba210c3970c450aa62cc85e8816b16b42fc4079884210b42c840538552336c02980dd1a0e0e6468180d517b2033c606807b1e520e4c68290171a1202d468680792032114c80a8c75036a342c0c784b9123101e668682a919b6014c06e8d070732340c06a8bd9019e303403d8f290742343c1c98d05202e342405a83e309f20f1480a8e3880a70aa466d80531a060e741cc8d0f0ad2341a029c2a919b602d401e80531a0e0e4c1d08d051a1e08b471f4053807a0aa466d90171a1202d41c783b900a608b403b8049008e31d46068079081e10bc62280e31f8501e60258ccb071e405c684801f09be012463a8d0b0b9a17d42e98ce905961e9c16587a909221ec2029c03d0552336c05a838f1c9601341ad8077044a40ac72582a919b60e3c01e80b5009a01dc1128cc1045633a42278bd90772405c684805300a2103c2178c45203e0a5c08386450c62024c03c807b206e3032154c2a917b2404422744e18856108c242444f9a1e0e841ce8d070776340a214c6430c6d0aa680b8d09016a0e3c15490111a1e392c1d0839d1a0e340c1dc8481089e1212201c4e306e10aa6154902d198200ec13a80b5071e1384013801b01c240e41148077080630340688d070732340c2719025048a07aa201c01b071e00ec05a822900ee0384207808f202e342405080df080634141c88d03084e3f0a201c403081e311404790171a120e3c596903b09ca1e740b78429204540f607b8590a07708a401380290712171c28a8591051a07b281cc4e101c2103c15490171a12343c72583a1073a341c681842720723f0c60650398042034481bc3d7016d138620782a9205a330404790171a120e3c8088d0f1c960e841ce8d071a06109c3ce84e1043a40dc60683d70fa2395a81bcccb1a1e0e746818e4b0552311405a805300a20e3c03d84e504d63d6c1e480a90c6e04b43218c75206b038c08144e19c96343c1ce8d030742341c026803b016a0e3c270807689cb405c6848053087e114c6868c7501c6063c0818fd10dfd13860688c0d188a405c684838f07e23f0c7ad80e308a631d215bc1cb03d90aa68168cc1202e342405a8b2d09c210bc21184311a060e7468782b70b220aa408744e1a05a330405a8b2d09ca340c1ce8d0f02220ade114802701de) (ReplayFast.packedGroup 6 0x28c2598196a2fb16a47dfc6151f7d02d624e80b48b5325c429e8a8b0c2a25c429d8a870a7a2a2c2d48e10a0af14542dc8a1a9db30a1c50d45158a4614ac805434f948e08dc18f8ebf1d961c941a78a8d0a92415a1a7ca470c2608dc75f8e190d4e3b2c38b869f1d8e0c7c33c8a870a2a0d3c13a854f2219145616a85a30bae142428a871915110ace1158ed88563052c08b82b3056145ee2748370a2f3039c08f5177808204e4311517589c607b27f6c0e5027a05c47f65173843645c609f8622a2df03548a2516d819e3d428b5c6bf07d145a614b8106a2cf036c0e151658a66097a8b1c0db1aa9458606880b69c5708b4715515f811614da8aec28b00593cbe0e38f2ea2b706fc8acc16900591fbe0a187eea2af3fac79846f388ba1bcc22b515589a2133c2c5845722a70e9c1c35151829206e28a7c0831d6e43da82fc4b120bd453673c8ddb06b61644147802ca2971c4c78384dca29313442668370a28f033479b505f9f72417c32f8722a28b020c7185143866221b2398c58f0e61450604d823d011944fe11b82eaa27b37fc554513b8a9a15c289cc1590ca618fa862c0e3218944de0cf8488a20f0e641ac83cb220d40d609a90348a070e142818388a26b01ec89a508380e2420a89ac0bf012544ce1298536a22b0d6488a44b5897212d2898c03507323aaa897c3a900ed43ce03f90f2a25b172c077512b819a004a894ceab0da611ca893c18102b140f607c903ca24b0a54082512382a219aa890c19d207d13f627e8200a22f05bc88b511f87620dc288ec3ab0711446e70481eca233034c718511780fa024a88ac39306ed444e1178076a223054486ec0cd0381431609a90dd21893ef60cd8fbca21f01ec05f80a6a21b14642b7412ba08204aa306c6130c19442e1d48384a21303c40965107888e0dda882c2291c7d440e70390ee8ebf1d7c3ae80769c6f020c71b510181d6404a210c0450841004e009801b00ed43fe0e58292a1fb004400c80769ca7394c08842b181de0442150c2b105421642818c62d206143ee035806d053e0b82729ce5301dd147602283590a39044e08982a305661642281c5550a0543e61568e42a1ef021429b44038762100a87ac26f0149351610e8d44a1e70f3405350f1830209ac05250ef83023fd286ac03121a906ae0d58f50a06703ac81950ed80f60252875c1471f7943a60658e308cd700dc069807687b30f6429b436387220d641bb83630cd61ad2873c31f0e053b6e2dc832905ae3b6c73940b5862202d2872c4450239438e0728297020143861238094a02705348094e2380de388a0edc209038a076a86fc3fd08f2169421d50dd9fa2040a715c0dd1c551cde2c287370bf1436e0438e78a1b3375430050d7826a4316071811aa177135c5a24efda1762e841cc8bb4969f431477e8b4ea1ab3aac3228102a1a7020405950d1807600dc13250cf80fa0242804c4cd09a640223d8c0730f61433606480c115d1432e0a080e9022143260a481c2a18f052406981c2a18b08541078b3ea18700d40198b46a1770e841ce8b989dc707147714b8589e22e12818c6412061428e2c584570a620f745778b3316622cd485190bb16710abe15790aea183020405b50bf966a2ce425d8b32a17b193408e50bb8796110453350b9828642de0d181b8a16b052408b50b3823a3bfc23750b181d60452831c14120c542be26684d3212942b61eb8386a157135c59750a98b161162853c4cd09a608a40f650a5974610545df50a3965e105459a50a184fa15ca842c4cd09a216ac1b84737a10e17cc18890850e6d427626684d1084e0dc2842c063210a2cf239bc311210e17cc39b46b18d62189a39bc7371679424613590148e6f427484847338e661cdc03b509f84f608bc2b750898072422284ec06300ca070a84dc14b022d1a8e19a86a30e05423e191908ea133054c03b822b213142462c290911aaa176284cc22704c13b962c283b51dc9425e2568918a12705948495077896629ba3f9c5310b16133c0248047009a1fcc22f83e50fc641dc3e65095844e07b2849c1611cf12eee5948b23052e2bba58bcba91776111458b5091a10a392a847c329141542360aa908b8b161232844c0eb010639e2843c58b0909421603680d901a6374a841c06d038541fe2158fd8a0f305542455077895a17fa7cfc5b11f3d1896312846ea0eb11c435b86d2a0db073c149502f828e40ba831c0e9021d3e461ad837088ab11542c84f2b84420802722c0e9028204b26a2c1c703d1350606a8e30909309bc6a24505843e08b42824301851e08fc18048278292043a40bc4ef04523822397c1291bbe04b21b3cdcf0932005c144858f0b1238a41b3843d0e57053472246bd81aa03741e145818b8a1642294c0db1f2113de1fb80d3078913ce60a8c7b031a343224fc0cd1ea111962b1853687ab0f5425984a711ad0f5646884ab13550f4e0248047036d0e0e0b38e170e610d5611f8ea10909079e2c088451ed2213c1c188170962079c42681bd0c2a34b20f3c49f1ed2213c1c18817065e160442285b70962180438e86170dc6209c392861b0e3e1b2c3908ec70d7a1cbc39590750a4614a429c8849099a33542a68551109621040f383d306ea13cc27b83d50a120e8410780c31e56210c1fd844908ca40541aa472d9c2a0c1a1c1cf69109e211c83683830e5a)) (q (ReplayFast.packedGroup 6 0x19ea34ec27b0d3943c62cb91f486cf0304878401f803e0d9a006c3930019048e02e81228c0b16dc302501f8086407a8a6c04d229948de8f680cf036948d66938c4d02ea2f8a168c28705a23c6a833c23720cd48ce1f783dca46308a415c522f818e3b82289c51309d548b68208128a03b038c80e522b846e0b927abcf570bd548a637585eea43b08e472d50b3827242ca2d9c5b3086e10e41b5921ca44f198c37b522587f21232911c493098148862538e96a43f0d0c0d9521d821a01da90dc3610879126e24d8dee8c0b151c2568604a427152490951d9850e0cc48ec5219849614da909c547135d44fe2a4913e87031014909838108ad485e11d827ea42b14547ae5213899e413a753cea70be948462a891e285331a1c14c520f852205a41814fcd9f9a1c421c0c28b1c2e0e0470d509f846a399a34ec22722ca427a168c1f50d3a1a34168520d804e05b2905d04102613ebe6f386171f5e0b92904c4e508bd462e1f7918aa40f12746e6500b866a152411b900aa3df457c0b64fc58df23f12832cdd51c324192387c2350a7a1c3a77ccef90bd50cce19982a8a32347bc8c85205834e0f7a6f2c3231bc947c60b3815c9d830d0430546f99d821be28f5d1eb23e2296a152c2a50b213e7611982771f39480e6eb8e7ca3cf15248f35201880a11640d48ddca3ff0ca41968998a3fb0cb48e5427384ee09ca8fdc0d31c9547e62a883ef0ae1476628a917ea3971524739509787de472c8ec5077a0ee12c484b5077a0ee24b24d5c549135547de82d870aa3eb125c2f551f391563ddc45351f1a3d60cbc48551ef865e0cb446b51ed836a06c404380b69357151c4d551eb86460c8449c4fd78a920cb47eb8e72a3d3369c6ce841518bd479e29e8f5ca3cb0c7c4e351e3a2ae1dc28f0c16b02d239e28dbd15f236d477e6d68c29031e323a8e3d1c70611467e19f8167233d477617b8536a0bb0fbc82e45a9846e16a475f452787f6149a8edc03d006e0f1a8ecc3ef0789475e1f783c2a3ab15ac1e14fd381c604d47e951d382a207028e8c5eb239f1a2c38b51cd8b163a028e5d0c107c114be13a85708a4f177c18e82870b7e149c29785e8a3930e8c89451c784760c62182c309060a0a2418c51c58b0e176a5f0c16f17c1470e1788cfaa38316242ed51bf9d821b8a72cce5905b5141e025804d0a0d19be0fb866f0c9946f607f815502ed46ee71c83dca3730d2c6854fd39fa6046a802ca5d1f3e277a20fc031006a107a7cac4cb1f291a2634490048ddf00a401586eea36f40f40b64e278bc60a1c33d85bf1c4d0ba618f823705d11a2634484dc902f00ac1b48816a307067c0dc4f958b761c0263ec28b1f29305e6958c17031e31f27cac23923051e9e3d38f94a36b00ec01b82669f5b0094014816c8b6316c47d651b380e201ac13f51b1845609fa8d7cc77031e30428d6c17519f546ae6098c79031e349a8d4ccf118e2063c60451a7987231340c78bf6a34b2f8c5e3818f179d468e0a59026a34308ec144830b060d3dce1858f72a33738548cd41e38b62078a8cfc3090a66183a8cec93f120207d446e519b9c2e0c1a8ccd00510e932761d78370987f30fc67044e981fe310a0f1ce0903c613a261fcc3f02e232728cbc0d72289337e676834b19bd465602480470369464e2c782f509153a861848591207a05ac7505191a31e0cac193899ea31f237c19289029cf739ec1004ea380e2088408882be9beb385475141e383c637d240bc4ef102e07a28c6c32f09623a928c5c5511e620f7486091899f220f0a82ecf3121820f12347c2890d1e03ac705900705791a3e144905d03d601c41138111057909c616882710cfa1a3a7b6c2391ed9281e5038323063a2882503ca4d0652281a396c1670e59461e2dc8dd51c3239cc2968ebe8aff19e43858e191baa165429c8f5905d215fc2968e7289b714e42ca84daa30b102c242518383be074a8c0c2370cf23b0475f517f8bd21c2c70c83230b723afc2968f5c8a371c2c296851a85530aa476087029f0b0a147c24eb5850a3ad2226c4af0899412e28f904a8a3b0e4428e41138296044a1aac24106a919ce1cb86729eab12447aa4f7d89463df21aec04d06b9399e2dc8e66a2e70e8c8b94fe381863f8a878c07f21e10036061800c824701940914fa381d23e8a7d8c2871f6145a609d91688fdf01243f74df9893a37e2871c13b21c5453e1de914ea1e7030c87950e1818a4382872c13921c943b606190eca03702fc80d502d827240b20fcc20f03f1411e1099046a0430ec4810517d89563ee28bac22922e940ce0a6903289fb088c27e4fdd84123f728aec4971f893f6e1128fda9fef030c7fb4ff381923fca79dc5af1e7513d62da84f48dff04d437f50e9843e080235cc0390d7120fe0f3883ea1830204874509d8292409a7c8c3a51f2141ae06590c0a0af0ebc84e4f5b874a3d6a72bc3a51cad393e01d8e4e9ccf0cc48358e669f6308d419882e49c0b0a348ae45a99d961c5c2f5451b9c320b921b6c51b06d90d3e2d48e05069e2a2a702ce051e322a3276cc3111f610d3e4da834f143516a62d48e05151a153c8be8a8b0a7239c45434e059c0a291c76c832320ad38162d4823b0a4645f45458539150e13347408a690a323e7c4f685991ce215344da8a89065a16d4739871d0e46185c32f85eb1c0a0cb40aa81671246) (ReplayFast.packedGroup 6 0x4c87e8059005a44bc4078b0196ce13c45d64a918f922f142e88b870f922e343e4822116ca2e845de8bc5099e49f4949909b15222c02949c58b0b0a10ec21b82ad0be60c6293ec5310f9208ac2b88227177a2e842c585350b0a098493e83bd086d49f63e4927d21362c0293ec7c904422d942678a90a1a314d4868853100ee09f42b8927d04bd2e1e3e4929302962e1a949c7c909a6133c1008b65177a2e842c58585160210ec548c415152226e23c6c7b5101e07d43c64b85970a2d5a84dc2ad21352e1e6e38b8c96a32f145d184d716a1058e0af81631cf12bde5c38b83082a2bda937d26f16e52a4654881f514414a2e0ce848ca4f3069471747c9a516173c117929305c24a5c3e49279252b267c19388de8f934a5c11785cf25260b849458e750f924a5273ac5350b1a134c268878b133e1e3418e89a71cea0c2294bc5cf172a4a2e2e7822f06860d1c94982e1252a067c72591a125154a562e78b3ca527053c59e5279967a1f262e7853125261f242b991b181b6392a3e4c4cd05be173c8d880d90e6e49e47b9904b0f6a204c8c087c8a52701bc72550a58b9e08bc2c28f0121494a4626684d324c94a3e26684d11cd20f12946c6170cf1429629885710b9e15ca581d0a516054a2e29891b12513036c2b9528795762c9c1238b22a50b087c0ff528380ce018c13f5271899a280c9388b44a5032da45a1824715852d061098217168149fe2c285db0aca176293ec03b0a6a098c0f280d700ed49ee26784d108a60e2293cc27b04fa3b7a93bc4cd092a22c2217c42f24d149d60a181b8a4e70f1406a82b29017202c33c50aba1562c8a938caad03ae262a914d22909b149be57a841516d92dd65a88b75048e2b4a936c22303fd49ae2c5858d0b0a068c0cf8f26a4d30ebc8a45267899a134c12b9265844a07aa931c5850bad49861d683c4a1b703c486d525f8932373c1e09197078d497650188b701fe2a4a92dc5330add46c606c91b09dbb0ecc76e51c7a38e0c0a92ccfcd0bdd371e15682e09b83147c2908076986b30d41e88dc09b87371c6e183cd186d4956202845ea4a710148ec4eaf8aa201340238eae8aa7154c283521587520ecc1ee4d2b9a5613c468a5205a30a386c24445018a2e1402882c03b220940be1d4902f08a600a41c24f138b720ca47894e0f865a383a8fac54904ee3b6a8ecc049009a117a8e7c3291cf93de62d38f78a33f165c7eb4fc98b323f248e791f4a0e339e42d3859108160ffc838802c9a0f12ec683517f82ce385c8cf512f809a44ba8a3c49d09113ad61918eb4a22708d419a905b8a921bf27fdc3a7071116ee2bd85e88a8716ec2a142d18b7a0b427c2ceb51bd2181279fc59522fd384e19186fd8dfa3cfc2bd8e129e7f39cc2bb86fc9d230c847c2452d864614b2735c22903d5383e2a48e0f1d221a9c2bb905a8a87150c73545b18616468414485b11e7e37cc8d14fe5810600b27dbc3230a37145490a851b0bd13ed62d3803b00720afa751c21d1d453b4629b8ed123153b8e0218ee285fb0bf470a4e918dc63a447074f198a52392a769c1c904853a4e2608197091e41e273fc24f1a8137f60ce91469a270c8c7ae4a638426136a530c601065e0ca440d4a5786fa0f7236ec3290db929461968fb4949312ac7db45f18a7217c2520c3291cfa1ef2296ce9d0c0214b47fd4a0f882a316220dc3fb083526968b2857292d339fc69e490f891a069c798441b88c6106a2bfc3230afd21fe74986788f8316e48ec47bf82ce468237cc6f91fc91a662a48237066a1a64878452f87ce14ba358c4ab12d1139e2d184e6853b1a1c14e44e78a9e139a287c6b10a1d1ef652b8f331492269443f8a630f821efc4878a0f0f7e243c3de8a611e66292439186191c3e481c5284969865e37f243fc7bd1e3229823e0c7bd14c21f0443f861114c521fe3df890f0956295a3e0ca570f7e21fc48747bd8f7e243c52b87c10f7a21fe25484ab24aa29023e0ca570f7e243c3de84ab0c26298a3dec87f1e66292452b84910b2e17ac38a86590f7e243c4b48a510e1637546ee815502ee05e47d687170c3618640de87c10f7a130c260846108d611b420a80c72226298c2d68d13074a0e1c1a08ed2a2270cbc7b2835306a2085c7704fb9810e3cd2507cfb9141d40161ee8f3d87520e2270fc4a51c3d3b362528f549d2f021c0b644e78a32443478e84e70ada3b342eb4e1189663a5a52ec3b522251efe3df89df8b42185470849a5892621fa3dfc7bf14a229844b4ca571ed2298c25189691e663d9c524496993be295a3dfca5724a61efc4d28f6914c6129c4ef89690e1637542fe85b9141d25a64b48a4908f23ddc79d8a5c93bf125443f49698922165c7bb8f3d14ba25a428c8f9920091efe79992070f7d1f0e0e882928f7f29046e68ddd14ae298443f816502aa123c3df87c32126101452490030e2a19640bb80ff13be169c2c88e0506fa0d7c22f83b92409495e73791fca4ab155c5315253a40e2982928c3fd08f211624d2c9a50a923da4531524f843e49360e68e5a9dc708247714f298c9619b4794524b80f60292924c25b22dd491e24185909a8b095c6a25245875e00f402380cf0565490e6bc8c57082a35ca920c291061148fe79989f49f4f158487b42999f4e075c14c8710a47b136c3758f76a477038c86a52399372460454751bfa37e)))) (q (q (ReplayFast.packedGroup 6 0x13344e481db0a62134c2c282c5109e1a24735857107ce19e438a86190bb611844e38495098d1a2614e82c50d12213c4a384191396133c269820503b616342c282bf01fa1a6c37b878d16d62d4c1a381a305962c1a3c6c947109e03f437b8149099a272429886790e2a19640e189c701b612542b8817d0a12091c91e46f7899a272433c87150cb2271c24a8b271646091c0be469b928e076c94090c716511a264a384cd1392076c26981ef0d122642162c69b053a133c2698205058a076c122830b13220b5c5bc8b6916aa0d1c178820b163a1bdc5848b29034a2b8406083671df609e237bc1a316511a6e14e8419139613344e485390b2a162c4d382871f023d6220cc615058a10641868343172914ee0ed92628a2306940de44198832076c30a8b7e88330a7416b8990858b2e041a181db16ee106429a858d060e0b1416b87a102c606f459542c58b1a14d41838b770832133c2c28fb505760af40b18e2d05891066024804b08310b167d18418853b133c26982050a220d0c5ac81f503b62de416b8a01053a08dc2668aab05962c34162858d0b0a48ac34f834d0d362abc39b898904ee14ec12481d5057e18542d590ca8d37133c26982050a220d0c5ac84cd03ea2aac8c0829c8d130b5c0eb8b428a23422c26784d3040a14445ac8347033e2c92288c51103b6133c3c681f5101a058c1a38b7905962cb458681431d9d144626785110f1a07d4406908b02c60d1c5968b6b093e09ac5714511899e134c1028b5916ae0bc4845441996160b2c5ab429d8f7a07d44d3429b80e601d417041db83b60a6c14e83a50c2a421214ec29b03b62d343e4858b099a13442c2829d210a45247348dd10a220d5c20c85f7829e0b840368e4a8a23076c266873706c2133c51b8aab131214ec2888a010b3a075c344451183b6452426684d11ba239a4842858b0b0a106615685d108710a7614d81db0f9216141d786150ba90a6e0ed8b4d0f92133c14e8aaf053601bc1d28e4b06ad104637b8ba486af1444598429b8f92076c14e88130822133c5578b4d05362d3c01e8531229210641dc8433077e0d5c2b886fb166a2ccc28885f7100a0f2472b4419899a13440ed91490f920a7440984111472133c5578aad053600f45a685310b1614d42c2843902963c8c20c857107760fbc1fb8261070e01dc4c582dd1406075c34d8b3f09e22d2220cc56b0831104601e9057075e14c440392730ae10a763e48531053a10442e8856c8823076c14e83af082200f43e488078a620fdc15985d10add0a762088b4d0f920a6c5a781db007a14c426684cf053a0e9472b8f9107920fbc2b886fb06ae2cd420c8433077e2ccc402cb23164a00cc0218aef157604f491744198456162c2c283c508720354728435786ae0e8c1d08bae86af3fc45de429d8822106414e827505aa133c2668aab0cf21c5c30d8356853b133c2668aab0b2a28dc14d81db0f9214c42c585350b0a15c41d683b9229210e41dd83f701fa0984728898905ba1b8c50087110506075c14e441988222d343e48419100a1bdc1fb8e4b0a2120165a687c903b614c41f38571100a1ec42884805807a1bec28846f7976a13c45af45ff829e121a288cb2509e22cea20cc1db083214448a4441985362d240ed87c905aa14c42c58535099a161420c822b05ba15c45b783b9077610e41308ac901fa091c4c3895112c616541418fcd0cf1106620884188bef14c42b886fb1661106620c851180de392c59844198b16161424c8dcf0872422472883f7078910465a687c90b16133c024804d101e1fec20885d108b63abc3f587d5094217fa208cb0117890a6e14d90af05562e3a14dc2270ba2134c26681eb0e6e42bc15582af03aa076c1b08b4d0f92133c16f829b082210644098aaf14722aa486883ad074a3fbc4e581f516be12ec5b144198a7216548a58f7688231cdc2c58585091e10e457b429b89a6133411381eb215e0aac0ed8b4d0f92133c4038aab21a20e945c28b8c83b717dc0ed82ab215d076e2fb87c905aa14c42668b45146a076c07e82ad16ca27fc11582830ade18545568aa324ee16648e8829a83b7297c2e88a5f099a2d1451a84cf155620145a687c9169e430c2fb8a910b16161421d8a8f15462bc45798b6715622bfc20c841708222ee42f98aad2006144438886f71f36198c14181da96cf10542368fe9017a392c5774af395e22be45cd813d1fd202f47258b2e95e30e741d18b9a83b72d9c57881db16c210545794b67968e076c5ad4b658296371a5a6c4cf09a63caa5a2ca911e3242aa57bcaf7113622dc24888ac95ef2bdc546849715512bde24a84931525297e2fb87c90a6215bc933856d01ba08ac7e184cd1e46054c5a88ede8bef1f242c285f70baa2a4429a858d099a185457b814b055e2d94170820704560884721825f060e49c45c18b45169a166426b8a35130e46fc52f4b6595ee0abc54887c9099e134c14a82dd04022d3c5a6cb83168a2d5c1ce84d703b6489c2884af78bee2a442c5858508762d9457b8b6695e32d3420a8af096cf133454790bb17052d9626684d316ca15ac7ed83c296cb17dc26984cd044e07ac85782df0076162c2c2843b0f9214c429a857104c6035c57b87e107ea01da2fbc7c90a6217442fb83b30ad917de0a98a910f9214c426784d309a216142e8856d0ade17dc11580dd0402) (q (ReplayFast.packedGroup 6 0x2b1c12381ec8007036c2988003229e38c2001cb6d08422d1c15e8b1f01ca136c5bd813b003a040432286670c822344267824503ba3f748238b5b0006217c214926d174110a626d8b7b027600c4285878d0c41108615e8b1f01ca136c5bd813b003a0404322863101fa1334269859d03de2db412281ed158e09745c141ed80fa0314048401d857a2c7c26d8b7b11a204ec07e80310b16163426684cf09a613442c28297168e2e0c01d859d03da429c00e81ef058609745b68075174209145ad8ac7018a010c867862f0c4610843498b97215a3c9a15ec4db16f613342698b2f01b60af414a8297168e137c0f642bd89b603f42c68585057a0afc4a38b7b085207dc4284429968e2b1c29a8b6d04c2091c41442bd965e251c563899309b62dec468813b0062133426784d3057a429c0f782c3174209145ad90310086188442f850b10b90af65978947158e264c26d8b7b0276272457282bd033e2e4426c8428857b272457284db0b1a03f42c282bd165e2dec4ff8b0f100a3f4c16487c893ff036c93a49c989b6163407e8585057a00ec5978b7b0276011c0ce90db173e2c3c406901d03221f263e48b90928f2cbc06d84db01fa16342c28947057e3cb415e4993817e2b944c5c19d093d251e59780db01fa162c2c283bd173a10f48a288570e6e2184248885a91a3086c10b8ba10ad22db23e4c2f10681136e59791b109b517fe03281a70251136e5978e4b0bfe2db45a68b5b0f922e4413484db100e18b4031805b01a603345638ae5128e01ec048816f163e424c5728b990a622e7c1f18193079e23423e4c0fd0f92018c02d80d3019a49ac0de47c9829e2d345ad85ff16da082c40380430f9200c48c181b9163e068c0d28b0f15ca04d47cb83669313053c8c14947899a134c1228247200e2d1a407d1770c6d17fe2ff8b2e900f2e6406480c3018e2db45728ac7013e2e0a26dcb4d09b517d61c7858d099e16142fa8b9a89b72d6c26d8b0f026a203c0218031128e201a2fac395215217d24a3c0bd0c421f2406d8b2e8f931f245cc480789b62c3c09a80e30c92251c0bf8806928f04744068b9e90ff18241a347c9873e3bf42e98b9a89b714c43e4887f09b615c243fd1b1165d1f265d1814516b6010c01885cf0f922e842e8820f173604f4310887f0ad62e6243fc0c701862cbc5638ae5034238ca407c20f09b62e82406c43f099e1344221844717363cf45cb48079c5e2cba402c18f173d1ef6021820f0c41136e2e78ba288532b940bf84db249610a408041f795f24a145ad858d099e161416a81f70b3a07d45a382bf052e217a29dc53b05aa161482c85da8a77159c5d141f783ee04fc5979059173507de29d81f7100a083402184cd09a61ef47ed9009158e0a540178e588f7b010c5a390c3038a3d220fbc1f705962c3c07487bd165d20165d185670ad63bf20fbc1f7165d1f26349856717411a4e1c78af1072e198693d8b9683ef0b542ce81f7058e2e441658b0f0c53036485c459d8b1a161493382bd201107de57c813b041a2d1c0e2829703ee18a434982da8a77083405e859d168e07143c68b6d0cc22cbc314853b03ee2c3c1638143216e2e423c6c0c106962cbc57285118a222e42330c6930b3a2d1c027820d165e198457280bf158e1e346a080210f7a0b6c14a8297104e2be23dec2cb058e2c3c5c88143034604a23c6c25b1705198659786610b3a2d1c0e280bd0a6a1634023878d048a1cdc7ee9047052a2be45c181490d361ed618a81b9034a0c223c6c047165e1a4c2ce8b47009e02f410685350b1a1e345c882c705b62e0c14a829715f21a6c18483128f1b162c0d28f51091916762ce8b6d018203145728ac7170619b612e90c08b3b499c5c1409f8102027a26dc08f09b616740cf8b2e8beb0d745cb459d81c22c7c07280e715f22c3c01c80491e4914ee10682cb03ed136e5728b9109b201ec05f817f09b618dc336800b099e134c1028b5b0a762c3c07380e3059e2c7c57c81f7041a08245bd86b9168d14ee5728b9109b2038404780490a762c7c79280e500722be229dc049172214c430781db0a760ca43bc453b82c60c8c297c3291325136626784d304de136226dc4cf09a643d426cc20516b50a762ce85991309076e14e81db064a076c18d8e7525291066193831d12250b162c285d70bb205346e0429d933e1ecc3da81db063614d42c6901106560c240b1890283b7076c298858508320a7459e85d92512355214ec419171e0a7426c8a3903b610642c285d9053a1ecc2fa84db045a1ed428f8eeb20ae15a4933858d058a053415f8bbb13b1136e20c853a89b3133414e8a3504ea21fa20cc4190ace14bc266829d146a185451c84190a1219e43898f0709b607543da853504c21364844908a89b30a7443a8535099a28d430a8a390832142433c87131e0e136c0ea852f04c2023c2ca853909b20d8438b861b0e2a19640ed858b0b1a16146fb89d906a20a5c2e6817d0876125c510452f853a258c2978277133d14be266829d146a185443f8a3888330a7430a8a3114721064266829d146a28e42ca853903b616142ed84610bde1c5438b86190c3621d42988495098e14bc1a94419892a21d2162c6bd078643f404f429d858a133414e841904ea272443f89ca8def10bc2ed469b8072134c268808701d600b2344c2f106290b1614e84191396) (ReplayFast.packedGroup 6 0xdec03f8ab7159e111c32a450b87760dcc298858b100a066c55b845f07ca2b3c2238884815b0eb48a4840f0776028401e8ab906f601fc05686370c86192c3c68ab700923c9407080e902062ad21bdc189159d02ae1b980ab017e030428583bb0ad22b02055c37306f618bc31b91350a160ee406d83bb0ad22b0440380ab101b05fc315480784d649b455f450b87620284298850a86f70ec41b980a10a620dec0bf901b100e142e1f08acb077e004c39f866b045a088c2858b7104d62d7a403c3bb0aca2b4a3c6d03501ce2ad4872878c86f70dcc050837b0a1620161dc80db0c551e362178acc8c57004c0dd450b8a620f84420437b876200f4936837b16be09ac2858b7086f749b41dd856906f600bc55f826b15810dee31580db24da00fc5a9877b16aa085c1bd91d316c11dee06d8e2e8c57036c01f826b0ad218ac7178b688c5708341bd91d316e50dee1ca9170825f2ccc1d683b90776452455d802f00f602fc049901b0c5e18ac0bf8633015204bc9368b2504d615a4593412f8c861abc207803f16760e5c3bd8b35085e2bbc81a8b05025e2ca409d821b0c4504be5a68b3b072e0dcc1ab837b087e04ba3bdc397007e162c2c2846122e610e459482af164608548bb8fa3160913661b984db014214c41f383e109b21dec0008b3706e6133426888890f1a14241d88e690f931a4c446478d899e222c2988357250a15c23bdc0010ef60efc843477b8002136c1b9853101420f9c1f0908b078a415c2c584570bfe198444247358142198a34dc05d0385198e29884cf0beb0f8c72b4013807a162c039807100ba01ac0a8801322910fc629a808d007a162c2c684cf09a616140268e391e4a0f141f885f50376049c203842f1e4d17d60a8812289b7136c84540138b66162c2c2836b08720524009810e89b7136c2fa86630b1600041df84848cc700042c585850cc649848a4843922c60f12331c0a1000214c426783b907c6395c0b1842188422ecc1e68ba882c7000482b84cf1cae162c22b85ff0cc20ee453786630c26058c0ed46938b2a1a4a0b1c001007a058a349c5392451058e2678a730a8216d42668a710f9618540de8a7502c614e42ca8d131479198e5db8bc309762efa330cb170cc211042218b108cc32e9c2238b148bff050c7de45f589b6028400085310b16133c59c8aef0a220f8c5998e57079e2cc48439057166a42fc22b844114dd07b602480f103d914461dc8b370776144229dcaef166e14460ba8aba8a17161411685671e02017476744df8b161334268858520fa447a26dc00101d6136c219908689b74524039811089b3162c7314429833606ea210c3cf07a22e920acc65702b10e262c58049009a116a1b3c2cf0ef50af60238fa4803b0a5483140018b1612140008af9003a2cbc0fbc14922cd0406023869a8123133c2688ffa80df162c048401d965e04045cc8b9f00022be4298858b099e13440a481bd038605fc03780cd211a2b941f18b1f079e0e1c00e8b9708be2c3c2238a6e82032e645cf800115f2162c25d8b9b01234404246401d97322e7c0008af9007214c402490db03362b941f183cf1231000e0d090dc80032cbc00e8b6d09b62dec0488001158e034c00e8b6d09b62dec09d84cf09a606f40bf819f0346069458f8b0f15ca2e7c072880d023a19340e1863900e208041b38b5a8003000c000816f163e2cbc08081dd833e06f2080c4db003a2db45bd809186962e4200ec4db16f614ec597400389b62dec07e821704262db42ce8b468003000c26d8b7b0276000458780e301222b1c0ee8101100e00720eec4db16f613342698295052e2d1c5c1825d03dd02460008b0f01c601040018b9909b62dec09d84cd09a6031c00e8101052a0a5c5a390a703de3bf41228e00803b038c0208b9909b62dec09d8031099e134431f86450c8e3aac1c78efd07262e5c1c4843f023e0b2c9368b5a8003000c5cc84db16f604ec07e8031009200740ee86950c8a0af40008ae5007e18843318091168e0a5c8718101163e038400581d903da2b1c1238b6d03ee0b6a0f6c4d309a200dc7f2409180062e6415e8031003a136c5bd813b00022b9401f86210c5a0774322804901fa14c426684d309a200ec2ce81ed052a0404070800501ca00b458f8083158e02441228e6b0ae107b626d80fd0b3a2db401f8b7b027600c426684d3058607bc5ad8245212100060018b99057a0774322801d0092136c5bd813b00621334269842116da00045a3803b21b62c7c0728101052a0b0c85381ef17062d6c5d0824504ba1ef4563862d03d900060ee864508422db40018b99057a007402484db16f604ec018829721c6040458f80010016436c31080370cc62b1c12381d88843012426d8b7b027603f42ce8b47052e438c0808b1f01c217fc86d42bd817a030c0638ae5158e2cbc04081a10165077600188070062000c5cc801d09b62dec09d8eab00862d6c26d8b7b099a07741618b47052e1cd20eec0fd0b1a133c2c28e2d057d00761c7839f072619845cd400389b62dec09d80fd006216342c288d1057a2c7c0728003052a0afc080859d0c8a2db400e8ae5007e03047558b2f01b6070c0a881430be9007626d80fd0b1a161400182bf0b3a2db45bd834b0a222cba001cb2f09b62dec29d8421168e0af458f80e509b62dec09d801d020219143188b6d0006))) (q (q (ReplayFast.packedGroup 6 0x2c140748e7901024a1c7958b25003a3f720d5c0c902022c6431786c103f606ac59b41fb877e2aec03e90e0835710bc59a84bd07d9041e059842f0b0a176c059804709a2134c01e8b33020e031c55d8081005a03a4582842f166a0efc59b84bd250a033c2c584cf045639441d28b3106ae116c2228a96820f02a45919285164a033c059842f166a040459d8b33074208540198047007a14d42c684d309a2041c55d8081005a03840748b050272407c16782cb165a2ca41158b65060e3fe2083cb2500862cec59983a11646085401981070c4e19c40d58b29011e2c9459d8215099a0f142198f9121960d5c0fd8b048357023c29a822b16ca099413f4107885e2cd409f813916522c141158e5106d6432a059cb3b16660e8457780b31576031c2148107027604f459492451669041e0548b23250a2c940218b3b042a00cc01e86210c5a041c88b8b18820f4a1459280cf008e134c268808721b600b458280e1203e0b3c0d58b2c81672bbc29880b3027604f45948b35248a15c2059cb33020e03240598b26843b162c2c684748167011c26884d3007a020401680cb0b16163483580b3043a11d607d92491655087629884cf024e46ea083cb3b01522c8c10a803316660e840838eab0da61884320804709a2134c01e8081005a038457783bf043a49a420781050ba22eea10ecb3715de0e8459a84bd082611d2083c58b099a1614022804116622c141d28f9124f641f2054cb3b008e02a40838b290436142c2868aef0b3a00c409d83c5019617d459a9269075e2ccc59380c916760e8401e84cf08f211fc71c80771662087402283570a1d17d62c284610bb5143608385850ded142e083858520ae176a083d0af05562caa054c047007a162c1d683b901a245240548227215e01dc0a985b28153133c2858b31072e0eec55d802f075a452420784cd09a62ca40548245252207bc7278b27052a2c940628b2b056a2bbc288813b020e19043de40a99652086c267850b16620e5c02283bb157602a42178aef0b3a144409d8b27018a3802054c3ad22920ee42c58585087204046e74099802602a459e4097885e2bbc8a4840f157600f428686450c62199c04c8097018a001c5939047248a2ca2286caef008e14d4267903522d22c14594927b028e4264723835710690fc61dd83ad0ad206ec55d8b27018a4524207842f0ba62bbc5948511027602643178643020e0a548538bba8377133426982451cd64a1a054c001007a16140dd83f10a1a0ec4054450d83763c8a1f8c001075a45242c583f1037616141dc843907762bb40808bc115a605cc59044db89a61344023808109b50fc600083f1037705448b381ba8a170f5c72b41bba0ae10bc01e81bb0789136e210802c8377034c0a884d309a22bb40238081005a06ec210c58b0b1a06840ce80fa87e300041f88f2309a2133488f858b0b0a10841dc81f7087110861d8803d0b0a17648528eaf0e7d0fc61f883b9210d0fc61e4803d0b16163426984d107e210bc82b83c515da011c8068081034206747ef43f1807a16143d88f23015317640a790a500b6070a009c001099e004c1e48e5701520fc48a483ad084113663d8914887e300041f884cf0792395c21044118b1616342c2805b01a63c9a1f8c00103ee0ee406d858b0b0a355421c40ab95920f4456740a9899e0f2472b8b3107a22ce2009c4db000202a40098b3101561cd20e2c53107c502ae2668b31074a3e442c5858507720eec55d8b392036063c0bf8b0524f63e8c21c40138002004c1dc80db077602ac564880d203502ae1d684cf1cae38e48a483bb01b60ee4050862b07e2066c23c90a8802702840008531099e17d40508531099a0f84444853101420f8426684d1000202ac88f81c508221264009441180020ec439f85091d5a19ac27b928f091e1f220e2c22d04462dbc5ae826b108102ae29880ab029204be2438570815702ac06983bf0026070a055c0a10cc62bec5d58ac9006202ac1d0853101420f84061803f099a133c1e2913520ae222c444862f174e143409e86228157028429884cf0bea2e92054c4db0142000401e85310b0a0dcc26c812f015602a41f081c5085e1cfc2ed85710f621bea0e2c0ab01522ed41cb83730a6202841f084cf038a2e4c214928508222d7c13789ac885314c42b841c595fa14c405083e1099e134c0e290e90822222a0e2c031176a00fc0508b71219a086421481c5175e04f4311862f0a1607e486a8b1301c2068c7a6450b88262ec41df9135159507160a79057038a49a2214cbb5043202b482b926902a2071620783c503f2034c85b8b12815b16142ed40a98b1616141d683b901b64524054901b02fe02b48e98438815b0524054901b02fe3aca054c3bb007e02845688397015a2b040608219015207141bdc14301b610a20e2c3ad2292103c1dd8ab7038a2ad40fcc135247507161dd8ab706e614c42178acd215211141f28884815303041d69149081e0eec01e8ab901522adc0c090ef0c6e190c325878c81532ae403f821901820e5c06d803f014201243f781431e4a03840748ab521aa04ec5618e47044e2afc55e826b038a02a40fc86710c7502b61dd83ad2292103c050803d0a162ae403f837b015a013c05386370c86192c3c68ab700923c9437d80e9158604ec55a40ad8776036c0569285157e09bc56290b91572) (ReplayFast.packedGroup 6 0x1fb42538e9d0e3a185c1d885ea802f005c3c882a98932476a00bc599002e10ec38e86170bde123c8ed4017806e00f48eb80390b6e16d400b90df0f021f7415484cf0a9a33543db4017802e01a41c287e5093f153428041c188b6108401d803d2032179401b847f038246d48ea80588383169c18581c10a56148c29c87bb1cce1eaa0e0c1c10f021f643b287b688ff11fc3b34475846e416a22dc42108b611d4122847f807a497a23ac5a707e21f642ca878104ee0cb4387880b0f6e0b541448fb488b7108479987810f22152413b8edb0f4910f63c882bd0f3110ee01b803d239639cc2a391d70efd10862108597081e1de41968067002a396c01e8f0b0cea1eac3d685390e72179a214c3350e0510862108428885f00ec01e85128853165c03380151cb619d43c3803d1e163c843c244219d061c7430b91db091e3eca208c1f51e250fc601d803d09dd0ec624a8744874b07cc33a41f9808207e21b5c5170ba90d7676d87ae858b00dc01e849d078d0af601d803d0b5e13ba157c327032909966248bdf02de329a10ec189030231ea0fdcc15030a2fe20e0c03d00720ffc24c843c837732847e78c748357165c293416398962f84654412f86163ac2084c6151d4d04061978321134d03ee21184310b2102ae75c8e6f0be1027e2dc8864812f00041b08b028027027c05e81c30026025c04f80bd0156451484540ab80ba163401b858b013639e407d81610379025e04b809f8026027c0848013015604bc59940ab8026030c0648adb164e02ac080821c82130424009409f9666030c0648adb164e027c59540ab806e134c26882bc8027004c06280ab02c642a404881bb16de2c1c0628b73088a02fc56f858b0356031405f8adf164e02f400083610b16161421d8af524de22440b78b1b06c606741e48f368377058c05585690ad63c8a0b1c0ab0026031405f80c7017a00041b0858b0b1a16145998b1315d22dc45d7928516be06ec5be82cb02c6052421d8afd0b3a0afc20a8b4b052e27320b1cbaf162614c42c585350b1a07040d2819d176611643078163172506ee9428b5f175e2c4c298858b0a6a16340a7927903822e4c0ce82cf1766116430781638612110c504832303b502ae00980ab018e2ccc062905916e102ae05e8d550026031405f8adb164e058c2b4928506ae2cec5988047160a0ecc05e800106c2162c26684cf1672117c2238a9d0fca42ac15982250b3a053476e404f80020d841e14013809e004c5648ab71576162c26784d10376116405583a9070e07ec55980c120b22b020fdc04d157614c429a858d09a613440d2819d084202c456283090c1e00b43be81da83772b3c298858d099e13442c28091071a0d7456583e300ea0ea40d281ff159a2b1455f844309760b3c51140ab9576025e0a480bd0385013e0098ac9157602f42c5804f23a61162027c58d099e161474c835c80272adc000835900262ad40718acf088e025c84580ab1566063c1e8804e8157127c55d4097888e00041ac83731576162c0bf804f01564a2c5594013956e025c0008359156e004c56580c31566040455c80e7159e0f2c0c2804e802702f40dd8ab301822b04567856915a22acc01c8373000214c42c584cd07a2117c1f28a710f96135c00982d50ad60b120ddc58b035704042464097888e2b3a027c04f00a2025a0b1c3d7020d04be1de90868213162c1de848a820f133c2689152812f025c08e40cb86b20dda059c66f0235025e32686b706ed02562e68b3c803b381c86b4013957a0abc5614001a10e007400980950002415c2c280cd1c96176a009c0010026007404a809701960efc0098001003a032c1dc8ae901662b5429884cf156605bc56c8aeb07c6058c72b83cb15cd025e06583b920ae02cc56a803d0b1616143d89149081e41f404b8ae3037a05fc0838143029e2b5c57082c92189041e298812e819702cc27b81c30b161614039815108724522059c58b090a10cc26c4095803a000426684d1223e025421984f72191026607390b2812b00040098099003a02542e683b10ace2b7c2e78ae1099a134488f8509007a162c2c284df0872123c734809715c649b456e8269058e2674349899a812f06f40d1819f24d6104434d40958132000400e803d019a025404b80b320ae05441e284db038102ce0008099003a025404b84cd09a2447c054c58b0b0a126421c4097819a011c2b384cd09a2447c01e85350b1a134c0a4810108663ab41e290c10452020439b825f005a042c3da40958aca026200ec099002600042c584cd09a2161456d801d223e025c2b385cf012a0ee41f88438812b000404c801315b6025c5778b2902762ccc01884cd09a2007488f840f0a12162c2c28b270192085c2e68615166a137c21c839f157606ec24780a91646429c14a926d164a010c310862d0c8202540028104815314d42c684cd0b0a075414b82bf04c2253c349894c812f1334268801d223e011c01e84d3085e10cc59a809716660f141cf80cb010200b407080e90212042c5828ead214e04e4103822f044608b45918b29164a2c9c01982cb0192407a04bc565003b00742b583ad229203441dd83b901522c8c2c58585250e02cc57784390a22025a059c3b90b160404245401d967602a459182150066011c01e84cf09a62ccc1d080b3085e2cd40838b270bea03240d5866522ee)) (q (ReplayFast.packedGroup 6 0x20cc0ab898508ce231c169871d0c2e43c20abc8330926055c18d8f69089a261a233c49308ce259c0ab831b1ed2261c6ef8f7d12f1119e234815706363da44c38f3312e6119c4be4469930a3ccc4b985971ed2261c3e0895c85a73da44c3917d12b90a7614581ea82af3da44c3895d0652055c4a689df130a0a744be82d30d5238320abc4690512169c7b489870652055c4c2830d06020c0c6e8852682af20cc4be8f69130e12540ab89791bbe06f4596904e88d33da44c3896713be26142888833092a25f2233c7a1089b3df4903897885a7185c3cf415782ae231c226871d0c2e400c2f682d312e5113625187aa85a716dc291863b20a6259a0abc4a30b6e1dac3b6832f0c021c7c38e87230e4a1b2c30b86190cbe186c0ab89850f361304261846708d20d4c1a885eb0192085c2bc85991d563b8434a844d05b5055e197877f0f5a16dc251832f0c021c7c346895d065e16dc82f82d3129a0c340ab89668eff123c2db84a3065e180438f86cb12ba417c3bf81551bde25ca3d6cf7d1ba225ca0abc15710651eae36e895c8f4b3ccc4b947a1892620ca169c11905a510de2c8843706c200023cfc5eb0f3712544194799a3ee43c23c8c06b05c1057e148815f06051b9636386e48a230ca42dc82870a22145438585ec8f1b08d4709478b8a8218ea3c4c3231ce637a47a24787827211cc77f80588f0b0ca46eb86dc8f03039c89340b3899a168c2c840078436298a002c20b1e5218dc0528005000e02ca3bfc1191d151df611282ba8edf168c2eb45078b42145c78690810a0e39842ea83b302a600ea019c02f006600d40188c5517960efc62947478a3215b2375c5191f3d196e041816c8c770c8c739871d1bce185c2f5857b1bc50ce619c863a82f705ec4ef880889bb1544919417b89ba1dbc29e8747005e196c2f487150cb21c4436380310efa05ec0aa8dcf0fb6489420f465b8b2e3ccc3ed44dd8e8e1fc40178031092a13740be87fd0cb61c5c8018f990efe1f6a26ec5390cf21bac26e477f9be61e6a3bec48f0efa3a7c3ed44dd806600d42ca84dc8efb125c3a347798406081403a802b070d00460088edc8eeb00446e04773802241c23b3c011225d1d960088df48ebb0044902474580223b4217ec01105f9139e00884e68b6700442d9438180220e0239fc01123351ce60088e1a83c700440f1438380220e0a39ac0111d411cb6008872c8e6300443f7471b8022381238cc01122b50ace00882b28e1f00448a6470380221cc21aac01106a91bee0088e148def004484946d380223dc2203c011080d1afe0088fa88d5b0044714469380223af2204c01108111a460088dd28d1f0044780467380223baa338c0110df519be0088dca8ccf004474441bf802206fa332c0111d0d198e0088e46805b00440164077802201da31dc1f50c4d18c65f682471a7d18be2a783468c57162c90d80008c4f150c73686048c43162c2c3920a823704dc08d43e9879e12e40c783e90d7e443a01bc39f006d10b60a6842c8beb00cc77142998b320a622f8c551212d17be2d38ea2883b124c20e443d811610f22f2c5391e7d106619484188a03128c28040cb8722032a2d7c0bf249514ae2d38f828577169c15d414b829605342ee45278b4e1a3a28ec55122ad144e8dc8ce08a230ca48c3450d806a1472285c20f0ce514062488f66845b00441db822d1dd513be15a8d4489d7066c7d144df831e04d40718447001242f201bc4bb006d136e6888d2d0326306226cc5b71f6d10762cf841c88ff00448f08eb688eb0ff423c8f8a88cb0134024845c88b712f468e443d802208fc8ac443b9abe1dc41f7855109a2133c000911d06c20f848eb86bd21a5033e0088d5f0ee208b41f785511e620f748f180cf1c7e16142c5847d1a5e116221ac0f120e63d42217c31706320bd415fc5a7057d108e2d384351c49108633a84cf1e1a4204927846487e3004452e40fb829a03ec21640098c721adc053800906ed0ec61fe8f08870b00442ea8eef045e3daa1aec14d084610b2162c01123c2413a034c0870e35019e688834b19e5019611e809b04c1018e49c88fb0662242a02cc139023900f60088077056608b42eb403b8022037471582b30bad00e628c9028806f04f4221818f08e63bfc37f40178022012478140158592435a008cf69002e00542d3806500c6019c03483f11dbe016400880170f8e1e2c8c087b28023004401b803d23ad004600b838500b21f4c00881671b9e37743fc87df0fd212847aa4011802e0e143e9801100c602dc00a878b0b4e00e401d8e0b06161dd413b928300ca1d740dc80a3180d0166162801706b900561628015002e01643d0435d80b2204200ac03d1e16005c0328063002a019c0348e5b05c219d41ae83850f661a4476f4385858a01621aec2c5002e1e2c02cc61300b10b4618e82d0857b07d42a142a982de32c2097c2852015005e154832d025e09dc15e80170b721ebc2da85b9025e091430a90690f590af635691fc825f0aa42a48017058a1dcc09782371cce1eba097c2a90a92005c01b803b0f8a08ec09782610f3e09d41ae42a9802e0b143c441c1866a11d200bc42108b6070423f801705520cb43c04017807600f400b85230a7210f415e87810fb213ac21785090fba39f43908ec70e321e9215ec599006e00f48eb806500c6019c03482bd0f9e) (ReplayFast.packedGroup 6 0xf3c60649af8922130430c8fba82f3377c0bc495d8b3227b2386c70d1f311a860da82f1035d05e6903817885cf37ac75c417988fa11e40bc840523b2377418a831702aa169c375904f1b9a0a7c2478343153a2b4c2e686a110220b9c4ae89af094e291c2888a1a935f28ec2888a1492bb25742538a6a85cf29345499239144105e623e8461080a47646ee8315062e05542d38dcd209e123c1a18281053e2b4c54e85cd05ce1a844088ac1135e165c0bc85791eae28fa4d7ca43143244fc4d74ac18a8e129c2bc895d0b2e3d5c43d8a0b0b721e624aeca59138a44fc51746a1a2c6113c4ae42e785020b9c5548a5b0af22b02173c6a102f3400c38587151c32186432c817905cd1a8645b8a6513960ba435086190cb205e6263817907ce023c4aec95d0ae12b4e3b885cd23f12b4616e8076959f0df426e4a9d953a1dd41fb809d12ba4282566c2d70f091a8e35189c49597008c9064ac982ce0c523edc7db06292a760b38a9c958f06246064ac5986209a41368c1c9587319c5fa816f19790aa61548c56872332dc5f7816f18c10de61ac839106f12b062cb8f56957f1bfc08e80e718752af66ee8abba07a05b417a904e957343048a281b6956f05fc0de4ab5842a086c10782c31a691ed62c391b68f6723d4253890285cf0a043da87b305cd1a8e5548a5913f61a8c552494d81a6474a3eec58912991db629c87dc8a4f12ac293443b8eda10ea559c1352055047e09a811e901b085c4064435834e10d201dc3b300752ac62cc92588703169c1c0410186560402548d0f715211bbe178834283971bbc0e54aaf9ae232141648d64955b2f3c0ba8c3895572f1c0ba8bf680cf019c6724a9d8bae39842d38314952f41140e685028f0301fc3c04a91918e38c24a6c58d1299001664c8c691b1a30dc6dc8d7d1ac204d41648004951f097471e806d03d520464088cf094ef134426785312009298e6218a6319f50bee17d834882e745bc468416382c605cc5e88175187505ce0b98171179107c614e81f094eb03447a847bb8f7630d46e14a73862e0c5412e82be8fdf030c0648c228edf31fc696818f1831100e64e84030edd1f663ec87ee94e346ac8d28175234d21966528865188d29be0598c9c851f0a3c0164a6382e2327a0e5c1cb22f5297e87b8e3094bb05bc5f64a3784720982002c0c10009289e16782cb1b15284e64b8c83058e322220bcd7b18ae105c6b94a018b22175c14f8cc2860b0c1418b48359ef220d24ffcc79031a304a4ecc8c31eaa23024c2c1371309253e308894f062d073e71681cf057d27561a58cd8853b393414e82b8939308e43ae49ad8e3639324c9c06100ba12024c3ce4d057216348994985859600124bec2cb199107fe0ff84cf16722ca45988b05164a0d5c22382cb144d25e60a6902692e70a2c15f4967847206fa307c5310d12183a4aec5330a620a94130494f929e14c424682f10c1d253e2c882f50919253607d82a71069251e127853691a32f5c8d68c42918f095429b488b989e2f940b78cac91130ea41c5487d84a214da432c16f17b921760a39042906b05347a04833a21206d2408cce30696343220cc41911e60c8c48141cb839643fc05947ff828e442214bc2970ffe064c7878c02856f446c15b8810900b201461c813718811fc63f880c9018a2f72416ccdb19c60644637462b8b0a18aa3f2c3870ddf1344377421d8306327a021c041008506ee0dd821d17fe063463541ef83de1f922fac3930be91f6e176859083df03243ed41cb839607bc408c4d30b212036109821b1a6d202e27889d4808701140218c8088cf119c66048098096087c03b4807818e2f9a402c13b026a31c23fec04b00ed0b6e16582da8ff3089411582b88fe32f540638cdc8fdf301c05f8bd48fdb031c0618bc68fd313c44d647e59fee3fcc61047df844a08ac15f47dd8cf216547fe47db8182303a123c24702ad1f6606080c5178d047e071811e8fa704f409a8c768f9f168c70447c98dfe3f4481a47c7879a43cc81c80ca8f8b010c01f8c04841f1f14107821904163532107c7c51a86083c6b147c5841a086c10b8d468f7b352c621421d8376061c0c18bf8800b09ac00241fb8f7a08740fd47bd97fe31ac0c78caa89bf0e4c1e584de8f77370c1e783cb186518c63188d6885530aa45f447b7857e0c4a3dac2890f6a22042c7849d09091ed62c782890f6621947b488830f6a1c7430b8e630dd23ddc41686eb10f91ed62dc91cb107d1ece14487b310ca0c9441f47b3863a0c7c41e47af86420c7440d45bb86be00b2172c2350a7a16ec17247ad8b3e3f02273c61309cd0fc60a780db07e11bf611a86fc854b169c15247ab8a7a444a008c04700211e96073839f0f0d13ee09e813f1881002e005810489c70e841f541c7838e13ec27192191c9d1e860a8848089b30a142cc84d88f3f0c8c7be479b8b6e12c470141cf839e080208cca2d02322a523bfcc0f199e09ac66e476d850a0a1c4ec476b8b7216d42db8a268d2b05bc622459389c6164a2f6c3d3036e06c406680768397072c0f74579a11e479452d45278952129453b44d788d2248449c84a1126111a683b84ab094e128c48b44679a1e135c681429799d2330414b8c44889b00a4015829280eb01d403884808877284c14189e2819f033c21d921082af055c4be42d38b6e12c430041578f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x59c05b87fe86eb127c1ba88a8940313642bf8ae08fff1ffc1a181b48fe7175c16e8a008def076c3f986f6947f293c51f8a5a961b1bdc2464b0b985e36246b78c951ab626160608984812314c404883e4961335547998e22960f35546e78e229607169c2eb4a3f895a28fa580c5870bad091e1238d66956b32cc62c816f17d520364068ab51a7608446b14aff993e06146394183830634324eac9d5194206446354afd9816062464f4afb8fa6312255ac21915692be6018802f179910de2c2858d0b1610da57ac217043236020f4c22703d12ba65748d2483e308a40f84969a3f2137481091d6848f25a469e824717d52bce0e4926495e330bc65d818119292bbe080841895db337c68445c98b921642575c5330ae11ebe01787af02f52ba669684bb1a3d27560c2818b18e91e0667a89d519cd04ae2e281450255195e3c0865721dd2b9e4b38e8082370b2408d4ae395c622b2572ce171c992b8e44e84ad110d2b762568a68895f11a454d8939095e29f24ffc9ff1a152b668998a5f81ae297a54ac9472181060e655818318f51ebe5e98a9517c91bf63d786fd107d21ae2db85b910d52a762e08590952b13c45ed49ef8b2e16542cc89ee94ff3e9c6a04a239da6090c0e882ba939314dc87b8ed292cb088492642e9a10e0ba23dac5b70b72288a22dc45b15b10ba66fc82e88dfb0cb41958824897b12f4694466f94fe34a2174ca9d05d219bc0b38add20ba0ba43378167153a3a3c56e42e9953a0ba44b286fd153a0ba45c487b513922a6c554898320ba29f45728f5b1e162b9c5518a8d0b2a0fec7138a30939336944e48da9091214441918d97035232342218a2293930c8c6cb8da5153212246d481a908863232174c7b50dfa2a744e482e9149e296c52c887b147e39dc38e861721e23ddc5238f3b14a90ba63da89c90dfa2a745718a95153629f45728f5b1e162a8c7bb870b1c3239244e38ed520f20ba2573c5a51ebd2b966cf849f1ded2a566d28da90eba078424483231b2e05540d4857f191a110c54a41e183c200e2571caa91bfe36a24e4c9c91d01290e2a0878d8a7a1e3237eca9d14861bf44b2c96514b6296470789a28dfb290c54e8ae315ca0c8c82e8f3309121bf40aa84970df31be441846fd92e20d3c53485470df92b8e54c8aa915c6417453d4ae393020c8c302871d1bce19ec5174a438f6a2a743ae82391d02290c5278a5b147e12b467e4a438f6a2a745718a4315cb3ccc57b4a438eba08e474083231e6614dc24489ab0c0615340aa849714863794256889c95c71ed43ae82391d022a745548dff19f92b8642d8adf8dd6229a301c34f0c050b966f3861705c91ed654e87b515bb2b742348cfc95bb2a6c53e8939095e33f2568c2df15a12b6e16f82dd15ad2b666908d270976346a55ec7750ba9116e55e845a95af0fdc1fa8076953b2a7467d4ad5847200b2560c2191d552a7654e8cfc897b349425e8d1e88b7116c69147b5891215443da848494ff29fc6964abd896e12e468c4abb83aa00e254ec4b719f129fe25b8d2494f3227442d887b09b222b2536c55f0a6d1f6e65d8c6502de2fca3c5c3f701bd1c3604e83f707851af66268be302de32aa289c51319dd180e0e089b4858b15441f24065876e0ecc2ba403d80ca162c242849d007905e637b8ddc807b01942c5848524a611e4032847b229214c429a858d0b0a11f401e85cd058a0c5c18a81790ae20ef41fb826103ca01da01ec5850c061af401e46038a6215bc2b983f720950b1692982c51bb90bce38e8e9c84fb16d43c5406580ca11f413e86030b421854186904f1e960bcc2eb855d0a6d180e13e806508fa11ec2028f7924a602cc18c44c7865e343213ed20704f90b9e0b681ba84fb019423e847b24a605e618b80b384f609f403b40659ed2277c173840502f211e423080651ef202cc5468a8b069e248c4f685990bd2180c3858a891baa3b147b28a68816710147bc83191d1e1c3426384ab065e02cc3ed4a1b892a3e62059ccd50a7e3a7438e87230c2e186433c84c1091e12548c980b311291f6e19784ab14d63d9439189b70c32197c0518e92898f24a448a881d11ce129c24a84c68e1b2a4c49589f514da2bdc25484c78e1a1302173c9df05ce10140bc847915a6131c0328f79085a0c644d58cd50a9a286c19787db14863d9438e861721e23ecc33c848f114e464c0594a43910e29e42da87988fb706f47bc8a7b13f622ac4e280ff0fb5286e49b8935103e235c2da8497233d131e56982e7080a05e423c893914fa01947bc89fd037a10b445689c701fe290a032c17900c90b9e263817908c22b4c17384ab065e26bc9098e9d0e46186482684c0935f0cbc25589ae85cf10140328f79063233542a682e70922400c38a86190982124425383d5123a16d48cf42e7923e208c49f84a709260b9a032c405062a0c5c2d382a500ca2af2263c179098e286c2028f7908f211845698af7037a29fc7d987150c32196426084a9091a223c8de89e894ff10b47bc8a7f24ba272c521c32b0fb7028c6228bf705da1f6c77485c70b8615d250dc94120061c4434384051ef2285647888251f96240a263c4c702f2101423e8ad3062a0c5c0de85a7054a0d14916806501762aec0dd44c782f225042488fb30e2a18640bc840508c22b4c4908315062e06f415284c1098e0d1420c80650176) (q (ReplayFast.packedGroup 6 0xcb44d9469b892a124c54145bd862a16dc25186e51b52125437689b683eb16f40fa454580b61a6a0fac54503e90a0e8d98486816b0a0c16b80b48df33c7c2a883751d5e162c17e853687070e0c67e46f7863a0b5c3d346e58926107423186e48a0f18542a6850689bb42c408a840d09150f762aa89b686db0fbc7578f33100613748c580b1099a168c1b688170a322a5c2a1437f9dde1232097c9f7137a1f9c529812f153e0dfc66283dd12cd1bb6249849513e604bc52545558b6e128c2a485fd0e3a185c38f86c7025e10747cc8a4a87bb02c48a0437f82ca05842aa8cc504721d7439c848306fe16ec1dc83dc8dcf058c178879c8d470cb48e58e5f0fe91a668608f3084e31a5418c859e83eb07d4192828305ae09c2342cfcb147117e619285451f39178e29e8277046609222efcfcb145516fe3cc89cc8b3f059c70b872c8a5f169c2974583a23a0f7a2a1c739037d14be56885d8828b05148214525865a14ba256c5e3050a167c7ff449b8b72467a1e9c5470c750da61b48a66870742d462e43698b2e1f0450b41aba3ae38e426e40659ed2019205ac5bf03ea0c94764854280cb06ac1b480b500ca146c42d4065816a0da40d5889d115a01942f083d3110e39dc38f849b1126168430a83fb0b3e21b41b582831f2a22a205ac369070606ac43d88ad00ca02d441885a70c2a0dac43686ed11510e0e0d5885b115a21ec44e85b7025e211a1b4c369070606ac45588ad113a16dc0b391a1108e20c42a491fd065a09dc119853d0e423d741a6859504922aec4534383835622ac1c1883110f622b43d58846870706ac43d8369115622743a188ad07060c8c2568ae3161a3a0411e8ae6895b3a9438e86170cf22b7a1c1c1ab02aa21ec455889d140222b21b4c1ab115a22742db885b06d20e0c41888ab10b6166442391ff23cd0e0e0d5886d035622b416b869515c61e121b4c1ab14f222aa0d5c369228e059c0d54369870606ac1b48aa91306076c3fd81671b9e2a344e3915d0e2619f451884ad0a7e1bec29b44ad864a3e743fa83a5154d0da61c181ab06d21efc4fe436983560e0c54d8aa90b32177c0b38dcf151a2bdc51883fb01fe16fc7e582d705061a1455885250b0507860f08f0b06d200b2200c4011f0d0e0e1c185a7035612b418685f8895b06ac1c181672342373c3da84ad0d4617f438e86170dce1a644e290f113691b9e4c090f112e11a8e2a386a28d33383c38281f30cea3bb455244ad8d4612b434c46a382ce12342c583750636373c35182ef0df61bdc3e646a38a6e3a0429f8a7b0f3229a234cca9912ee383c4dd438393be0e0a1e9c1670aa212341ba858b0a6e0bbc6fc438383561b9c18c81670f6a373c37b83830e3e1c7434386170d461a6424b83d28def059c757873e8dcf06ac0b387b50d2a373c1c1871f0e3a1a1c30b86a3049a1a642f48497069d1a8e4fd8a2f1f962a2a34cc24d0bd50e0e4d583831ce51a560b3908b1d1d158e061916b1fe9146e18685a70bf1126e0b3849a87a726d4707897087070c6c1bac16707a60e0a160cda7191e110c6d641ab93be06ac52d8a4f0b6e29644d182c1148e165c24b85eb0e1637542bc91ca858306ac4d18a5b14163a0c38e861714b219e41b78a54835706ac54c8a2f050e2aa42db900b138906ae1608a9b14620dd40d58a8c86eb0b041b78a31050e2a8c29c8595063a41447ac42c18f6a15e41ba82c10a3626644e187c10a82165484f89c10dd6251228dc1c120161a6429c834f050e0dbc51642c18cea3cbc01c851b0382402c29c82c08a3726642f289c086eb0dd4142828713a10dd6805851b0b32263a126c59712b905ce14482be8113022456940659ed20192044ceaf016501961268f3302e6224c4c9806508c20dd4246840d081602242a88d5f0b1614643a240898b9a15ac2b08b0d242a200c1ee853701122a5c0164375913a22b42db8ae3110e39dc38f86cb1cca0dcc1ba424d9e6605cc449889d115a05540b386f882e72c240328f331326388c03a8173228e093212ccca10d2a2f62126c48d0b1e162c1ae824d0ac2158c2a8855d160209fc15983af0786096c12c906b1c761b9c0d7424d8a6e1bec12683171ede1ef2126c24d128e1ef20b9c9df02e61bdc799807500ca1a8c2a884dd1abe0fbc7988e85128e40841e146a39e66388c58487fe82e73ccc4bc86f702ce264c0328b090ba21584351875d0ed623444a381728ed70c5418b828b03be0afa351c0650ac215ac2e185d11e6625e437b816502ce055403a8e231612123c9238537050209fc1278f1724320f0c67e803905720ebc7c88481093e0f740a386a3016e28fc0da89ef06363d5a032cae11e662c243b580650902051c0d7885d00ca12040a68ad320d63c523b5cae116121dac42ec89d091a102c5698ae32216221c1ba8d148ed73ccc4c985c3161a10b45708b0915a61dac42e86bc8ed718545708f33091a102c569910b093e163c4c985c3161a10b42e685d1161244f458987bd0ed6157c53686fb062a0c5c43e82be8ed7442c711857110ca0f0c29f83af193a12040a381b1035e0c6c05b80231cf61dac53e89c7154e28c41e581f519991dae3b5879915ba2a02589cad315c22c2442ed06b10ba06ba586c58b16191be643d86f91623277c45546f98646280437c4b0f868647b2570cb091e66388c56987ff82ca) (ReplayFast.packedGroup 6 0x1b411885a10baa08bc3128fe684630ec40b3806d0461019e033806d1e0902ce1678d4e80cf023c0338ddf0629019e033808f0166049424383f88167019c059806d011e416477840b380da023c05983f882eb05d46d5445d84763dba0bacbed02ea317a22bccb518be05c46d5406780da023c0338457007a0c5405985d90336068c22e445780ce01b41d88d8308ae35a2033c08f00da0fe40338ddc88bb16248e34457833e115a033c68900cd115e1a58d9a87f301b4680436d9b7236dc25d8db2815b02b46bb42c382e22ffa13dcc93185a361c6ac89851ad9072e5628d711a9209bc61140b3807a3bc2056cd75184635cc3e38cb080db023c03680ad045618942e88fe6815b02b41d8806d0ace15ac2b0808f04f60124093812520c6069c202816702f2200c29b924f0fa20db41e18e5708ae38742e180b3039509ee05683b100da159c2b58561011e4944202804f08b2117c1e1853708f6170c34a835b039245ea056c3b100da159c2b0808f01aa45bc127827b0a6e494c2aa80ac82470b0c091406d80da0fe221dc68b1f110456831925102290f762af8a5e85870ff408a406d811e01b41d882c3034e3cc428b85cd080a059c1ee85ac858701b404785cd1fcd01b6047843b00da420c1d8819b08ba0b0c8b190a9249a29b2161c19b058511760cd91f9089e0ef422e8aeb09fe1de2036c3b10876023c03686c9024a069c0d4878b0bbe18540b383150f011b26047843b0762012c202816702c205e437242c38786149492a406d877a0efc57585710a9a1b243e7816705860c5403646e588be116483685c30de11b261df85f31e720b0c036c06d1c6d14968fc83b92276395a21dc08f0d920e0c36483b10352418c04787d123f23da430a836d02ce0c5466c8cf51dce126c2928a07069610ec7e446c9811e1f448fc86c907ea1b948b18dd88dcb1b241fb91f91ed247b426c83b08d93023c3e891f90d921bb48fc86e48ddb1ec42278dd88d93023c3e891f90d921b961e18e5724a91b261d891f920d606d47b484d982ce0d0a134c26909b11a6e6a88d6704d6309a1e9ccf907a633f2132c4bb04c91a56026835b0e71045e25d81168d17161c22c4685879e3fd2331cc9b02e230f2312c12505c116fe6098cd118f233bc4c28ce08b7b1f4c57d813918710e762df85bd1b8a0e746dd45bf873e16fa2e0c4fb0b8233b22efc29b0cc5170609d8c488b7f0e641d08dbe8b7b0e6c1d18dbc8aab11f423d80768a4b126c808899089bb41ac90f44d984da306a24dc3230a4910a61108e5a80db01b410143f99b9a023a091d06320fe116208bc39f0c49045608b81151fb2048a1eec5c107561f921e9c4bb19ed0ec66ee808e8707066c6ee436da1be395c1d8436988ba376422c83ab2389023e7b4808e863f0ffc21c42f39092307a142c06d0f2109c60a1904284630c54680412f82a61202047c9df00ca023c09789f9140608c44f484a11eaa48fa118c12f011e09c44f189df00ca280c24a87a303b60fbc2a88f33100614dc4fa80b1046226442cb831f1df23a540aa8ae712a109c64ef8065011e04bc50189f904e227a4250828484e3277c047812f04e10a167aa905313e909c63d18270825f277c032808f025e2a8424a8f990e221a1c79985df150904be0478065025e12547cc87110e2e1b1c30d841d050a059c1ba831b1c1a373c510428580ca04bc24a8f990e221b1c20e870b1c32023c7998a4d21ce26e2097c12f011e277c6e7815507fe3c7c53286f7147104be04789df00ca2a4c20e86c90d161a12047c08f13be019409784a709463ccc4f389f70f2a1a6c142827113b90a1628889ce825f023c4ef8065025e414c14289f713d6400c3858dd50dba273a142d053050a12542db90531eaa1be44c689e50a920cb47078fd7129627bc738854d0b7e0ce44f8428593e6124c7be832913ad04be04789df1e6604bc4fb89dd13d643c40bec70b1baa3864296412f93be01940478315025e3ccc142817d171633f47aa87931e620db4058819d15cd0a162db812f1e6605f47aa89db07a627920bec9e10f3e27ca097c48f092a124c74f89f2811f277c0328285094604bc18c8f330d36023c1ba859f06361da43f38e950f05023e4ef8065050a128c799869b094e04bc1798f990e221c2c38a86c71c3219641b4808f148a3ad44b7408f81fe05dc0be8155011e12341fc87ad06c2475a1b4ca3d1d6a25aa179c28513be04bc1b68dfe850b277c097806506da0bcc829828485e7277c032812f06da2b341798f3306d23e643858dd51c3214b45028e7714110da650f86e514510bce4ef8065159a125451489df00ca1254097836d12c228447798f85143104be09789df00ca414c34a8285094e128c6ff89a914ce1a6c24d8a16850b2b3414282f3142e28a44cb8f99065a41ba179cacd050a16dc3728995143e16647eb4285892a124c50f412f93be019479984dd050a123c1f78eaf1e6202c4179812f1f321c2c38a8e190cb20da407f817702fa0554047804f15cd0da6522842913650bce25186e50aaa0f7426c89a0850b277c03284dd091e16f414280ff05e6129c6ff836914790bce18a8382850b299c5228a83094e151c14283230b323ebc17945bd89461b9456685bd1cee1c7430b8f99143d16f651d84d914d513764ef831500ca13742de869b19f6316c89b80ff1b2e))) (q (q (ReplayFast.packedGroup 6 0x210a344cab5063b404418e449b892a1ba218ec49b0639198611e8ad48013030c1e680088917123c245462b94ae00b218ec99f063a269a312c1071c9910566da8db1082a3192307c08722c118267d68024857b229443a888f057a22d2134c5a70bb20a7c270425b99ea096c67e4001800209a221cc001087101b6000806c876300041d845f7800247722f9c001118d0f7600083dc84e300041384145800205122e4c0011521171e00088348b5700043f9459d80021722095c001025516460008a7e8b1b000454e458b8002251a2c3c00114d916160008ad88b0300042c0458380022a522b6c0010d1514ee00091ee8a6f00047d5453580023c5a298c00120851476000887c854b000415241c78002071a286c00124310d76000835c81f7000407d442d800210b2270c001209d134e000924689a300048af44cf80021cd2266c0011d1d131e0008e8088ff000428e445580023de21ecc00107b110de000903c8543000415041138002044a1fbc00122590fce0008e5287d3000422a43e5800241021f1c001209103d600080f4878f00042e34079800201e21e0c0011fd50eae0008de08713000440040ef800203ba1c2c00119a90d5e0008536862700042c842db8682183215bc32d20c10ace36e8866856314cc2b64025804a00ac0df425b832231ca0e2c1c519e9092e1d1880e84231444520420b841608446984223a35e348a0e2c1c519f907fe8948aec830727540c141ed80020ac20edc223039d07160c98c0a818f12341f1840b0a66031a0c3c1c5030e062c0c98bfe830f07146558187182907166868ac7194105e67398e7d0b7221c20a9c00109063eaa083c5890bb103761d58ed4818f33142c140a98a921a8a04ac4ab098d00ee09b803a8123092c579406f85121dca034c5870709013e06383e88077083416d401781ba0ecc159401383423e8a000c1790026016c6aa80008027041c000cb2b210e005c0378b3d002e00ec309848f07ce00f42f98013077a076c799800106c2264c58691d708d1004e2308013086e133402784cf1d7222bc45488a1116612fc2db85950dc1013e38e87230c2e186425f91f2807700ec2c680690b3a0afc2c2804f0bae17cc00083610632096c1e140698a6215c4027c095002d00ee00b8013099e13442c285d102a6174c0348b4d007a3cf4027803b06ae1d22027c3bd0ba6013c2e8853504c200041b084cd0c4901a600b85d30ba20fda027c00106c2162c2668585044e0aac15b401382f2004c8b1804f0026113c0bc4013965600040bc803d00d2053418983b3090210ac0098361078d004e0bc8069029a0c4c1d9803d0902103c26784d11e7a000406b8091211207b487c92491e5a012c00985f7038a1434598409180d205e40a68313076600f4240842b1d6d01a6595831300d214ec2c580910e6e465c245409182f20c4c1d9803d00d218ac097858d0a76264c23f8a7280d305e401e8313076614c41c486f5167202442f9860900d216ac4c98b0c80d3076c39b85310b1a133426784d309a211a42d58069132601d4097871903d61eda048c179007a02445868499132502460bc80910b9a17441c48b390dea133c268803d1e7a0c4c2c5858d0b0a43ac1e082bf015207fc4a740a982f2173401e80a88783133c2688179007a3cf4298860f03b611a41f280470d220c52048c38916721bd418985310c12076c0bc803d0782019458684a3094e011c04887ca878314c430481db099e13440bc803d1e7a11a453a83e487130ef4189c31302f2162c246800106c244041e0431380020d841e1838900ce05e42c684cd09a6422c04183f306260fde298856c87e717447268a8f057d0e260bc83f3071107fe0f281fe871305e453b838907ee10de30981da87ef11a459c438982f214c4304838903b50c4e0bc85d3076e1734189814d07ee138424043f78b163aec372848c862705e42e685d30a62163418981790b9a14c430481db07120fce01e8b2a871329dc2348bc28627019c15f859d0ae505e60bc80178626005c93f804e802f005c84590f916550c4e00b858b211642240f6804d23b21a2433084370fc60ef485f41c58dda1bc200bc01702f306f42a28b0c820f2c340de40178b16121484585850e0a005c2b285db020e0e2485481791e9d041e00b87050aca2ce430980a983b615ac8fc846900ca2c3404bc4a3094e1f2a00bc70516722cac84585310b0a18242ea85d91dca08bc04b80a9215245541f9801681531cdc0ed80a900ca129c58684a31d5e1f2a054c4cf03b614c426984d108d201a41f98eaf0e322b4418940978b0a17542ec87051dca08bc2b481c5165602a43b883f722aa041c00b8661012d1c1602781c5a116162c26784d1077a07b485f845900ca1c141c6903f03891c16054800106c2428a37bc41502091bc65a08b688d23134c268816b0e31025e2c285d50bb208bc3488ad1012e1f5a348c69106311bb6108820b167d1b962c289790d93468c2ec468ba2662722344c01b00ba0442312cb5116ea055a2fbcb29026e2c122efcf2f12e6396a2d0c64d00b113fe7e88ab28167284c16480b28873169c82142439da625cc12143f98cce10e21d8d2170a6d0bce5558c12843b33d410e8c7284d308f474042319aba289c64b406d8ac23c5a033c0670bee01b2047c26905e501b6047806d007a0fe2036c08f00ce) (ReplayFast.packedGroup 6 0x12402f806103720ddc399873b05c20b5c8d443778096146c3a5404b9ed21d343a1804d0096011c024854506ee1c9c255876f18f6334c68a849f24a61d243a08d2b088a173411143778a8a3da43a6804700920ddc0d791950e92055418d85b50a8239cc38e8de70c2e1c240b3873c86ef013424f4367893e1d221b1c5470f190b166ee816b02d215441ab843d047e0df43158a7505890a3e07b828f02d90d6623f8ad28553116c032426f804e17ba10ac5a70e360c4a104c54f06ad05c64448d050ba904861a28cf4822f399c436410f8bee14ea031c0631ed224e2031c11700c605c44968121099a246449b881f1cee1c7430b90f1021d048603189371216048447586eb1266179447d417180c624dc20281710dd6115449988fb0bca242a0b8c063126e207c47581710412093487887110d0e3f2c47d42098eaa11e435682ea82e3018c090c90b126e16643e088fa80c717ec6fc85071f7e018c1888935121623ac26585b50a823724126878902aa04846ee892c82430fec25688d6822f048408b890b11ae37e418688eb0a0e24d4462823304ee07d447d4121926e3ccc46b88c5103e09348ae870b1baa3a0c47d4117918a277c49b881f11f63ec4765871722ba043e799824c815b019440f40a1807a388a008cce5002206f2049c03d201d015603e8654809f40ec7fa40118022339201bc2a7062500460088d7c803b019c0f34011821e32141d3817f003a35e40a880371962039c0278c23008e033400881a50ece01dc6bb8d711aea0ebc2238d73220e1abc35d86d90ca2110408d86ff00aa35ea027c037196200746bc8151021e32141d3804f087e111c6ba804d07521d9c89187a1017a036c0328d77097212846bd865708560aa2027c0a1006e00746bc817f009e0ecc1d783a90159013e0878c85006e32c4073801d1af205441d3817f009e01dc8919163017a2fa46bb83cf1fea3f8c31b8d7b0c96047437f813700ab315c6b283f7206d013e01b810f190a32c4073817f009a016c6ba83d1009e19342c58e4b1ac9013e31c86b7221e43cc065837717d100de00e8d7902a2043c64283a7033a308c01b8d77079e015462b9101213a35ec819840f097235cc0328399087e11dc027836317d235d4026866a80ab067461180371aee0f3c3f7819f1ae200746bc8151021e32141d3817f026a038c26f8d75009a0ea43b3912317d2443c31b86430c96047408d843f1aca388c142840f224900de0cf8d71033a308c00e8d7902a2043c64283a701b60ecc3fe80771a9209bc1b3401d821e32140bf8443024232c40ce819f184601540a4814f18ae1bfc01b86491aee18b400e8be908760ef41dd8416803b315c6b88c85074e01ec05f801d1a92024c2ef806680ab1ec42a281211962043c6428443027201041d3835900aa070c335909d03ee02f45f4840f1aee00bc08b4121821e3214221817f024235dc0878c8501ce0164324864102aa11840fb817118ae3fb481a8d7b0772490a090c44309761e9202ac055033e043c6428443027205fc1ac8209155e048432886d703ee1ea4239420986b2427408786b91a7208541048d7f1a92012c1f88d77097649440324359833e35c40ce8c23021e32142218461074e315c07180371aee036c1ac80770ffa11946a4826f0f05180e01e80748b17043c642813702fe04742238d7c888305fc25a8d75079635f21d3d08319c90dde2c58d7682e332c462b817105520ef46bd435998ae0e3c1d983ad074e35e46b992431aea04f41ac83d108820ddc35a864102061bdc2f4c29500cd158e2ec8ddb0de5043e0a181bd0386043c62b819b196203946be80d301b60aa42f48d768007050c001410f821e1a446b4410f89d632c4074810f1af640dc81184331af23e8c6b9817f034235f41cd8c2303ee35dc1e784bb0ac5043e2758cb101d2043c2d38f7f1c8a07dc0bf81a107d235f46bb8c231aea1eec25c83930ac5043e0748143021d17a60bf81a118461fbc03f83cf02b30564053458b877635ca27fc0f103363dfa21dc3bd1af62adc0a180fd091e32142308d7d096e110c126843b00ca24b21f2c7ef0d090d3e8e18776867b15742c5433990e622dc451888d067222ca167c03d0bb50636209846e803b0634167801d21e90cce1db8077045e48c2190c3e51de90b4e27f86fe849b0ccc1908a47049a248c6ef8064849b09344ef8a8a849b26d419e8321148e0d3c70782d312e21c7430b85e90cf209342d88a8686430ccc301832113da2a2c30a850720f63b645448971066615043088269807a09a2308c893150201943cd892286673da45464321852a0c8454683231126019c4918e911d961c9416943218dda0a5419086a312450c861a7832115160ccc4da43218c220c8454682d30dca1c72376c6ed05c63b02372cde70dc91bb614a86a28dcb3a4444942d39cfa38445448a691d8a0b4c54046a380ce224a345c28909c1148e19d85b90b321a8c2f485231ce61a2c39246a386763f1a345c61b1c1916960cf91a085d716941fe831283cf211c0f3884d05d61c2c801868a85d720fc7b4884f0646211c6ea8e191cfa14b442584a3094e2114762884083cf20f430a8f69109e16e4423883f03ce128c253884510821014762848d109605542a082eb0f12419c76c883a83cf20fc7b4884f03ce0d0c1918db88d230a9c831468b9e66)) (q (ReplayFast.packedGroup 6 0x36ac22b91391fd9003e0a1807d00ae003c0938eb2801f015c1d9873109fe32d403e8453087e050c6d681290342068c6148d9b07a2003c62f903702b9003e614807f02fe036c1d98da101fa0114008826d018202940078637072e190c6d783f1066608a46c1806721c634fa022cda1045608b43fc880900ee14146c18daf1aa607f4163880a801f00c4614807f040e0114053804f0c6e003c311813b1b0608bc11582211b5e023c2858d5280af13fc65a807d08a6368421f8dad1b460e4c1e5805702fe06840938c29018643cc00486350db618b425a8dab206e113c62f911717d9015e6d6807d08a636846d183cb072613fc0228451087e3bd41908fa3005203cc62f80e10c52004406480791b3a032c35d803101ea172c57a8d830276015a03cc07914dd03866d68da11b460f2c65a8d9b0c160c0c0c591eb01c244441ef40e18f662484198890480fb050c0968f930bfe32d410d8bed00fa03a462f8a5d01c236b40bf81a10346057c61480bf02b10f466d683c907a240bc6d04159815a13dc25081588437034c0a181c2841b13fc65a41c79b06084c69f8d83041a085c10d8d531ad2071c6d743c787521e842298c8f087e05446d683670ece2fb406d80cd1b4630a48ef83cf221e18dc32586ff085a317a112c1c904a239aa03bc22500ed0de67f38064856b439480b844506f1087e06b804c8313087c03b4137875e08b48ba8593045207242398262809f0f44027411980c63e8c0de81191a1a31d45ec818f207e303208cc189037a33d487c8fa318ea010401780631a1a014c6748119031e04dc15a8d09181a110c89480bd1ea10ad610984ef198104664bc835d08621cac81984790fba0f1c15a846709da04622c5cd89031e3092277c217041a336c2778cca8313018c2c58189037a061a0c4c063031202b481f82591f1a3a640a1912b1efd162e0de818283133e8c0c19151019a2bc42c58189030a2ff22c5cc01031e31b22bfc32f064e28c21a6ca0f1b1d045e21b805c803f007c1c440ad83ce02b47b488ad1622045c42d852310d9045e08b857f114d045e58880ad1ed222b408b887b0512169c270889d231a1c841a686eb007220c40ea85e28aff2c440568f69115a045c43d82890b4e138444e918d251a1c7208bc11705c602b40bf82da822f08dc4568549022d02b67b488ad1e66018c0568405091a059c43d914300c602b4202848d02ce21ec0b2816102aa09345888dcd091e3f1441881e10afe229a2aac1671c2d0abe0aa82ae89ef13dc7b488a489ef277c43c88a3064622740f38549046e070476185390e16227c801836f112101be74d806e85f313dc0e141bb85f206ea267c52f00e6133a1bbc16b06ed0bce37382f3032648d228dcced19d612ec67841fb8a3607ea2a9c2890091153e60884bb1829151678883f124b50a3e7b4882503ce277c411828f0e163754741881a858b0ef467b428f80c60a3c3748f77102a20841628df320062072162cf9910310a3e24882c4803f373c0b5801f051d0b16799881c80330064162428f80320a3a10ac01904290cce00c83328a870064330454180321822012c0190049005e00c80168a5f006429743f180320fc21fcc01907f1146e00c85548a0f00642a144e78032167a0f0c01903c1136600c8ada899f006455e44cb80322b42174c01905d112ce00c8ad6895b00644d64477803216ea034c01900d111ce00c9122845b0064116446580321dd2037c01900dd110600c8764887b00643ae42fd80320bf221dc01909cd105e00c85b2870300641c0440980321cfa203c0190e71078e00c81e287ef006426743a780321c6a1bbc0190e310d9e00c866a86ab0064381431180320d52187c0190df50b9e00c86d283f7006420341f580321afa0dfc0190d2506ee00c8408812f00643474077803219ca030c0190ce1017e00c866680bb00640df405b80321992016c0190059013600c80768097006417e83568093169c2704047892a34a200cc5450031006e07d8e4c80333abc00c8f330096016c0aa81f5009a012492989930036348c6f28d1518f611143dc81670ea5006e04b82e08033012c02d8eaf003212ac25987cc8033006c00c817f02da011c0248cfd05e213ca025cf691d5e1f5402581f50ff6125402e8dcd0fd61284693405d8ff612643f092530fd6264c25084631a45016e02d82e7008e01240fd806280b70c3c188804b03ea12541738f6900ba016c023804900be01840dd875f24a61d4c2518eb90e3a185c50d8f770ea21d5c37586e90e9d0c46173804d008e012418781bb093e1d62187c2e7061b3da41a342e7808e01240d742e180ca018a0facf6903ea01242a2804713be1d6c0fd801b003205b43fb8813012a12ac168c2f119f907d67b480470a8a01240d784d92329012e2a281f5009637e43a541f585ce07d439e82e10636012c3a5805d00b6011c024805f00c21cec187872906221ccc16b82d1061a1c746f38f4502aa06ba168c5530e920b440f3430f8e7607d439e867b0d3e3b2c33e8725061a154c3a485f903cd0c36170831b009a1d3424f8e7d0e9107d6025874b00ba016c026805f00c20c3c18681e70e761ca43998277046607d41b342e785c2006c00c8e3500921c9c02381fa85c3017402d81c305c2006c00c804700924654173872685c30b841ba872685c305fc02e805b008e) (ReplayFast.packedGroup 6 0x38ec00b822703d61744886410b84561df2084cae900c9041618b800e8207079c15b832510e903f617683888027053c00940f588aa150410a40e98e221b1c20e828e81cb1c4438f8f6281c71b143638dd50e223d8a005c6d50d9e19a4320800b03b10386033801881b3019c0de401380ce004a065c23b04c5031e7218f4701da0c0a061c1b3030e018a05fc301159502f66848d071a1902e62c58c86813b0bac15384748137075c8cc405f8b4e10042d38f6d00be08f42a1810b07f1017e7b6825f04c6079404d809d00be105a00cc0b90032042443040199ed2218c799801881733da4431849d10c2126400c401fa0a6007a044c315001d006605688570032140442c401993be215c7b48863017221540448ddd080a3cc41ac84590032015a05cc861015a218c24880b910a6377c1478f650e3a185c7d940b98b2e1f04428408990c2165c05c8ec510be02f423e847b015a12442f3853d011220a205ec405121e116205cc32910a102ce4c58488814f02e42a883aa814b102c1af409980c615fc08c407b8b12175a03cc5a7099d01de6ee80c680b30d742e34057834e3ee202ac267048d01462f98986809f1154760404599ce25f4639403b869a3652018c0b304610056480849711ed004e14281b8801f34040098015185202fc5f680c31b4601440088da7001e323c03c8c5f01c604d46d682c123be016432886d700620ef46d54031896e063200ac01300a200446d3800f191e01e462f80e3002a448481f8cb502fe36b416080590c9219047f68dab077a0efc6d191e90976026200ac011001e323c03c8c5f026a2fb416081bd02fe067465a8a5d00a9004e0088da70076004c0228da28027004c01d80111b4e003c647807918be038c09a8dad0582477c25b80591b56192432880570c821b5c00a8470802700ec0088da71b5a12ec6d1803100260e540278ee8802700446d3803b1b5a12ec6d184b71b5601e402b80111b4e00ec6d684bb1b4600c425b8dab1a02003c160807707920f5c6d0807b0196004a03dc011001e0b046d38c8f00f2317c09a907480ef01e462f800f191e37f48068cb514ba06143e440318022369c01d8dad0976368c0688d01001e0b04647807918be038c09a8031008205fc02c86490c9a190400a8eab00ee36748f4902d0bd2040a03bc3ad00ed00560088da7001e323c03c8c5f01c604d42358015020501de10381c7029e013201dc011001e0b0401d80ad002a00446d3800f191e01e462f80e30f0e34040078c8f1b5a477c0c28191019a32d44c48d9a807702b400a80111b4e003c647807918be04d401880412252360c0088da7001e323c03c8c5f026a071c6ce91e908de1b3436786470c82047c16c902c802b00446d38079073e0e6c6d18d9d07760ee40ba4011801e323c03c8c5f01c604d40088015196a01ec680803b0206253452e403b814a368c6d6800f191e005465a818500f6018c680803b00f2317c31f86450c8e1bfc22384a1094636841d480a700ee23942ab88f080f7003c6478dad002a32d40c28011014a368c03c8c5f01c604d4680803b00ce040c3e490c50c7e191422386330c8e36841d480a71b06046c1658d9b1aa606940c483e5185100ee0078c8f1b5a005465a8185002202946d1807918be0a5455982d30c7e191421f84470c8e368486b83a9014e360c58182cb01c100566d68011014a368c03c8c5f001e323c01d817f1a0206740cf8c291b36030c26f8da1075202f40338295156618fc3228647002a01ea05ec07918be003c64780a51b4600ec0088dad1a02067461480c309be36841d4819f1b3605fc07181350206431432282c900f7029c6c1403b9a0244446d68011014a368c0078c8f00f2317c07181351852477c06184df079e018c6d084b91a0236ac0a88e3323a62fb47c680d900f6443c1e386370c6a109c321862d1b3a04148768399052a0d9431840119a022adc052800f191e01e462f8011075e0ea46d0803b0dfe111c6d6403b9b3a368c0078c8f0c9a1adc8838dac8023103c0528da3001e323c03c8c5f01c604d401880411a021e8421f811d0c9e193434b80a71b0601dc01d8d530312004406482171d560e4c6d09083078d029e0078c8f00f2317c09a8031008201842e980111b5e03241d08ac080ef0a540078c8f00f2317c09a80310082360c0fe80770022032410b8eab22620e846ce81371b5d00261c98008814b458c680407d9e66224203ccd0100f207dc6d140799a0201f403c8cb5017a033461480a5014d03867208d52814f369c0078c8f0302039c6d682c1079e440c02c40a59a0201f40698bed019a30a403c8cb5001e323c6d683cf1fc636ac03fc42b085901f68648d0080f33404799909c808b12ec6d6401387723672007cd011b5a01e46d1807d001e0f3c0098c28801f01f47d1807d09d632d4074800f1b4e01e46d1839f1b5a12ec022843f02fe068461480c31fea18dc31e86af0da21a9425a8dab2046108c4138433081e36742379115027e36846c182a307d101f6022838300fa317c0a181b901a62974106407d801e369c03c8da31b5a12ec0564079808a0dec6ee404f87ae3682022cfd50bfe32d40078da71b5a05fc0d08c2900fe391462f8045009e368c02b8079077a297203ccc5f01ca369c09e807f02fe44e40814057877247a2027c4bb00c9011665a8c5f01ca)))) (q (q (q (ReplayFast.packedGroup 6 0xd0c2f640e182360aac8fd83ff0816392c3d880db22f60f0a009c02d01ce004c0ad8355063604ac8bf8067031a03840f38489080a123c26683850a7e153411385990bd61c4c3858ec71baa05e415e415b8026039c2aa858081ef010c2de8cbf0c3e191c329815b01ee31aa09dc9df0275089e4ef83388447277c76b422193be1daa10ec9df14e5086e4ef83048433277c217420d93be2bda103c9df242507f64ef831683f3277c49741f793be26f20fac9df123d07a64ef88dc83c3277c48041d993be20da0ebc9df10e5074e4ef88a283a3277c44041cd93be22620e4c9df1165071e4ef888c837f277c49441bb93be26da0dcc9df128106ce4ef88b68347277c4ce418b93be24420c3c9df127d05ee4ef89ca82c3277c477415393be232209cc9df127504ae4ef8ac88027039c016801313be0c641c28607068d004e0738441050a3d4401680e7050a38bc22082f505ee17141fb8537080a04ac0a990f90ba2004c2e78223182e184c4ef83a3050a38bc0c591a708260c6409c8f8f03a6095c12e811f14e21f6410c86fd03f2068a09cc54d070904860c58223234e104c2c3845b0499039e4ef8315005901864ef83148027277c0168013062901060368260802700b42e285d10082054c17b828f0026018200ac9df00290186031858708b50106309818680131114004402d805a184c2e285cf050a01840738aeb008210240b38437010638dc8a281e1068e0c0484a40f799462afa073c2850ac208ac1d8404180c20a1401685d10b9e039c0b38e431e9e392c2de87f119fe31cc66c8cf907a633f457c82190082110c8e440e78812018603085c5022d0186073829b005a184c2e285d10b9e0d0c18e8d931b3236541cf80611ace032410c80f70526160427081451916010409c83570aa215342148ed51aa23644278817b0a1d03de6cc8d9305360a14015802306ae15442a680b71f1e0e1c6138d51011e36441e687e881db15841ab40e7805a173c575806185360184063c613010b0d0c02ac31d19e900b630985c50ba2157c1ab8285018e03b407b802d02c2392c17487c309a500b607b855f07ea03b40bf85c5018e05141ab856b0c2617442e7848d07fe1034205802d039207348bd850306860c746c78d991b2a322c6a88cb31b2213c407382b4805b150c01681e9010a00e48bd8343063a015207bc55f01da0d5c0b3830e81db184c3bd80f313be174406386130ef60ba424785c5028a157c1ab856b05aa0e14120823f014e07a41a389650072483c047802d0816160414082ff043a233446c88b905322372063c2850abe0d5c30985c509c20744076877b018e1174079caef024103b66ee8ddf089a101a063c77b03a203b40dd829105fe031c7a681b281db0a4c1a280ed01ee03cc0d9c21d0f7a0a3a0d1cab718e9068636f8f430305065678880851cfd00364ef919c8013002400685a0831b277c18c418b869e27fa0c4c2c317ed05f64ad8f6913be25840c489df12c606540c6895312c205f40c5418d93be06544a9818d12b210144b18961094e25542428ec5091e09f44af4195831a25640ca8ddf117906564ef818d12b210144b081950e3a185c4158a1b08aa25220cac9631492250a0c6c43f1056277c4b1896112b212540c689551cee1c7430b818a831b258c4ac818d1e66255a0c6c9df12c2125425185b70b2e118c37080e5097e1b2c2a883e70d6638820c5c6e91eee3ecc0ab836f12ad062624a882a81233dcc8d0830b033e0242082c9df020902264ef8088830f0d1c22040c5818a298a0c2c4632445060614f810682eb149c257415f851e0cac0f3415d8b0239320acc1470a61053e2528194822f009c010811682973d0c60682f1181504f6696819118fd04ee0318493092a24a209bcbf317de12ec5f8413598c6318425d8c64825b16b41be84051bba04a60b28214811f023c34d412785563e3c0e9411f99b6338c0c98c06806f169c01b411b8b4e0a7c189401b8ba2006a08ccf33105d031616287bc805f086401780c5049616ba085c4a3094e26a202fc10b145a017c5128405023221bc033811b08aa283208dc11910de019c2d3849500be289419184e11bba0a040aa8f57133615dc805411991fa28b47998a1d20061c2c6ea8f69146a29244cd410b9ed228d202fca2d13be28cc7b48a350b6e21bc24a8501143a042c47e8337231a1ac41978a0d0e3a1c9423086170c361ba450d835302ae274c13a830b0932017a085cf69146a277c5198a2d0a02287408590531419042e7b48a3513be28cc5168501143a0ffc2518f811bc903ee2ac83568123005c0488573002e02442ba85170a3e0a2478883071caa154407d862f0352376408440fb802e0a242ba85d30035024604885a70baa046c08c40918216046408f8017051214640488e551ed20d1c07d810881230a2417380910b3a0aea085c1190512005c08583070a661d1c04881ed0575042e08c82890216409c035814b242e15740df8e54823f0a242d382eb062607d41ae86c882333aa41448e3b002e047c08c8306823f0a2471d801720aa395408cc5330e8e0242053c0d1014d005e00b85a7023201cc03582df0a5e15942ed411d8c26176208cc0170b4e12cc16e85210bb5005e14481190236393400b85d30ba2496c72a862f10fd046e14480fa8233059c14491a1060e409429980fb1c9a) (ReplayFast.packedGroup 6 0x38c194806324062b340c384a3094e0112006c0c902a600e407181e10b7207a4797800d0151042e07183290b72472c0f440c9812207842d8816105ae0a3c06486871f960dbc0df40c981c60ca435583508123038c0f085b903160a1c80581e8808b02ac76281f8801b19d4006401d803a169c144804509c20192022d17f0122059c6ee89bf008a1be44d884a11eaa373c4dc4091803a0dd418d81671bba011400d81e701221234085830f2399024624a818f1f76186c30c835106a613042618217027e03241cf80910dd21c2c6ea86dd1d4a265a048c7630ec2405200dc28901220c2c037801700360f4a022c1a3008a079c0be860d00ca05ec0fb84a30dba1c8c30c818520a606ea022c01d02fa07dc19f817b0346079c03284a30dba1e1439182d50c3206140dd80450dde373a022c2891c9a0aec7228f2f008a07746e7417d8aa60072095c2f1025505de05e826d0a9e303a0bac5c30641055e0ef8a36829f0c9c0a7402f832200ba0aac48300b900b60168152827725e45744131842e084c66d850d1981048e246817f081a377409181310305048e0bf8340806310841c54005806200144cf84a3132d03960ba84d680231744008803d1c9643ec1c48e2280f3169c03c85d70766132a071cf69037102ae0fa80ab01c603fc7b4892081c702ac09183fd08aa239447a806303ea0b5c1478a1b0e2e186c1a8831b0652183449040ab922e3ccc48a83fb00c6118c0aa89210b6e11a409d81f509220394365844906e6038c20d83611e16127c48d80ab12390556091813d8c1a184c00782ef041104ee09181f50b2e24542cc88e505120e22091c12305b62482091c90506463ccc0fa8063122a03fc801891708d21c2c2db90d881ff37740318123080a04ec09e87170c361c5432c870b1baa0554147817708aa03fc19491cf1c1a48844768ec511c903fe47b80ff11c104ee09d828e827b400c33c89251f321ba447386eb1181048e03181230e3a379c30b9003120e0c8c3848155080a122c28888f68247018c2fd84191cfa48840918597092204f448287c111e904f6762821111fd048e4938ec51229045e7118116818304f46884007805a05f419780c1000e0d42060c02d02fa0cbc35486a70c2e37546f68e111cfa4634255819c800f00b40be832f024606b40ab86790f1e1c4c38587171e0e375432e861b000e38448c68353033a12ac8be8a49041a04fc10f84710daa1b34340864704f203040cb91790331087e1d1839b0ed9083633c87150c32131406482790d061b0c1f584e307321db20d6c1d108c206b20e8c5a30a32023a0d6cf3302fa048c016824d095606b401e8dfa835b048c126817d005a25bc2db86b1092a20ba0bec1231ed23ccc4ba41238246400c87880ac824700b47b487150c3206b40e884911c3e25ec2028f69107206f40bc870702fa254409184e882fb06f40be41d1835a3da44c141ad8e163754016832f1c2239f48c6803f033b06b44bb403f865e1c5c30d87150c321c2c32e8dd50e221b1c2cb8491135e2924255819d06a20d4c236846b0c02032410b857d04f2107c33f803f202906b64b68ec512fd067624884ab098500fe8bb803f0331063e38b87251bd905f622a80f282f307f422a818c805b3da4031817d02f222ec16b81bd031a339c016800e82f3232c0be85a7051e125428888bf051213840bc88c3094627620bcc3ff062505b6178800e82b7019c02f40cba2da032a095c17f061a1102090d1c50919045e03a827e8227128c47c40f780e601ac23e852e81cf1524073863b0e1615dc2f5405f8226184c02f81e6813f3ccc106405f813e08dc07b80ad013e017c0568f1b1d961c5c392867920063a0c44d836f1161017e04f887500be039c385900306de21a2089c1051ed2079c04f8113001e0184375805f1162460443a405f846e07042a485391cce017a089c23701ef06cc0eb85491ccd027e056809f1ed2220a04fcf33013e21dc0e881e724ae400a073c237066a152476140e19be2400c08c40c39eea3d0c184408f8bb6004c2ea40859c8a393421c8147238101be2d28f728083459413389a50d3a15bc1da821e805f063c60640138c26004c047802f0ba201bc08d82ab061610342058543098e0214241858700820d0c18e80bd20d6030a042c40b081a150c20284890b0e0104154865a80df004c047802f0b8a045c042828900dd023e00985c50ba2038424c808e81c3038400982df07e6123c01782dd0b8a17442e7861309b2044c0d6834702fe4804090814501ce0b8c22a804b02ce139c205854d0ac206bc1558203071a41ac814803307861fc41b8838f01ee219413286bc82434804032411381da07f4073857919e903b622a84830881039e0fe83d281c31744009802f0c2603842449185078a157c2688215080a0ba42c382f703f903862e885c5002600bc30980e10b9e43042c883dd15d6116c2448485022e020c202806505c205b40a2812081c30ab40778113080a0ba2047c38905460c7a017c1bd005e004c16f85cf1c96121c06d8aea8013309c6458d951b2200246c9402f805e004c16f82f8805f173c2e2801301c2139c16e80ed02fe17440738581091a0a2c725819d0336067c0698e5b011e00bc309831c805f322c6138beb1b2a36640178d6681cf173c2e2801305be038420281450906139c16e86130f62)) (q (ReplayFast.packedGroup 6 0x81c00d81d9015a071c2538a510e4219f43fa81f30bf219d40e440198032079c0038f690366006c0ec91f503ad006e02f80071ed206cc26681c7015a129c00f8ddf0035007e0038f69036613340e381d31cee1c7c346801f0f7e00640f381d7044e0e94789401f815a001c7b481b3099a071c253801b837a34b4030802e800f006c003802f037a002c05684ab00be0b4404a401b800e02b400d805f003e1be44428547094e21ac2fe871d0c2e400c03e401f815a001c251805f0df2007c3858dd51cee0aca00fc05f02ce007c0568007094617ec33c9003023214f43748103091e079c0c7823304ee19dc1248def03aa00e444a401f815a001c25185b70bf6040c300871f0e3a1a3430b80ad2006017c0f387bf0032001c1c290530a9a21a420888968037006c6ef805e8037001c00580ad037a12ac202801b02f233f200dc0070016017c05682450036007c003800b00be101422a80190a4621a200dc03f2005001e02f809b0b4e0a24056801b001606f47b48007013e138445284a51a4d001e04d805f0512169c270848f00363da400580ad114a028c2528ecd000e226c374870b0cba373c1578874803702b402f809b0512169c7b4801b1072027c37487130cfa3b1c37c84e10206223c0f3854b057a0e943fa409b81363da405a80a380be057c0f3823b0016131c44780a3037a052c01740b580be026c6ef80b481373da400c88390b3202b407087110d0e026c458803903aa466204dc7110d0e026a05ac01900be45fc45280b5116a153406140b580be45fc064888f03ce02d443a40c98df2017a061c38500bd02e688580dd238902ce8b68015802a13ca055c0f5001d020601780ab009e06dc06683751e66003c02f848d0b4e385c1f18081016636cc1de8ac28167003c7258e4d057e07f412e851d0abe0e42040c3751c2e3774032805f009e06dc06683e7026a020425d8cb902de392c6ca821d026d02061ba800f1c2e017c02781b7019a02ac3ed8e4b01022ae415f81df02a902ae02780ab001602cc0db40ab82fe00ba003c00703b102a60fe8e4c813b116c2c3866e805f12342028621005e10240de800b0256013a017c1bd0246002a00ac015005e31d2048c091097609ea048cc911aae30ac6b589851b09018e110843c80c3018c0de801302d20bc4030810f0ac22042031c1bd012101860de809100da024417880630616184c005811f013a097401c83850ab2157c2a881ef01ca004c6e6803d022a20342478033077e0e7403084ab095205dc4d840618b82039421f800b052e1e5c0ff40498016047c100804902ee1f14030409d812208ec2c38613070a15642a880e51b9a00f42d685250785018e17882f500c50246048903f01950246309800b068e0712044c00b0112024467481931811024627f92411efd022605c819303222fea031c23b098e030a030c1ef0c461b041f6877e80af0c2c1a1404f830606c4005404980160f544d884a9138d003e0ad81bd009201840ad800f0016071402b825a8093056c1a04045955a31e2016c5ad1cae0f0a00ac02f03262fe2007c061002a003c67e801581b2017a007c05f02b6002c57f8afd20c640fc3de400d880a48242d6400b802a0124044800b005a013c484400b81120124007800d00c6002c473850111d100b60448049001e00340318045005a383c469850111a901160068063051e286c3858dd50112012402284cd070a03942a68eb914a2236a044c049008a002c007800d00c623c4495893101d2400a024c00d00c6011400780ff1256400c388868700162852022c613027a0112007c0490c26003c00580610092183430980fd001d01260448091003e0ca4005801511c63f1c0244091802a007c47940899206002c47882d706de24f4006918f0c390116044800b802a01147b4891300160034031804f121203fc14781bd013a1c1a027c0490e163754031801509461b744794049801a018c00a8679200624341b78906808f173c5754045801600341478063037a1c1c24a80470026122417885f70ac2144a005c5a7008a1a2c024804f008a003400a891301fe11e41fe840f037a10fc2d38295068a2bbc07980531a1207f408d8037054a0b3c27d824519d23114660855908e204c4005404f8c26012602280910092163c0274091868a2bbc7b040459ed20054022890900c6003448985010932241a022c2891ed2011418583471ef50116006802d00c6011449880911eaa1264495409181ca1a6424c847f12d10116006848f0dd2018c707804509462352022c7150c321c2c6ea8063091e130436e849911ee118c46a401581223ccc02289030152005414740a9801a039c4674045851e003402287c11e663da449584970b52237a022c00d008a00b404880a90af615dc1718aef0a2a0704799800d0b2e234a054c00d0b2e16642ca892b127a37cc4784045801a08d402280a912063afc7658717013e1ba2054c00d00c60c8c05485770af64194385849b051d02a6006832305ca1c741b180ab14861b8c8df870b11fe386476281130a59024617182da808b0114309800e808b091417181fc801b0784006813909923ccc0df859b008a07e41fd80e3065216e42f0810b0e421c7c76386cb0e02018c23184a31cca112c1b982cd093e061c31384f5015614242a883ef23f20f041f040458122154c0f0816105ae) (ReplayFast.packedGroup 6 0x23402d401d805e002400b8021003a44dc10d401d803a019c004801f01aa088c1448036803b008400481fd23e2019c0108065003a136400984bd0ba615d200ec06500ce002400e81fd0512008400f8c3f0b4e05fc86082bf1e5e008c01885bf02b2116a018c01f031209ac331402380ce005c06b85870b0a156c03c401d801200740fe4021803e002401083bd00ce430400b81fd0512373c00e800306ae1534018877f01aa00da010c067223247ec1df80231e1607f484181eb02e50026004802100263402010c01f0012005c0108fa1057200cc0638b02806714640f840098042007c841803301a6113c725800880673da400b80211f4200f2010c067005d005e00f8017004200cc18781fc8067005c2998385006609547b48035803e0d0c18e8258806714cc1c2800f002e007c53187bd049e094c02883bd05be40040204017802e08e411e805c802f3da400b81fd0066110200bc01f005e019c14180351ed200ec01e852b002e011a01ec01f06861a2201dcf110a8a458c31240378fbe09fa01ac0d31edd00ce1778342803f007c01740258b86009200fc01f0912123421281ec803f3da4019848900fe37742468e45009e007c777403380ce169c6e783e28063080c1378204800b072c002402b863a0d0c688402780ca0262012c0ef2025008653180030189006e17988d0801b00340fe82ef0b0e000c432400d80ae019a001c003000e12647b483e7001a006c033802115d2042412684051bbe11642d6838104d204b490090cb1cae0c7401d402187ce3da4001800d0036001c0338021004a00ac1ad8d0107521264003806704d204bc050807f004e01ec3e782bf1e5a4622013c3a9004e200c0184027800e019c2d383c30b9213e41ed8170804b0ea403f800700ce12646ee8e17004a1234711812f22162c040138e4d00ee02c4019402b890604a2010c003001a340403f8003001a006c0038067093202843018021077e0ebc265804d0266009c246816502ce001c03385a7042a0a942d5802b000e019c14a81fd048a3d4c68b880719ae17d466340278b1e102c20182be8043006c1f38f6900060034003806704d2126430180a100fe169c05280210b1e120c6578035004e175c15f83b7009a051c0d7866d18a100d603385a7234209fc0ac87710d4241ac1e140338906001c03381550066468471883c28067001c03382690442009e2d38145068606c2010c00700ce04a4246401b8036002c006800309320084060800f00163da4017816921620f9c74684e51e9e1cbc379856315d217042ee807300e201ac1269081019e0f0c8c88435070e06548a2833d082a047c681802b0112085c01a8399009100860078021005d006e017848308aa006a010c2f11a01006e00680031ed200bc00580f304d23a341a280c0801b00347b4802100061264013802f00160d2474680150036068481f8968804f00347b48021005e120c0018455005e01840058499031a0d1c0e281a1207e45b44b4400d804200bc2418003091e009c017816902d60f9c019903f07861c3c00640339ed200bc00580330b8605d427082fb002900ce017816b02d201841f384590b5a1c3c1e1914500d61cba013c43f1ed200bc00583e7001e2b2c2d383490202004c055800d0106021c3f681c5007a0b3c2b382a5006e02f468484fd023e00cc10585c100a61f148944021800e019c2d3800309323da41f3801300420dd40148065005a388c03a807f004e120c1898159051606d472d91ed0cea2b4c2a88583035500b618e80bc80530dd4009800700ce169c24c8ddd09c205941d38acf00523f841c085db219603ec2ac802d00a2090a014c375007a0152010cf690042377c1a140219ed2004c0018499003e01fc2e680210685009e70b802515ca08740fe83c30dd63272010c075000e019c2d383e709ce059c8d0804b0df2115408b85df02b21a84012854d017241ac107880500861fc41e1888b193a0e8426a87af1fd1007e009834305fa059c07d81208007001c24c8f6907ce00fc0de87b100ce1e84010801f0026000c0cf8e17091a2b9415f91c503a2089407d4003802612643d887a1000e06f4033908306ea000c0fe800983a20a72001c1bd06ea004c24c87b10f42001c0339083063a177c33a80090102000c0134009837a12643d887a100ca05fc2ff898b10060e2c004806d00bd007e01f84990f621e8400381bd00ce420c1f3802906ea0114241801e80d30c7402fc0911615007e2d3852f0bb2007c04b80d30542099c08240458f42001c03385a7091a01a413880cd036d00a60de87b1033e0094246806901a63c741b883c2804f12340038067036e45040a18155090e0d9c0ab4021837a12648118029004e0084283403f87ce00e420281bd1bba066c22c4039893200e40508d54807300442028007037a37740b28067033601fc256844f0056117c34a83c2803f169c0c08312803702cc0054019a46a06440224007800e3da40d9801f001600e400f800b000e3da40d9801903a616dc258803f015a298438f87230d96186432f801b039a075c828814e803702b400f800b000e3da40d984b10b6e006c7108e1f06e6123c2f8403f800e00640e9801f00163da40d9801b03b2071c30287210cfa09cc0f34019880a017c22a801880730cec0eb401f80be001c0eb80071ed206cc0f3832d0df2))) (q (q (ReplayFast.packedGroup 5 0x6e1a1800f0b4e176c2ec85650ace156400084650012006c0d380df0ada014410c82b88037003c2d385db0002119428b81b5015e0da200cc005002e000400484ff03ba262c84184870386036c1bc817f001e006472691c10a2e076c03440198442396c0344005802e001400480010442006420384831a66024a00cc01700c6001200bc1bd001500160078e4d051610f424c800f1c9a0a34004828b0b1e0ae40008165080e000c6998481000a11dc00b80330e1a441200bc00f000239342c780090516101c699848102ca000c0028b03002e113c1de83430051005e0078b03057200041e184b30b0e07941214005877200e467b4001801e002403882df000207f4002829d1c9a10ec28c828d23820544005816503c50016004806b000207f400782df0b4e05240a68141023a002c00a816514460d5a000cf6900020c741a180050aba005c0a8853519e9005e00080050ace002400780f70ad23da41a182df020e00340a4810d0276009a002cf690002003c16f8005238200340a48141002d003615f82571c990016007800105be05445818f69063a0d0c0368cf480033da403880010cea153490e835680030004035800b000a051c5698b0e800b0004005800f05be00240028065002e06a4722831d005602f42af856523820034042401780160014032806b001600240b2831d068606d405b83ef017900560058551161d00160928fe68003003c16f806b00e2002427f81dd02a205244c581bd039e31f40028369000207ea002c00f05be05fc306831d1616019404880050abe15948e291c102ba003628e82be801700341a28009001a002c00b80151d2e03e4007808701e9005e004800d1f5a13940788e5d1d1a3cd4039808b098e14ec2a683870b59003600c8347001a0024030800b002e005472e806b228a006c0e280ed0319005e00c8347001a002c81f801f002e029c00480870906007405d855106ae15c417f858c803f10d40044019868e00340058fa3013200540098019004a0074053882d0a360d2c05e401da2da002200cc00901d60d1c006809900c246141888377017e06342d3805901390036004816d0019005e00c879c801b002400584db086a0302004c009001a06f4033806f0f623da46ee8dcf06860c743d0801d0a52005c0e1401d801200340de806700de3da418e83430912000c00f83bf07720e4200bc143010100367b48009005e019c8d08017098e137401a4009802e007c004801d005e07f410d917f0042058c0068f148043377400b802f00ce169c0108b0701f6023a010c7b10042373c3d04021805e019c00481fd0512005c10d81a50b4e00741b5837f024e) (ReplayFast.packedGroup 2 0x367b4800500260d0c18e801700020024884806506da00442e985750562131c91b4005800a005400681070ace4702006c00f001a02a200ac005002e006400d806500120004884800f0686007400f8465002a470415f8e4d0ae207f412883d90c1d007e068802c803b005c002801900360d0c00480011065)) (q (ReplayFast.packedGroup 1 0xe004800102ce06f2000c009000603ac0008f330221000e7b48005001e13647b48343063a001400b800f0b4e004c00684e104d20a2c21e80031b25) (ReplayFast.packedGroup 0 0x380010012059c0018f690015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25888 : (runProg 6 (evenMask 217) (s25888,get4 s25888 0) p25888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h87 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s25888 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z5411,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4824 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R Z5754 u112 112),Z1235,Z1235⟩,⟨(R Z2290 u112 112),Z7220,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3550⟩,⟨⟨Z461,(R Z4964 u91 91),Z461,Z461⟩,⟨(R Z1495 u125 125),Z6162,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2660 u123 123),(R (R (R Z7452 u16 16) u30 30) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3837⟩,⟨⟨Z716,(R Z5176 u112 112),Z716,Z716⟩,⟨Z1805,(R Z6534 u30 30),Z1805,Z1805⟩,⟨(R u57 Z2928 57),(R Z7695 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4214 u87 87)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4745 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5472 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2164,Z6976,Z2164,Z2164⟩,Z3352⟩,⟨⟨Z281,(R Z4871 u78 78),Z281,Z281⟩,⟨Z1316,Z5816,Z1316,Z1316⟩,⟨Z2406,(R Z7298 u16 16),Z2406,Z2406⟩,Z3595⟩,⟨⟨Z518,Z5011,Z518,Z518⟩,⟨(R u32 Z1556 32),(R Z6290 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7479 u16 16),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3884⟩,⟨⟨Z736,(R Z5225 u87 87),Z736,Z736⟩,⟨(R u4 Z1837 4),Z6622,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7753 u30 30) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4773 u78 78) u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5537,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z7071 u16 16),Z2194,Z2194⟩,Z3413⟩,⟨⟨(R u4 Z340 4),Z4911,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,Z5982,Z1339,Z1339⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7402 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3691⟩,⟨⟨(R u68 Z574 68),Z5056,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z6354,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u53 Z2817 53),(R (R Z7565 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5292 u87 87) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),(R Z6698 u64 64),(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,⟨(R u124 Z3089 124),(R Z7822 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4403⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4797 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1125 u118 118),Z5579,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,Z7139,Z2242,Z2242⟩,Z3488⟩,⟨⟨Z387,(R Z4937 u91 91),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),Z6058,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2601,(R Z7430 u16 16),Z2601,Z2601⟩,Z3758⟩,⟨⟨(R u109 Z638 109),(R Z5100 u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨(R u120 Z2894 120),(R (R Z7631 u64 64) u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z4121 u87 87)⟩,⟨⟨Z897,Z5338,Z897,Z897⟩,⟨(R Z2026 u101 101),(R Z6789 u16 16),(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R u57 (R u53 Z3116 53) 57),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4701,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5422 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R Z6935 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z213 65),(R Z4853 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z5769 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R Z7247 u64 64),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,Z3568⟩,⟨⟨Z470,Z4970,Z470,Z470⟩,⟨(R Z1499 u125 125),Z6190,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2666,(R Z7456 u16 16),Z2666,Z2666⟩,Z3868⟩,⟨⟨Z720,Z5186,Z720,Z720⟩,⟨Z1815,(R Z6553 u30 30),Z1815,Z1815⟩,⟨(R u121 Z2934 121),(R Z7702 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4752 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z5479 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2174,(R (R Z7000 u30 30) u64 64),Z2174,Z2174⟩,Z3359⟩,⟨⟨Z304,(R (R Z4884 u78 78) u112 112),Z304,Z304⟩,⟨Z1322,(R Z5852 u112 112),Z1322,Z1322⟩,⟨Z2410,(R Z7303 u16 16),Z2410,Z2410⟩,Z3615⟩,⟨⟨(R Z540 u91 91),Z5019,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1560 32),(R Z6306 u16 16),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2724 53),(R (R Z7485 u16 16) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3980 u78 78)⟩,⟨⟨Z743,(R Z5259 u87 87),Z743,Z743⟩,⟨(R u68 Z1853 68),(R Z6642 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2977 121),(R (R Z7763 u30 30) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4778 u78 78) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z5546,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2210,(R Z7077 u16 16),Z2210,Z2210⟩,Z3424⟩,⟨⟨(R u4 Z353 4),Z4919,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z6002,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7413 u16 16) u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3715⟩,⟨⟨(R u68 Z583 68),(R Z5073 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1605 u87 87) u91 91),Z6374,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u53 Z2821 53),(R Z7577 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5302 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z6733 u16 16),Z1977,Z1977⟩,(R u124 Z3093 124),Z4420⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4803 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5710 u112 112),Z1134,Z1134⟩,⟨Z2249,(R (R Z7171 u64 64) u111 111),Z2249,Z2249⟩,Z3495⟩,⟨⟨(R u65 Z415 65),Z4943,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),Z6078,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2608 u118 118),(R Z7435 u16 16),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3763⟩,⟨⟨(R u109 Z644 109),Z5110,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u102 Z1744 102),Z6450,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2904 120),(R (R Z7651 u30 30) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z4156⟩,⟨⟨Z911,Z5372,Z911,Z911⟩,⟨(R Z2052 u38 38),(R Z6828 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3180 u30 30) u64 64),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5429 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2145,(R Z6941 u16 16),Z2145,Z2145⟩,(R u124 Z3291 124)⟩,⟨⟨Z249,(R Z4859 u78 78),Z249,Z249⟩,⟨(R u121 Z1280 121),Z5782,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2360,Z7259,Z2360,Z2360⟩,Z3579⟩,⟨⟨(R Z488 u78 78),Z4977,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1544,Z6206,Z1544,Z1544⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z7460 u16 16) u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3876⟩,⟨⟨Z724,(R Z5207 u87 87),Z724,Z724⟩,⟨(R u4 Z1822 4),Z6570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z7734 u30 30),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,Z4274⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4761 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z5493 u91 91) u112 112),Z1023,Z1023⟩,⟨Z2178,(R Z7008 u64 64),Z2178,Z2178⟩,Z3376⟩,⟨⟨Z322,(R Z4893 u78 78),Z322,Z322⟩,⟨Z1329,Z5935,Z1329,Z1329⟩,⟨Z2420,(R Z7342 u64 64),Z2420,Z2420⟩,Z3633⟩,⟨⟨(R Z545 u91 91),Z5028,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1566,(R Z6322 u16 16),Z1566,Z1566⟩,⟨(R u117 Z2742 117),Z7492,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R Z754 u111 111),(R Z5267 u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1860 68),Z6658,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2981 121),(R Z7773 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4784 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1107,Z5554,Z1107,Z1107⟩,⟨Z2219,(R (R Z7081 u16 16) u64 64),Z2219,Z2219⟩,Z3430⟩,⟨⟨(R u68 Z367 68),(R Z4926 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1363,Z6022,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7419 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3727⟩,⟨⟨(R u68 Z590 68),Z5087,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6398 u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7588 u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z4060⟩,⟨⟨(R u65 Z854 65),(R (R Z5320 u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1995,(R Z6764 u16 16),Z1995,Z1995⟩,(R u124 Z3097 124),Z4546⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4808 u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5719,Z1151,Z1151⟩,⟨(R Z2266 u60 60),(R Z7191 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3505⟩,⟨⟨(R u65 Z424 65),Z4951,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨Z2623,(R (R Z7441 u16 16) u111 111),Z2623,Z2623⟩,Z3787⟩,⟨⟨Z659,(R Z5150 u112 112),Z659,Z659⟩,⟨Z1762,Z6470,Z1762,Z1762⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z7659 u64 64),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩,Z4170⟩,⟨⟨Z916,Z5377,Z916,Z916⟩,⟨(R u102 Z2060 102),Z6851,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R (R Z3184 u30 30) u64 64),(R Z4653 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4735 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z5462 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2156,(R (R Z6945 u16 16) u64 64),Z2156,Z2156⟩,Z3337⟩,⟨⟨(R Z254 u38 38),(R Z4866 u78 78),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R Z1310 u30 30),(R Z5800 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u109 (R u102 Z2379 102) 109),(R (R Z7291 u64 64) u111 111),(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,Z3589⟩,⟨⟨Z512,(R Z5005 u112 112),Z512,Z512⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6234 u16 16),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7474 u16 16),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3880⟩,⟨⟨(R Z730 u16 16),(R (R (R Z5215 u87 87) u91 91) u112 112),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u4 Z1831 4),Z6606,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2953 57),(R Z7739 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4767 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5508 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2185,(R Z7038 u16 16),Z2185,Z2185⟩,Z3386⟩,⟨⟨(R Z332 u87 87),(R Z4904 u87 87),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1335,Z5966,Z1335,Z1335⟩,⟨Z2456,Z7365,Z2456,Z2456⟩,Z3647⟩,⟨⟨(R u4 Z555 4),(R Z5041 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,(R (R Z6338 u16 16) u111 111),Z1571,Z1571⟩,⟨(R u53 Z2758 53),(R Z7511 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5276 u87 87),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u102 Z1961 102),Z6674,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z3012 57),(R (R Z7795 u64 64) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4790 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,(R Z5570 u112 112),Z1114,Z1114⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7128 u30 30),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3456⟩,⟨⟨(R u68 Z377 68),(R Z4931 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1396,Z6038,Z1396,Z1396⟩,⟨Z2581,(R (R Z7424 u16 16) u30 30),Z2581,Z2581⟩,Z3753⟩,⟨⟨(R Z621 u45 45),(R Z5093 u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1663 1),Z6414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2890 120),Z7600,(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z4104⟩,⟨⟨Z885,(R Z5326 u91 91),Z885,Z885⟩,⟨Z2013,(R Z6784 u16 16),Z2013,Z2013⟩,(R u124 (R Z3101 u123 123) 124),Z4566⟩⟩,⟨⟨⟨Z175,(R Z4817 u78 78),Z175,Z175⟩,⟨(R Z1205 u56 56),(R Z5733 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u124 Z2271 124),(R Z7198 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3536⟩,⟨⟨(R u65 Z431 65),(R Z4957 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z6138,Z1484,Z1484⟩,⟨Z2645,(R (R Z7448 u16 16) u30 30),Z2645,Z2645⟩,Z3799⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5159,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1789,Z6498,Z1789,Z1789⟩,⟨(R u57 Z2917 57),(R Z7681 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z940,Z5389,Z940,Z940⟩,⟨Z2083,(R Z6902 u16 16),Z2083,Z2083⟩,(R (R Z3209 u118 118) u125 125),(R Z4670 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z5417,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 Z2119 121),(R Z6932 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z206 65),(R Z4825 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5759,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2328 109),(R Z7226 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3551⟩,⟨⟨Z462,(R Z4965 u91 91),Z462,Z462⟩,⟨(R Z1496 u125 125),(R Z6166 u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2661 u123 123),(R Z7453 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3854⟩,⟨⟨Z717,(R Z5177 u112 112),Z717,Z717⟩,⟨Z1808,(R Z6538 u30 30),Z1808,Z1808⟩,⟨(R u57 Z2929 57),(R (R Z7696 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4749 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2166,(R Z6981 u64 64),Z2166,Z2166⟩,Z3353⟩,⟨⟨Z301,(R Z4874 u78 78),Z301,Z301⟩,⟨Z1317,(R Z5842 u112 112),Z1317,Z1317⟩,⟨Z2407,(R Z7300 u16 16),Z2407,Z2407⟩,Z3596⟩,⟨⟨Z523,(R Z5014 u112 112),Z523,Z523⟩,⟨(R u32 Z1557 32),(R Z6294 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2721 53),(R (R Z7480 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3885⟩,⟨⟨Z737,(R (R Z5228 u87 87) u112 112),Z737,Z737⟩,⟨(R u4 Z1838 4),(R Z6626 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7758 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4312⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4774 u78 78) u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),Z5540,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2196,(R (R Z7072 u16 16) u30 30),Z2196,Z2196⟩,Z3415⟩,⟨⟨(R u4 Z341 4),Z4912,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,Z5986,Z1340,Z1340⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z7408 u16 16) u111 111),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3696⟩,⟨⟨(R u68 Z577 68),(R (R Z5058 u87 87) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6358,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u53 Z2818 53),Z7567,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5293 u87 87) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R Z6706 u64 64) u111 111),(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,⟨(R u124 Z3090 124),(R (R Z7831 u64 64) u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4404⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4798 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u118 118),Z5580,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2243,Z7140,Z2243,Z2243⟩,Z3489⟩,⟨⟨(R u1 Z389 1),Z4938,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z6066,Z1447,Z1447⟩,⟨Z2602,(R (R Z7431 u16 16) u111 111),Z2602,Z2602⟩,Z3759⟩,⟨⟨Z639,(R Z5101 u91 91),Z639,Z639⟩,⟨(R Z1734 u38 38),(R Z6438 u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2895 120),Z7641,(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R Z4123 u87 87)⟩,⟨⟨Z899,Z5339,Z899,Z899⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6790 u16 16) u111 111),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4702,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5424 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6936 u16 16) u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z218 65),(R Z4854 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5772 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R Z7248 u30 30),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3570⟩,⟨⟨Z476,(R Z4972 u112 112),Z476,Z476⟩,⟨Z1531,(R Z6194 u30 30),Z1531,Z1531⟩,⟨Z2669,(R Z7457 u16 16),Z2669,Z2669⟩,Z3873⟩,⟨⟨Z721,Z5192,Z721,Z721⟩,⟨Z1816,(R (R Z6558 u30 30) u111 111),Z1816,Z1816⟩,⟨(R u121 Z2942 121),(R Z7704 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4753 u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z5480 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2175,Z7003,Z2175,Z2175⟩,Z3372⟩,⟨⟨Z306,(R (R Z4887 u78 78) u112 112),Z306,Z306⟩,⟨Z1325,Z5856,Z1325,Z1325⟩,⟨Z2411,(R (R Z7304 u16 16) u111 111),Z2411,Z2411⟩,Z3616⟩,⟨⟨Z541,Z5020,Z541,Z541⟩,⟨(R u32 Z1561 32),(R (R Z6310 u16 16) u30 30),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2725 53),(R (R Z7486 u16 16) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z3981 u78 78) u87 87)⟩,⟨⟨Z745,(R (R Z5261 u87 87) u112 112),Z745,Z745⟩,⟨(R u68 Z1854 68),Z6646,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2978 121),(R (R Z7765 u30 30) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4779 u78 78) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,Z5549,Z1103,Z1103⟩,⟨Z2212,(R Z7078 u16 16),Z2212,Z2212⟩,Z3425⟩,⟨⟨(R u68 Z361 68),Z4920,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7414 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R u68 Z586 68),Z5078,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1611 32),Z6378,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2822 53),Z7580,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5312 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1982,Z6734,Z1982,Z1982⟩,(R u124 Z3094 124),Z4520⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4804 u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5715,Z1135,Z1135⟩,⟨Z2253,(R Z7173 u16 16),Z2253,Z2253⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R Z4945 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,(R Z6090 u111 111),Z1473,Z1473⟩,⟨(R Z2609 u118 118),(R Z7438 u16 16),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3778⟩,⟨⟨(R u109 Z645 109),Z5139,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u102 Z1749 102),Z6458,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2905 120),Z7654,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z4165⟩,⟨⟨Z913,Z5373,Z913,Z913⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6839 u30 30),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R Z3181 u30 30) u64 64),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z5430 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2149,(R Z6942 u16 16),Z2149,Z2149⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z250 u38 38),(R (R Z4861 u78 78) u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R Z1282 u91 91),Z5788,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2361,Z7260,Z2361,Z2361⟩,Z3581⟩,⟨⟨Z490,Z4978,Z490,Z490⟩,⟨(R (R Z1547 u78 78) u96 96),Z6210,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u120 Z2693 120),(R (R Z7465 u16 16) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3877⟩,⟨⟨Z725,(R (R Z5208 u87 87) u91 91),Z725,Z725⟩,⟨(R u4 Z1825 4),Z6578,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2946,(R Z7735 u30 30),Z2946,Z2946⟩,Z4276⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4762 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5497 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2180,(R Z7021 u64 64),Z2180,Z2180⟩,Z3382⟩,⟨⟨(R Z328 u87 87),(R Z4896 u78 78),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨Z2421,(R Z7353 u30 30),Z2421,Z2421⟩,Z3641⟩,⟨⟨Z546,(R Z5036 u112 112),Z546,Z546⟩,⟨Z1567,(R Z6326 u16 16),Z1567,Z1567⟩,⟨(R u117 Z2745 117),(R Z7500 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z755 u111 111),(R Z5268 u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1862 68),(R Z6662 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2982 121),(R Z7786 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4785 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,Z5557,Z1108,Z1108⟩,⟨Z2224,Z7087,Z2224,Z2224⟩,Z3441⟩,⟨⟨(R u68 Z371 68),(R Z4927 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1364,(R Z6026 u64 64),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7420 u16 16) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3729⟩,⟨⟨(R u68 Z592 68),(R Z5088 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z6402,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2843 117),(R (R Z7596 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4088⟩,⟨⟨Z859,(R Z5321 u91 91),Z859,Z859⟩,⟨Z1998,(R Z6780 u16 16),Z1998,Z1998⟩,(R u124 Z3098 124),Z4550⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4811 u78 78) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5720,Z1153,Z1153⟩,⟨(R Z2267 u60 60),(R (R Z7192 u16 16) u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3506⟩,⟨⟨(R u65 Z427 65),(R Z4952 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1478,Z6118,Z1478,Z1478⟩,⟨Z2634,(R (R Z7443 u16 16) u64 64),Z2634,Z2634⟩,Z3789⟩,⟨⟨Z661,Z5151,Z661,Z661⟩,⟨Z1765,Z6474,Z1765,Z1765⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z7666 u64 64),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩,Z4182⟩,⟨⟨Z917,Z5380,Z917,Z917⟩,⟨(R u120 Z2066 120),(R Z6853 u111 111),(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3200,(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4736 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5466 u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2157,(R Z6961 u30 30),Z2157,Z2157⟩,Z3339⟩,⟨⟨(R u102 Z264 102),(R Z4867 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1311 u30 30),(R Z5801 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u109 Z2380 109),(R Z7294 u16 16),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3591⟩,⟨⟨Z514,Z5006,Z514,Z514⟩,⟨Z1553,Z6246,Z1553,Z1553⟩,⟨(R u120 Z2704 120),(R Z7475 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3881⟩,⟨⟨Z732,(R (R Z5216 u87 87) u91 91),Z732,Z732⟩,⟨(R u4 Z1833 4),Z6610,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2954 57),(R (R Z7740 u30 30) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4293⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4768 u78 78) u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5532,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2186,(R Z7053 u16 16),Z2186,Z2186⟩,Z3388⟩,⟨⟨(R Z333 u87 87),Z4905,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1336,(R Z5970 u16 16),Z1336,Z1336⟩,⟨Z2459,(R Z7367 u111 111),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R u4 Z560 4),Z5045,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1572,(R Z6342 u16 16),Z1572,Z1572⟩,⟨(R u53 Z2760 53),Z7520,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5278 u87 87) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u102 Z1963 102),(R Z6678 u111 111),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3013 57),Z7803,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4792 u78 78) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R Z5571 u112 112),Z1116,Z1116⟩,⟨(R Z2239 u123 123),(R Z7133 u30 30),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3458⟩,⟨⟨(R u68 Z378 68),(R Z4932 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1418 u60 60),(R Z6042 u16 16),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2582,(R Z7425 u16 16),Z2582,Z2582⟩,Z3754⟩,⟨⟨(R Z622 u45 45),(R (R Z5095 u91 91) u112 112),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2891 120),(R Z7602 u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z4116⟩,⟨⟨Z888,Z5330,Z888,Z888⟩,⟨Z2022,(R Z6786 u16 16),Z2022,Z2022⟩,(R u124 (R Z3102 u123 123) 124),Z4569⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4819 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 Z1221 120),(R Z5736 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u124 Z2276 124),(R (R Z7199 u16 16) u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3539⟩,⟨⟨Z436,(R (R Z4959 u91 91) u112 112),Z436,Z436⟩,⟨Z1485,Z6142,Z1485,Z1485⟩,⟨Z2646,(R (R Z7449 u16 16) u30 30),Z2646,Z2646⟩,Z3823⟩,⟨⟨(R Z677 u30 30),Z5164,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1790,Z6502,Z1790,Z1790⟩,⟨(R u57 Z2918 57),(R Z7684 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨Z941,(R Z5401 u112 112),Z941,Z941⟩,⟨(R u57 Z2086 57),Z6906,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211,(R Z4672 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5420 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6933 u16 16),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3237⟩,⟨⟨(R u65 Z207 65),(R Z4850 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z5760,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z7237 u64 64),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3563⟩,⟨⟨Z464,Z4968,Z464,Z464⟩,⟨(R Z1497 u125 125),(R Z6174 u16 16),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2663 u123 123),(R Z7454 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3861⟩,⟨⟨Z718,Z5181,Z718,Z718⟩,⟨Z1813,(R Z6542 u30 30),Z1813,Z1813⟩,⟨(R u121 Z2932 121),Z7699,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4750 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5475 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2169,Z6983,Z2169,Z2169⟩,Z3355⟩,⟨⟨Z302,(R Z4875 u78 78),Z302,Z302⟩,⟨Z1319,(R Z5845 u112 112),Z1319,Z1319⟩,⟨Z2408,(R Z7301 u16 16),Z2408,Z2408⟩,Z3613⟩,⟨⟨Z526,Z5015,Z526,Z526⟩,⟨(R u32 Z1558 32),(R Z6298 u16 16),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2722 53),(R (R Z7482 u16 16) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3886⟩,⟨⟨Z739,(R Z5230 u87 87),Z739,Z739⟩,⟨(R u68 Z1848 68),Z6630,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7759 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4775 u78 78) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5542,Z1076,Z1076⟩,⟨Z2198,(R Z7073 u16 16),Z2198,Z2198⟩,Z3417⟩,⟨⟨(R u4 Z346 4),(R Z4914 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,Z5994,Z1343,Z1343⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7409 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3707⟩,⟨⟨(R u68 Z580 68),(R (R Z5066 u87 87) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6362 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2819 53),(R Z7568 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5296 u87 87) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u118 118),(R Z6710 u64 64),(R (R u102 (R Z1974 u101 101) 102) u118 118),(R (R u102 (R Z1974 u101 101) 102) u118 118)⟩,⟨(R u124 Z3091 124),Z7835,(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4414⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4799 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u118 118),Z5586,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2246,(R Z7142 u111 111),Z2246,Z2246⟩,Z3491⟩,⟨⟨(R u1 Z392 1),Z4941,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),Z6070,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2606,(R (R Z7433 u16 16) u64 64),Z2606,Z2606⟩,Z3760⟩,⟨⟨(R u109 Z640 109),(R Z5108 u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R Z1738 u38 38),Z6442,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u120 Z2902 120),(R Z7642 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,(R Z4130 u91 91)⟩,⟨⟨Z901,Z5363,Z901,Z901⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6791 u16 16),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3158,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5425 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6937 u16 16),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z225 u101 101),(R Z4857 u78 78),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R u121 Z1271 121),(R Z5773 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R Z7253 u30 30),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,Z3575⟩,⟨⟨Z482,Z4973,Z482,Z482⟩,⟨Z1533,Z6198,Z1533,Z1533⟩,⟨Z2670,(R (R Z7458 u16 16) u111 111),Z2670,Z2670⟩,Z3874⟩,⟨⟨Z722,(R Z5198 u87 87),Z722,Z722⟩,⟨Z1817,(R Z6562 u30 30),Z1817,Z1817⟩,⟨(R u121 Z2943 121),(R (R Z7731 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4754 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2176,Z7004,Z2176,Z2176⟩,Z3373⟩,⟨⟨Z307,(R (R Z4888 u78 78) u112 112),Z307,Z307⟩,⟨Z1326,Z5862,Z1326,Z1326⟩,⟨Z2418,(R Z7305 u16 16),Z2418,Z2418⟩,Z3619⟩,⟨⟨(R Z543 u91 91),(R Z5022 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1562 32),(R Z6314 u16 16),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2729 53),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z748,(R Z5263 u87 87),Z748,Z748⟩,⟨(R u68 Z1857 68),(R Z6650 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2979 121),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4782 u78 78) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,Z5550,Z1104,Z1104⟩,⟨Z2215,(R (R Z7079 u16 16) u111 111),Z2215,Z2215⟩,Z3427⟩,⟨⟨(R u68 Z365 68),(R Z4921 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1355,Z6010,Z1355,Z1355⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7416 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3725⟩,⟨⟨(R u68 Z587 68),Z5082,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z6382,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7586,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5317 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1984,(R Z6738 u30 30),Z1984,Z1984⟩,(R u124 Z3095 124),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5716,Z1137,Z1137⟩,⟨Z2255,Z7179,Z2255,Z2255⟩,Z3501⟩,⟨⟨(R u65 Z421 65),Z4947,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1474,(R Z6098 u64 64),Z1474,Z1474⟩,⟨Z2610,(R Z7439 u16 16),Z2610,Z2610⟩,Z3780⟩,⟨⟨(R Z646 u78 78),(R Z5141 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u102 Z1750 102),Z6462,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7655,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩,Z4167⟩,⟨⟨Z914,(R Z5375 u112 112),Z914,Z914⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z6847 u30 30) u64 64),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R (R Z3182 u30 30) u64 64),(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4733 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z5454 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2151,(R (R Z6943 u16 16) u111 111),Z2151,Z2151⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R Z251 u38 38),(R Z4862 u78 78),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1288,(R Z5796 u112 112),Z1288,Z1288⟩,⟨Z2364,(R Z7262 u111 111),Z2364,Z2364⟩,Z3585⟩,⟨⟨(R Z491 u78 78),Z5002,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6214,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u124 Z2694 124),(R (R Z7471 u16 16) u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3878⟩,⟨⟨(R Z728 u16 16),(R (R Z5212 u87 87) u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u4 Z1827 4),(R Z6598 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2951 57),(R Z7736 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4280⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4763 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5498 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2181,(R Z7026 u64 64),Z2181,Z2181⟩,Z3384⟩,⟨⟨Z329,(R Z4897 u78 78),Z329,Z329⟩,⟨Z1331,Z5958,Z1331,Z1331⟩,⟨(R Z2423 u45 45),(R (R Z7361 u30 30) u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3644⟩,⟨⟨(R u4 Z548 4),(R Z5037 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z6330 u16 16),Z1568,Z1568⟩,⟨(R u117 Z2748 117),Z7501,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3987 u78 78)⟩,⟨⟨(R Z756 u111 111),(R (R Z5270 u87 87) u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1863 68),Z6666,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z3010 57),(R Z7788 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4788 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,(R Z5566 u112 112),Z1110,Z1110⟩,⟨Z2230,Z7091,Z2230,Z2230⟩,Z3445⟩,⟨⟨(R u68 Z372 68),(R Z4928 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2560,(R Z7421 u16 16),Z2560,Z2560⟩,Z3730⟩,⟨⟨Z599,(R Z5091 u91 91),Z599,Z599⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6406,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u117 Z2844 117),Z7597,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4096 u112 112)⟩,⟨⟨Z864,(R Z5322 u91 91),Z864,Z864⟩,⟨Z2003,(R Z6781 u16 16),Z2003,Z2003⟩,(R u124 (R Z3099 u123 123) 124),Z4552⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4812 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,Z5723,Z1182,Z1182⟩,⟨(R Z2268 u60 60),(R Z7193 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R Z4955 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,Z6122,Z1479,Z1479⟩,⟨Z2635,(R (R Z7444 u16 16) u30 30),Z2635,Z2635⟩,Z3792⟩,⟨⟨Z670,Z5156,Z670,Z670⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7672 u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩,Z4186⟩,⟨⟨Z935,Z5381,Z935,Z935⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z6855 u64 64),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,(R (R Z3205 u118 118) u125 125),(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4741 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z5467 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2159,(R Z6970 u64 64),Z2159,Z2159⟩,Z3341⟩,⟨⟨(R u102 Z270 102),(R (R Z4869 u78 78) u112 112),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1313 u30 30),Z5802,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z7295 u16 16),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3593⟩,⟨⟨Z515,Z5007,Z515,Z515⟩,⟨(R u32 Z1554 32),Z6250,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u124 Z2706 124),(R (R Z7476 u16 16) u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3882⟩,⟨⟨Z733,(R (R Z5220 u87 87) u91 91),Z733,Z733⟩,⟨(R u4 Z1834 4),Z6614,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2955 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5533,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2187,(R Z7069 u16 16),Z2187,Z2187⟩,Z3390⟩,⟨⟨Z334,(R Z4906 u91 91),Z334,Z334⟩,⟨Z1337,Z5974,Z1337,Z1337⟩,⟨Z2465,(R Z7369 u64 64),Z2465,Z2465⟩,Z3684⟩,⟨⟨(R u4 Z561 4),Z5046,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1573,(R (R Z6346 u16 16) u64 64),Z1573,Z1573⟩,⟨(R u53 Z2762 53),(R Z7522 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5283 u87 87),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1965 102),Z6682,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z3014 57),Z7806,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4401⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4793 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,Z5572,Z1119,Z1119⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7134 u30 30) u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3460⟩,⟨⟨(R u68 Z379 68),(R Z4935 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1435 124),Z6050,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2585,(R Z7428 u16 16),Z2585,Z2585⟩,Z3756⟩,⟨⟨(R Z623 u45 45),(R Z5096 u91 91),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2892 120),(R Z7604 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z4118⟩,⟨⟨Z890,Z5331,Z890,Z890⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6787 u16 16),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,(R u124 (R Z3103 u123 123) 124),Z4570⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4820 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 Z1224 120),(R Z5737 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u124 Z2278 124),(R Z7200 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3540⟩,⟨⟨Z440,(R Z4960 u91 91),Z440,Z440⟩,⟨Z1487,Z6146,Z1487,Z1487⟩,⟨Z2649,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2649,Z2649⟩,Z3830⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5172 u112 112),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1802,Z6510,Z1802,Z1802⟩,⟨(R u57 Z2921 57),(R (R Z7686 u64 64) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4198 u87 87)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5402 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u121 Z2112 121),Z6908,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3232 u64 64),Z4673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z5421 u91 91),Z970,Z970⟩,⟨(R u121 Z2123 121),(R Z6934 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3246⟩,⟨⟨(R u65 Z212 65),(R (R Z4852 u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R Z5768 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7239,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3566⟩,⟨⟨Z466,Z4969,Z466,Z466⟩,⟨(R Z1498 u125 125),Z6186,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2665 u123 123),(R Z7455 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3866⟩,⟨⟨Z719,Z5182,Z719,Z719⟩,⟨Z1814,(R Z6550 u30 30),Z1814,Z1814⟩,⟨(R u121 Z2933 121),Z7700,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4751 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5476 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2173,(R Z6992 u30 30),Z2173,Z2173⟩,Z3357⟩,⟨⟨Z303,(R (R Z4883 u78 78) u112 112),Z303,Z303⟩,⟨Z1320,(R Z5846 u112 112),Z1320,Z1320⟩,⟨Z2409,(R Z7302 u16 16),Z2409,Z2409⟩,Z3614⟩,⟨⟨Z532,Z5016,Z532,Z532⟩,⟨(R u32 Z1559 32),(R Z6302 u16 16),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u53 Z2723 53),(R (R Z7483 u16 16) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R Z3976 u78 78)⟩,⟨⟨Z742,(R Z5234 u87 87),Z742,Z742⟩,⟨(R u68 Z1851 68),Z6634,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7762 u30 30) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5544 u112 112),Z1088,Z1088⟩,⟨Z2207,(R Z7076 u16 16),Z2207,Z2207⟩,Z3422⟩,⟨⟨(R u4 Z347 4),Z4915,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,Z5998,Z1346,Z1346⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7410 u16 16) u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3710⟩,⟨⟨(R u68 Z581 68),(R Z5072 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z6370,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u53 Z2820 53),Z7576,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4029 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5297 u87 87) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u118 118),(R Z6716 u16 16),(R (R u102 (R Z1975 u101 101) 102) u118 118),(R (R u102 (R Z1975 u101 101) 102) u118 118)⟩,⟨(R u124 Z3092 124),(R (R Z7841 u64 64) u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4802 u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u118 118),Z5708,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2247,(R Z7144 u64 64),Z2247,Z2247⟩,Z3493⟩,⟨⟨(R u1 Z398 1),Z4942,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),Z6074,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2607 u118 118),(R (R Z7434 u16 16) u30 30),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3762⟩,⟨⟨(R u109 Z641 109),Z5109,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u102 Z1743 102),(R Z6446 u64 64),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2903 120),(R Z7643 u30 30),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z4150⟩,⟨⟨Z908,Z5364,Z908,Z908⟩,⟨Z2030,(R (R Z6792 u16 16) u64 64),Z2030,Z2030⟩,(R Z3179 u64 64),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z5426 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2136,(R Z6940 u16 16),Z2136,Z2136⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z228,(R Z4858 u78 78),Z228,Z228⟩,⟨(R u121 Z1279 121),Z5778,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R (R Z7256 u30 30) u64 64),Z2348,Z2348⟩,Z3577⟩,⟨⟨(R Z487 u78 78),Z4974,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1535,Z6202,Z1535,Z1535⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7459 u16 16),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3875⟩,⟨⟨Z723,(R (R Z5201 u87 87) u112 112),Z723,Z723⟩,⟨Z1818,(R (R Z6566 u30 30) u64 64),Z1818,Z1818⟩,⟨(R u121 Z2944 121),(R Z7733 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4758 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2177,(R Z7006 u111 111),Z2177,Z2177⟩,Z3375⟩,⟨⟨Z316,(R Z4889 u78 78),Z316,Z316⟩,⟨Z1328,Z5868,Z1328,Z1328⟩,⟨Z2419,(R (R Z7306 u16 16) u64 64),Z2419,Z2419⟩,Z3620⟩,⟨⟨(R Z544 u91 91),Z5027,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1563 32),(R Z6318 u16 16),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2732 53),Z7490,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z3983 u78 78) u87 87)⟩,⟨⟨(R Z753 u111 111),(R Z5266 u87 87),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1859 68),Z6654,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2980 121),(R (R Z7768 u30 30) u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4783 u78 78) u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R Z5552 u112 112),Z1105,Z1105⟩,⟨Z2217,(R Z7080 u16 16),Z2217,Z2217⟩,Z3428⟩,⟨⟨(R u68 Z366 68),(R (R Z4922 u87 87) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,(R Z6018 u111 111),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7417 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3726⟩,⟨⟨(R u68 Z589 68),Z5086,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6394,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7587 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z4052⟩,⟨⟨(R u65 Z851 65),(R Z5318 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1986,(R Z6749 u16 16),Z1986,Z1986⟩,(R u124 Z3096 124),Z4530⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4807 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5718 u112 112),Z1146,Z1146⟩,⟨Z2264,(R Z7190 u16 16),Z2264,Z2264⟩,Z3503⟩,⟨⟨(R u65 Z422 65),Z4950,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,(R Z6110 u16 16),Z1475,Z1475⟩,⟨(R Z2611 u118 118),(R Z7440 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3786⟩,⟨⟨Z657,Z5148,Z657,Z657⟩,⟨(R u102 Z1755 102),Z6466,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 (R Z2907 u118 118) 120),(R Z7657 u111 111),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩,Z4169⟩,⟨⟨Z915,Z5376,Z915,Z915⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6850,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,(R Z3183 u30 30),(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4734 u78 78) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z5455 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2154,(R Z6944 u16 16),Z2154,Z2154⟩,Z3331⟩,⟨⟨(R Z253 u38 38),(R Z4863 u78 78),(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1302,(R Z5797 u112 112),Z1302,Z1302⟩,⟨Z2367,(R Z7264 u64 64),Z2367,Z2367⟩,Z3586⟩,⟨⟨(R Z492 u78 78),Z5003,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6222 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R Z7473 u16 16) u64 64),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3879⟩,⟨⟨(R Z729 u16 16),(R (R Z5213 u87 87) u91 91),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u4 Z1828 4),Z6602,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2952 57),(R Z7737 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4766 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5502 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2183,(R (R Z7035 u64 64) u111 111),Z2183,Z2183⟩,Z3385⟩,⟨⟨(R Z330 u87 87),(R Z4903 u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1334,Z5962,Z1334,Z1334⟩,⟨Z2455,Z7364,Z2455,Z2455⟩,Z3645⟩,⟨⟨(R u4 Z554 4),(R Z5040 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1569,(R Z6334 u16 16),Z1569,Z1569⟩,⟨(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125),Z7510,(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125)⟩,(R Z3988 u78 78)⟩,⟨⟨(R Z757 u111 111),(R Z5275 u87 87),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1864 68),(R Z6670 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3011 57),(R Z7790 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4789 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R Z5567 u112 112),Z1113,Z1113⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7117 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3446⟩,⟨⟨(R u68 Z373 68),(R (R Z4930 u87 87) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1395 32),Z6034,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2576,(R (R Z7422 u16 16) u64 64),Z2576,Z2576⟩,Z3732⟩,⟨⟨Z602,(R Z5092 u91 91),Z602,Z602⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z6410 u30 30),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2846 117),Z7599,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4100⟩,⟨⟨Z882,(R Z5325 u91 91),Z882,Z882⟩,⟨Z2010,(R (R Z6783 u16 16) u30 30),Z2010,Z2010⟩,(R u124 (R Z3100 u123 123) 124),Z4556⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4816 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),Z5724,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2270,(R Z7197 u16 16),Z2270,Z2270⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R Z4956 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R Z6130 u30 30),Z1481,Z1481⟩,⟨Z2639,(R (R Z7447 u16 16) u30 30),Z2639,Z2639⟩,Z3794⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5158 u112 112),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1787,(R Z6494 u30 30),Z1787,Z1787⟩,⟨(R u57 Z2914 57),(R Z7677 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4190 u87 87)⟩,⟨⟨Z938,Z5388,Z938,Z938⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z6886 u16 16),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,(R (R Z3206 u118 118) u125 125),(R Z4668 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4744 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5471 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2161,(R Z6972 u30 30),Z2161,Z2161⟩,Z3351⟩,⟨⟨(R Z275 u78 78),(R Z4870 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1315,Z5809,Z1315,Z1315⟩,⟨(R u102 Z2391 102),(R (R Z7297 u16 16) u30 30),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3594⟩,⟨⟨Z517,Z5010,Z517,Z517⟩,⟨(R u32 Z1555 32),Z6262,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z7478 u16 16) u64 64),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3883⟩,⟨⟨Z734,(R (R Z5221 u87 87) u91 91),Z734,Z734⟩,⟨(R u4 Z1836 4),(R Z6618 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2956 57),(R Z7750 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4770 u78 78) u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5535 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,(R Z7070 u16 16),Z2189,Z2189⟩,Z3412⟩,⟨⟨(R u4 Z335 4),Z4907,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,Z5978,Z1338,Z1338⟩,⟨(R Z2475 u64 64),(R Z7398 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3689⟩,⟨⟨(R u4 Z566 4),Z5049,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1595,Z6350,Z1595,Z1595⟩,⟨Z2806,(R (R Z7530 u30 30) u64 64),Z2806,Z2806⟩,(R Z4008 u78 78)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5284 u87 87),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1968 102),(R Z6686 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3015 57),Z7810,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4402⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4794 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u118 118),Z5576,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7136 u30 30) u64 64),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3465⟩,⟨⟨Z384,(R Z4936 u87 87),Z384,Z384⟩,⟨(R u124 Z1436 124),Z6054,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2600,(R Z7429 u16 16),Z2600,Z2600⟩,Z3757⟩,⟨⟨Z637,(R Z5097 u91 91),Z637,Z637⟩,⟨(R Z1706 u101 101),Z6426,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u120 Z2893 120),(R Z7611 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z4120⟩,⟨⟨Z895,Z5335,Z895,Z895⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6788 u16 16),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,(R u57 (R u53 Z3110 53) 57),Z4586⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4821 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5752,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u124 Z2284 124),(R (R Z7201 u16 16) u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3547⟩,⟨⟨Z459,(R Z4961 u91 91),Z459,Z459⟩,⟨Z1490,Z6150,Z1490,Z1490⟩,⟨Z2658,(R (R Z7451 u16 16) u30 30),Z2658,Z2658⟩,Z3833⟩,⟨⟨Z705,(R Z5173 u112 112),Z705,Z705⟩,⟨Z1803,(R Z6530 u64 64),Z1803,Z1803⟩,⟨(R u57 Z2922 57),(R Z7687 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4210 u87 87)⟩,⟨⟨(R Z966 u87 87),Z5407,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6917 u16 16),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z3233 u64 64),Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25888 ok25888)

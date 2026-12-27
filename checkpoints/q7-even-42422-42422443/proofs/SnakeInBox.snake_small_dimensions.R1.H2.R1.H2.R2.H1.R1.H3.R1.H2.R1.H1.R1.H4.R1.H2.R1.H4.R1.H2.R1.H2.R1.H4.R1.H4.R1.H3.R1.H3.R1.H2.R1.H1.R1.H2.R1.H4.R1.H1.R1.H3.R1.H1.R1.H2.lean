import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s24176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954865384644313146) (lf 90117) (lf 90117)) (node (lf 12684976293) (lf 8412724220483030745172) (lf 12684976293) (lf 12684976293)) (node (lf 62128917192781) (lf 6125039686479826386958) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 7969876248729490063420) (lf 958515) (lf 958515))) (node (node (lf 7379454317793767374980) (lf 1008923973335646294) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 17181728788) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 96762392346644) (lf 14564384981) (lf 14564384981)) (lf 17249067249)) (node (node (lf 819738705199775878) (lf 6863008546213539004462) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819341499) (lf 140752723574840) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490593) (lf 7231979443291280621590) (lf 141302345490593) (lf 141302345490593)) (lf 3178809)) (node (node (lf 10773132748219717271556) (lf 9372026955618059157562) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821732469624815622) (lf 5903633720499123699724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 8560081973902582349860) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 1335431) (lf 15033171973) (lf 1335431) (lf 1335431)) (node (lf 1062952877964951692) (lf 9298167939321234718810) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14430134467) (lf 828740402130911246) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 8191237178713918963774) (lf 7852564533) (lf 7852564533))) (node (node (lf 13758472331) (lf 1035951068523839584) (lf 13758472331) (lf 13758472331)) (node (lf 846777897163571364) (lf 140754333909014) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569931) (lf 972881979022753812) (lf 14698569931) (lf 14698569931)) (lf 3293449)) (node (node (lf 10805780631) (lf 112162266251316) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 140754334220348) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1153049058022850582) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 119861129461846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 738667310071709708) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 1153018272770555942) (lf 8389533805) (lf 8389533805)) (lf 3506559))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (node (lf 105015105904783) (lf 1022407284762116108) (lf 105015105904783) (lf 105015105904783)) (node (lf 118761551708356) (lf 738672804676943892) (lf 118761551708356) (lf 118761551708356)) (node (lf 140753059381432) (lf 1153049061244076102) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 2214731789) (lf 11677319198) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1022408385884373028) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 6125039690877872898070) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 12684894349) (lf 8265105214304626065460) (lf 12684894349) (lf 12684894349)) (node (lf 1144019321196298414) (lf 140752723689542) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273252903) (lf 8560081971703559094304) (lf 57731273252903) (lf 57731273252903)) (lf 3211609)) (node (node (lf 7046766631) (lf 139653010145376) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 7969849200743446724620) (lf 1663171) (lf 1663171)) (node (lf 8523751535) (lf 1153024870511509552) (lf 8523751535) (lf 8523751535)) (lf 918829990555516974))) (node (node (node (lf 598057) (lf 1144026464464650316) (lf 598057) (lf 598057)) (node (lf 16174686383) (lf 1022424877082640398) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 882793492458504212) (lf 119311441649815) (lf 119311441649815)) (lf 139105000063164)) (node (node (lf 1237139) (lf 963886874261880862) (lf 1237139) (lf 1237139)) (node (lf 1405154423445192728) (lf 1022425978204897318) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17114587355) (lf 6789194535126662774806) (lf 17114587355) (lf 17114587355)) (lf 3260709)) (node (node (lf 10625756950164884619280) (lf 8486529194683838267446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571876035) (lf 140753059471464) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145191) (lf 882793493264105504) (lf 16175145191) (lf 16175145191)) (lf 3359079)) (node (node (lf 15637881001) (lf 8265123241897275113548) (lf 15637881001) (lf 15637881001)) (node (lf 129756131049612) (lf 792711602964168718) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577312605488510992464) (lf 1153024871048380472) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144013270459334708)))) (node (node (node (node (lf 286727) (lf 13690830853) (lf 286727) (lf 286727)) (node (lf 15906250917) (lf 9298239993616737894484) (lf 15906250917) (lf 15906250917)) (node (lf 12396644407632368042000) (lf 7010483402019495477262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 8191246184813662093372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 1144031962157006934) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 1022408384944848918) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 101160438923284) (lf 14564384921) (lf 14564384921)) (lf 17248952545)) (node (node (lf 963870385950048390) (lf 112161863598126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 1022424880169648188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 8560145016600784257046) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309881)) (node (node (lf 10773348927599102173188) (lf 119860458373196) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14430052551) (lf 6936651388628737638412) (lf 14430052551) (lf 14430052551)) (node (lf 1958115) (lf 846766895268331556) (lf 1958115) (lf 1958115)) (lf 3187075))) (node (node (node (lf 1597579) (lf 15301640197) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 9372081016405773746266) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 1153024868229808142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 8191327250706466537534) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171471) (lf 1135030260460388448) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 1022418281220735008) (lf 103366442524836) (lf 103366442524836)) (node (lf 8389402715) (lf 1044942872669356052) (lf 8389402715) (lf 8389402715)) (lf 3260685)) (node (node (lf 14563942553) (lf 123157382692916) (lf 14563942553) (lf 14563942553)) (node (lf 34638576082975) (lf 140754334236734) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 7231862355198526914592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975)) (node (node (lf 100617059360931) (lf 138552827412566) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512069) (lf 792710505600253964) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 8560136018197622521894) (lf 16175177957) (lf 16175177957)) (lf 1105950))) (node (node (node (lf 581639) (lf 963882479503720524) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 846753702403866636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 846759197344448532) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 140752387293264) (lf 1007707) (lf 1007707))) (node (node (lf 5436088337) (lf 1080966172666970142) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 1022424878559035428) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 7010483406417541988374) (lf 69825498701855) (lf 69825498701855)) (lf 3277079)) (node (node (lf 52229017165847) (lf 8486529193584326639668) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 138003608223824) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 8560118000500578123808) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 3825606697) (lf 138553901154406) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 882782498147827724) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 882802289357127728) (lf 16175194343) (lf 16175194343)) (lf 819754097288069172))) (node (node (node (lf 1384583) (lf 1008922873824018516) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 140754333843470) (lf 16174686353) (lf 16174686353)) (node (lf 999917878962176198) (lf 1044923081459761172) (lf 999917878962176198) (lf 999917878962176198)) (lf 14093884496544902398014)) (node (node (lf 1728659) (lf 1080981565829988382) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 140754334040102) (lf 12416639157) (lf 12416639157)) (node (lf 6510338137) (lf 792716003158392854) (lf 6510338137) (lf 6510338137)) (lf 3227943)) (node (node (lf 15100813457) (lf 112162668904506) (lf 15100813457) (lf 15100813457)) (node (lf 117111747322053) (lf 6493893502061884063756) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241449) (lf 972865486348484640) (lf 15638241449) (lf 15638241449)) (lf 3211625)) (node (node (lf 1433771) (lf 8855446073854818779212) (lf 1433771) (lf 1433771)) (node (lf 14966939791) (lf 1044913185855012878) (lf 14966939791) (lf 14966939791)) (node (lf 141303419363505) (lf 8560172056890246201400) (lf 141303419363505) (lf 141303419363505)) (lf 963870384741597238)))) (node (node (node (node (lf 548875) (lf 14227767301) (lf 548875) (lf 548875)) (node (lf 12684927117) (lf 8855419057754612645974) (lf 12684927117) (lf 12684927117)) (node (lf 5839167571) (lf 8560009904213916385294) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1044938474622943292) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 1026940570868416602) (lf 1400971) (lf 1400971)) (node (lf 31339638464533) (lf 855766399216762902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368537) (lf 882808885621522452) (lf 14564368537) (lf 14564368537)) (lf 3227907)) (node (node (lf 3825410071) (lf 138550143057966) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 124807186874428) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 8560172038198548529174) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 12148088997) (lf 131955086458956) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 8559964867118130970636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 882795692287361060) (lf 1859787) (lf 1859787)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 9298194966416557129828) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973385237) (lf 882783597659455502) (lf 5973385237) (lf 5973385237)) (node (lf 17248887001) (lf 8560181070686570725444) (lf 17248887001) (lf 17248887001))) (node (node (lf 9961448981879765196806) (lf 1080989263820882020) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 31339772698647) (lf 1022424878290599968) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256205) (lf 118753162035220) (lf 6510256205) (lf 6510256205)) (lf 3211535)) (node (node (lf 1532043) (lf 138550545711156) (lf 1532043) (lf 1532043)) (node (lf 69823216672815) (lf 1022439174357893188) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 7231871362397781671968) (lf 130307766132901) (lf 130307766132901)) (lf 3211601)) (node (node (lf 8486285992611741450374) (lf 126458467762266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 8560117989505461846028) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 1044926379995037734) (lf 16980484325) (lf 16980484325)) (lf 119855827861534))) (node (node (node (lf 1630343) (lf 1008918475777507404) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 124803965648908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 999881586956746772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 11879456911) (lf 14630469662) (lf 11879456911) (lf 11879456911)) (node (lf 855785096552530070) (lf 1044959919126413348) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 69825364418591) (lf 7969714098252183502870) (lf 69825364418591) (lf 69825364418591)) (lf 3522847)) (node (node (lf 34636696838159) (lf 119858981978166) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161584323) (lf 17181925456) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 8191201133424225517600) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195229)) (node (node (lf 11879653543) (lf 139654889193596) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 999876089399083020) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1153030368069730352) (lf 17114718439) (lf 17114718439)) (lf 918833288956182580))) (node (node (node (lf 1384581) (lf 1080980467727859796) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 124806918242324) (lf 3959857203) (lf 3959857203)) (node (lf 999917328870719638) (lf 882795691481792532) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304358887615)) (node (node (lf 10182981059645083369476) (lf 1135026961187029022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622745) (lf 140752723509296) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018337) (lf 1153022669743390742) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 675616911396077580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 8191327234213792120864) (lf 909421) (lf 909421)) (lf 3457387)) (node (node (lf 11745452195) (lf 8043744303011894837332) (lf 11745452195) (lf 11745452195)) (node (lf 16040845455) (lf 6493929531958414721038) (lf 16040845455) (lf 16040845455)) (node (lf 1153054011731837160) (lf 140749837041720) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1080963975053443126)))) (node (node (node (node (lf 1204357) (lf 14362386518) (lf 1204357) (lf 1204357)) (node (lf 1062952877965000868) (lf 9371954913417183887446) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698586323) (lf 1153012773601722382) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 1153043563014766652) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797105876965343236) (lf 1135026961925505114) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447603) (lf 972859989528608790) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 1044938474622779412) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 5972893717) (lf 7822239241346715402292) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1044938474623098940) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 140747555340310) (lf 811043) (lf 811043)) (lf 3547567)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 6789122472035066576908) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 1044925280483409956) (lf 1663147) (lf 1663147)) (lf 3383707))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (node (lf 131403519221927) (lf 1022395190134030348) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 8191327224318187470862) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181769944) (lf 1153043563551637572) (lf 17181769944) (lf 17181769944))) (node (node (lf 1140973581) (lf 1144040758250029158) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 1130525562998865952) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1567305452923551820) (lf 1044953867785797652) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3195157)) (node (node (lf 119859250872458) (lf 8412634130898297126964) (lf 119859250872458) (lf 119859250872458)) (node (lf 140200551866551) (lf 124807857963078) (lf 140200551866551) (lf 140200551866551)) (node (lf 1044961022799544484) (lf 6789194540624220913696) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408215)) (node (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 7969840193544191967244) (lf 1679563) (lf 1679563)) (node (lf 2072813) (lf 8191183127821809025072) (lf 2072813) (lf 2072813)) (lf 138547525812254))) (node (node (node (lf 335889) (lf 1080976069681348684) (lf 335889) (lf 335889)) (node (lf 11216124826914795094032) (lf 140752723214348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 747685501624123412) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347516)) (node (node (lf 792721505079378060) (lf 17046683678) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1515577) (lf 846767996055027750) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 6789140491931134230550) (lf 15101321431) (lf 15101321431)) (lf 3277089)) (node (node (lf 10551960982613844549654) (lf 139650191573046) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 55531042086981) (lf 140752723837016) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 7969849211738563002400) (lf 62129454227529) (lf 62129454227529)) (lf 3375461)) (node (node (lf 12416524453) (lf 8412670172889455689804) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 1153049057351761932) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1153043562209460272) (lf 17114718383) (lf 17114718383)) (lf 1008905279020367879))) (node (node (node (lf 1646737) (lf 1144030862511161428) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 15234367508) (lf 12148170915) (lf 12148170915)) (node (lf 12691760790363645214744) (lf 91264834125844) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1153061709118554302)) (node (node (lf 84022336846697872777953286) (lf 1144046255204073502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751533025091634) (lf 1022424879901212728) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510223393) (lf 7969840199041750106134) (lf 6510223393) (lf 6510223393)) (lf 3424565)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 855760899175251980) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811083) (lf 1153043561135718432) (lf 811083) (lf 811083)) (lf 3457393)) (node (node (lf 12550758539) (lf 8855401042256591503444) (lf 12550758539) (lf 12550758539)) (node (lf 130856783528078) (lf 7969669057857863204878) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731804336) (lf 855787288662622268) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 12483354682))))) (node (node (node (node (node (lf 548869) (lf 1008908580038639674) (lf 548869) (lf 548869)) (node (lf 11476967565) (lf 8855446078252865290324) (lf 11476967565) (lf 11476967565)) (node (lf 62127843418129) (lf 6493974567954688507918) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 8560172059089269456956) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 1026938371845161046) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 17181925396) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 1044931877552914452) (lf 123709622509769) (lf 123709622509769)) (lf 17249067233)) (node (node (lf 963853893275631750) (lf 100067235512366) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107379) (lf 140754334187576) (lf 12685107379) (lf 12685107379)) (node (lf 141302345441441) (lf 855766397941694486) (lf 141302345441441) (lf 141302345441441)) (lf 3211577)) (node (node (lf 10773348921001831055364) (lf 9372080998813587701818) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504451858438) (lf 6051207673089068548108) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056429) (lf 1153018272636338212) (lf 2056429) (lf 2056429)) (lf 3506547))) (node (node (node (lf 1597575) (lf 15033475168) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9371954915616207143002) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8560117990604973473806) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 972881979022901310) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187981) (lf 1035951068658057312) (lf 1187981) (lf 1187981)) (node (lf 103366442524850) (lf 1022407286104293408) (lf 103366442524850) (lf 103366442524850)) (node (lf 1126021967331868874) (lf 1044939574134423572) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326217)) (node (node (lf 12416393367) (lf 116560312827956) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148527) (lf 1022424880303865918) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 6493992592248802672672) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 88859811120685952419553286) (lf 123159664394326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352521) (lf 8560027917512914272268) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 828753596270444582) (lf 8389501029) (lf 8389501029)) (lf 3539327))) (node (node (node (lf 122887) (lf 17046757502) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 1022408384273760268) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295908548) (lf 747680004065902612) (lf 14295908548) (lf 14295908548)) (node (lf 2056315) (lf 999917870841004112) (lf 2056315) (lf 2056315))) (node (node (lf 3288473613) (lf 12080021534) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1022418281489170468) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034719) (lf 6493974572352735019030) (lf 53332690034719) (lf 53332690034719)) (lf 3162391)) (node (node (lf 12617777292) (lf 8265123228703135580212) (lf 12617777292) (lf 12617777292)) (node (lf 139650796044470) (lf 140754334302278) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 1153018272367902752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227993)) (node (node (lf 3288670245) (lf 131956697071716) (lf 3288670245) (lf 3288670245)) (node (lf 1794251) (lf 8191210129628363997196) (lf 1794251) (lf 1794251)) (node (lf 8523735143) (lf 7231979457584931782704) (lf 8523735143) (lf 8523735143)) (lf 1008901983103090734))) (node (node (node (lf 79791760605869320014184452) (lf 963886877416013908) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030849705) (lf 124804099866638) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631447) (lf 891800691847462932) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 12013723795) (lf 981901273039798302) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 124805710479398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587351) (lf 6936768487716607623190) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 10625756950164884619280) (lf 8855464076158700388406) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289283) (lf 140754334580840) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 8560172043696106668064) (lf 15638257833) (lf 15638257833)) (lf 3424615)) (node (node (lf 1400875) (lf 8412697194487219961932) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 828740400520003598) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 855785089639366712) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12214255621)))) (node (node (node (node (lf 548871) (lf 13691297868) (lf 548871) (lf 548871)) (node (lf 12685025421) (lf 9372026969911710318676) (lf 12685025421) (lf 12685025421)) (node (lf 12396716473473078722576) (lf 720654011073822734) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056419) (lf 1153030368875036732) (lf 2056419) (lf 2056419))) (node (node (lf 1171595) (lf 1008926172224684122) (lf 1171595) (lf 1171595)) (node (lf 33538661834789) (lf 1022418280549646358) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272277) (lf 1044936275599491092) (lf 15101272277) (lf 15101272277)) (lf 1157564759124345056)) (node (node (lf 1253401) (lf 119858445107246) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 891816086956720188) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 1153025968278323222) (lf 140752589668512) (lf 140752589668512)) (lf 3326265)) (node (node (lf 12148056227) (lf 123158993305676) (lf 12148056227) (lf 12148056227)) (node (lf 14430036163) (lf 7010438364923710062604) (lf 14430036163) (lf 14430036163)) (node (lf 2056431) (lf 8560136017098110894116) (lf 2056431) (lf 2056431)) (lf 3219847))) (node (node (node (lf 1335443) (lf 15301910628) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 8855464099248444571744) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 855761999895183374) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 8560289153779092930622) (lf 7986798679) (lf 7986798679))) (node (node (lf 81604190059559036492267526) (lf 1144037459580928096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 846764697520144416) (lf 1499191) (lf 1499191)) (node (lf 6107603021) (lf 108857020432404) (lf 6107603021) (lf 6107603021)) (lf 3293453)) (node (node (lf 14564139161) (lf 125356405981236) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 1022425980218163268) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 738678305187987488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 127005875298467) (lf 139652339056726) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 8560081960708442816524) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 1153024869840420902) (lf 16980517101) (lf 16980517101)) (lf 116557292929054))) (node (node (node (lf 1171591) (lf 981896877879017548) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 1022421578413490188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 855766396733407252) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 140753058463824) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 13690830878) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1022425978070679588) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 7231844335302459260950) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 34636831121423) (lf 9298194940028278063156) (lf 34636831121423) (lf 34636831121423)) (node (lf 4765294659) (lf 127558583386192) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999238) (lf 7010609512704666730528) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391835)) (node (node (lf 7046832169) (lf 139653412798566) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 8191237151226128269324) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 8560172052492199690288) (lf 17114734831) (lf 17114734831)) (lf 12080021509))) (node (node (node (lf 1646727) (lf 1026937272199315540) (lf 1646727) (lf 1646727)) (node (lf 1080961229026295952) (lf 124804636262420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 999917878962176150) (lf 792723697592205332) (lf 999917878962176150) (lf 999917878962176150)) (lf 14093884496544365527102)) (node (node (lf 10182836929063844724740) (lf 1144031961552699422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639145) (lf 846773493613166640) (lf 12416639145) (lf 12416639145)) (node (lf 6510338129) (lf 1153018271696814102) (lf 6510338129) (lf 6510338129)) (lf 3309863)) (node (node (lf 123156108083344) (lf 116560715481146) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 6789041407241773760524) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145161) (lf 999887084515360800) (lf 16175145161) (lf 16175145161)) (lf 3309929)) (node (node (lf 1400995) (lf 9298167931624653324364) (lf 1400995) (lf 1400995)) (node (lf 16040845511) (lf 140747017977870) (lf 16040845511) (lf 16040845511)) (node (lf 141303419347177) (lf 891813886658396216) (lf 141303419347177) (lf 141303419347177)) (lf 981884783251111990)))) (node (node (node (node (lf 286739) (lf 14228168788) (lf 286739) (lf 286739)) (node (lf 15906349221) (lf 9298140915524447191126) (lf 15906349221) (lf 15906349221)) (node (lf 6107603027) (lf 1153009475066789902) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 140750105477180) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 1035947769988956250) (lf 1663115) (lf 1663115)) (node (lf 33538661720085) (lf 1022424877619511318) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 103359462211604) (lf 15101272265) (lf 15101272265)) (lf 3416479)) (node (node (lf 5972893719) (lf 139649654702126) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 972880880249536572) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 891795194960723990) (lf 827491) (lf 827491)) (lf 3522875)) (node (node (lf 15369314469) (lf 138552156323916) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 6051252709085342334988) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 8560172045895129923620) (lf 1859755) (lf 1859755)) (lf 3441021))) (node (node (node (lf 106501) (lf 16107044869) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 9372081023002843512934) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1153030365788028942) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886969) (lf 999906875724660804) (lf 17248886969) (lf 17248886969))) (node (node (lf 11745239183) (lf 1080989263955099748) (lf 11745239183) (lf 11745239183)) (node (lf 34638307581975) (lf 124805307826208) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389402709) (lf 122052099571732) (lf 8389402709) (lf 8389402709)) (lf 3260687)) (node (node (lf 1794187) (lf 139650057355316) (lf 1794187) (lf 1794187)) (node (lf 69823216672799) (lf 1044959921273897028) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 7305658338692754096160) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 8486322021408760414342) (lf 131956025983066) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1153022669072302092) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 7010591507102250238000) (lf 15906676941) (lf 15906676941)) (lf 123154228576286))) (node (node (node (lf 204807) (lf 1026932874152804428) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 1022435872064864268) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1044917583901540372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 10805715085) (lf 15033171998) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 140752723410980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025195735) (lf 8191075027137100775446) (lf 123710025195735) (lf 123710025195735)) (lf 3178785)) (node (node (lf 52228882882575) (lf 123157516910646) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161600707) (lf 1022439175700070488) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1153024869437767712) (lf 1908841) (lf 1908841)) (lf 3342685)) (node (node (lf 12416524455) (lf 7896161338824648720460) (lf 12416524455) (lf 12416524455)) (node (lf 5436448781) (lf 1044912086343876620) (lf 5436448781) (lf 5436448781)) (node (lf 1958119) (lf 1044931877553176624) (lf 1958119) (lf 1958119)) (lf 954862085975212084))) (node (node (node (lf 1646725) (lf 1080980467862077524) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 103360737280020) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 90165322481684) (lf 1777753) (lf 1777753)) (lf 141304358756543)) (node (node (lf 10182981059645284720644) (lf 1144034160575987742) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 833265998702641304) (lf 140754334122032) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332689952801) (lf 7010609507207108591638) (lf 53332689952801) (lf 53332689952801)) (lf 3260721)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 720652908340871180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 8560262115688654241824) (lf 892971) (lf 892971)) (lf 3285391)) (node (node (lf 12550791339) (lf 8265105231896812109908) (lf 12550791339) (lf 12550791339)) (node (lf 130856783528134) (lf 6789077437138304417806) (lf 130856783528134) (lf 130856783528134)) (node (lf 9445818464107210014896) (lf 8560289150480558047288) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1135007170581987382)))) (node (node (node (node (lf 1597573) (lf 14630469637) (lf 1597573) (lf 1597573)) (node (lf 1062946280492531852) (lf 9372026971011221946454) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14295916739) (lf 792711605111881742) (lf 14295916739) (lf 14295916739)) (node (lf 8389566549) (lf 1153049060572987452) (lf 8389566549) (lf 8389566549))) (node (node (lf 1207006482449645572) (lf 1144034161180262490) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101716973740197) (lf 1022435872735952918) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844703002698) (lf 140750105313300) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 3825475609) (lf 8486322028001467220020) (lf 3825475609) (lf 3825475609)) (node (lf 1548469) (lf 1044959920737026108) (lf 1548469) (lf 1548469)) (node (lf 1876195) (lf 8191327228716233981974) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 56628540203047) (lf 131955623329876) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 7231844329804901122060) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 140748494864420) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408255))) (node (node (node (lf 1155205) (lf 16912539772) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 124803965157388) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 8560289127390813863950) (lf 119311307530437) (lf 119311307530437)) (node (lf 17181769912) (lf 972886377069412422) (lf 17181769912) (lf 17181769912))) (node (node (lf 2214731791) (lf 1135039056553410672) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091763) (lf 1044959918857977888) (lf 105015777091763) (lf 105015777091763)) (node (lf 1567320846489043028) (lf 1044957166320730132) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3227925)) (node (node (lf 1319053) (lf 9298077846437966217268) (lf 1319053) (lf 1319053)) (node (lf 140200551866543) (lf 1022435875957178438) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062975421309026468) (lf 6936768493214165762080) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424599)) (node (node (lf 2751782949) (lf 126458870415456) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 8560136003903971360780) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 8560118009296671146032) (lf 1941709) (lf 1941709)) (lf 139646903238686))) (node (node (node (lf 598033) (lf 1080976069815566412) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 140754333827084) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 792721498568917012) (lf 119311441748119) (lf 119311441748119)) (lf 140754468946156)) (node (node (lf 1204243) (lf 981896874993221662) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 1022420480646676518) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114603743) (lf 738672807629848598) (lf 17114603743) (lf 17114603743)) (lf 3326241)) (node (node (lf 10551960982613777367054) (lf 9371864823832450269238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926090784102505085681668) (lf 140754334449752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 8191210140623480274976) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424613)) (node (node (lf 15637749925) (lf 8855392030659290234956) (lf 15637749925) (lf 15637749925)) (node (lf 129756131049668) (lf 675618010907705358) (lf 129756131049668) (lf 129756131049668)) (node (lf 1958063) (lf 1153049059767681072) (lf 1958063) (lf 1958063)) (lf 1008905281637974068))) (node (node (node (lf 1384601) (lf 981902375437156438) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 124809065988116) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1044926379994693652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153061709118423230)) (node (node (lf 84023517438318590189256710) (lf 1144052852273938462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751533025091626) (lf 124806918438968) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332287299617) (lf 8191201127926667378710) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 882782497342128140) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1153049058693939232) (lf 614443) (lf 614443)) (lf 3482023)) (node (node (lf 11879669925) (lf 9298122900026426048596) (lf 11879669925) (lf 11879669925)) (node (lf 130856783495310) (lf 8191029986742780477454) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011597586608) (lf 7969849227131725791292) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 918836587491065914))))) (node (node (node (node (node (lf 90119) (lf 1008908580172857402) (lf 90119) (lf 90119)) (node (lf 12685025445) (lf 9298167936022699835476) (lf 12685025445) (lf 12685025445)) (node (lf 62128917192777) (lf 6789122473134578204686) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 1153029269363392572) (lf 974899) (lf 974899))) (node (node (lf 1006739467) (lf 1035945570965700694) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1022405086409916438) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 140749299908628) (lf 15101272279) (lf 15101272279)) (lf 17249050865)) (node (node (lf 7896026202252887867526) (lf 102266258800686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325107) (lf 855787289937690684) (lf 12819325107) (lf 12819325107)) (node (lf 140752589668568) (lf 7969849206241004863510) (lf 140752589668568) (lf 140752589668568)) (lf 3227961)) (node (node (lf 88255274414891845003001860) (lf 116561923440716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 6493929530858903093260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941707) (lf 828752496758816804) (lf 1941707) (lf 1941707)) (lf 3252619))) (node (node (node (lf 1204363) (lf 15033171975) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 9371981937213971415130) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 1153022669206519822) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 999903577189777470) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758505101) (lf 1080987064797626464) (lf 13758505101) (lf 13758505101)) (node (lf 101167217918116) (lf 1022408385615937568) (lf 101167217918116) (lf 101167217918116)) (node (lf 6510305365) (lf 140750239547412) (lf 6510305365) (lf 6510305365)) (lf 3195149)) (node (node (lf 14563877015) (lf 117659824472116) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148511) (lf 1130525565012131902) (lf 34638576148511) (lf 34638576148511)) (node (lf 64328477483045) (lf 6789140497428692369440) (lf 64328477483045) (lf 64328477483045)) (lf 3342661)) (node (node (lf 88859811120685952352403462) (lf 126458199326806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094345) (lf 7010555458514021908492) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 8560118003799113007142) (lf 7315693645) (lf 7315693645)) (lf 1105925))) (node (node (node (lf 188423) (lf 954875280248963148) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 1022413881831981068) (lf 131404458745999) (lf 131404458745999)) (node (lf 14497259716) (lf 792716001010696212) (lf 14497259716) (lf 14497259716)) (node (lf 1024123) (lf 1044953867785797712) (lf 1024123) (lf 1024123))) (node (node (lf 5435957261) (lf 12214255646) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 846766896543399972) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 6789122477532624715798) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 18144022421519) (lf 8486511179185817124916) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044462) (lf 124809065988176) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 6936804522011184791584) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 3825541157) (lf 138553766936676) (lf 3825541157) (lf 3825541157)) (node (lf 1663115) (lf 8560145011103226118156) (lf 1663115) (lf 1663115)) (node (lf 7449927727) (lf 8191210149419573297200) (lf 7449927727) (lf 7449927727)) (lf 1035923580867362862))) (node (node (node (lf 1187975) (lf 963886877550231636) (lf 1187975) (lf 1187975)) (node (lf 132503030849681) (lf 1044959917650018318) (lf 132503030849681) (lf 132503030849681)) (node (lf 118211661586583) (lf 87966299193364) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902529118)) (node (node (lf 14161207443) (lf 981902372551442462) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974313) (lf 1044959919260631078) (lf 101717107974313) (lf 101717107974313)) (node (lf 1144037465621479638) (lf 7010555464011580047382) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162407)) (node (node (lf 1297089471455625232) (lf 9298239977124063477814) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 639588114242846732) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145189) (lf 891800692518862880) (lf 16175145189) (lf 16175145189)) (lf 3457383)) (node (node (lf 3959808043) (lf 9298140910026889052236) (lf 3959808043) (lf 3959808043)) (node (lf 129756131000460) (lf 78070694445070) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303419363561) (lf 8560145035292481929272) (lf 141303419363561) (lf 141303419363561)) (lf 12214902838)))) (node (node (node (node (lf 155659) (lf 13690830855) (lf 155659) (lf 155659)) (node (lf 15906349233) (lf 9372081013107238862932) (lf 15906349233) (lf 15906349233)) (node (lf 101553901350691461164236816) (lf 7969714093854136991758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 972880879511273532) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 1008926172358901850) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 846759199962005526) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622493337) (lf 140749836845076) (lf 123709622493337) (lf 123709622493337)) (lf 3162371)) (node (node (lf 1677910037) (lf 123156980039726) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 1022425979681292348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564909216) (lf 882787995705966614) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359035)) (node (node (lf 15369281699) (lf 125358016593996) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 7231799293808627335180) (lf 15503777987) (lf 15503777987)) (node (lf 1958091) (lf 1153024869706203172) (lf 1958091) (lf 1958091)) (lf 3375485))) (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 9371981940512506298464) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933397) (lf 8191210130727875624974) (lf 5704933397) (lf 5704933397)) (node (lf 7986798647) (lf 1153043563148984382) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961376916589078724614) (lf 1144037459715145824) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 34638441930791) (lf 1022420480244023328) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389353557) (lf 972886377069330452) (lf 8389353557) (lf 8389353557)) (lf 3326221)) (node (node (lf 1532051) (lf 126455917625396) (lf 1532051) (lf 1532051)) (node (lf 69823216705567) (lf 124807723745348) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598382910851810972958756) (lf 8560027928508030550048) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3293511)) (node (node (lf 127005875364007) (lf 123159932829786) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 1153018271025725452) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 1153025969352065062) (lf 16175177933) (lf 16175177933)) (lf 117656670355486))) (node (node (node (lf 1237127) (lf 981896878013235276) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 1022424876948422668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 82468740972564) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 9731956877) (lf 14227767326) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 124805576261668) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938719) (lf 7305631311597431685142) (lf 52232909938719) (lf 52232909938719)) (lf 3408159)) (node (node (lf 52229017165839) (lf 102266795671606) (lf 52229017165839) (lf 52229017165839)) (node (lf 13356277955) (lf 138004279394384) (lf 13356277955) (lf 13356277955)) (node (lf 1071984270166999206) (lf 846764696245076000) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490139)) (node (node (lf 7046897705) (lf 138554572243056) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 1153029266142167052) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974511) (lf 1153029268558086192) (lf 1974511) (lf 1974511)) (lf 12080685108))) (node (node (node (lf 1187973) (lf 1035944471454072916) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 124805307432980) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 828752495148040212) (lf 972895731106496662) (lf 972895731106496662)) (lf 115457101795695841518534718)) (node (node (lf 10182981044251920580612) (lf 1008926169741606942) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 1022424879364341808) (lf 12416639129) (lf 12416639129)) (node (lf 6510338081) (lf 828744800177422358) (lf 6510338081) (lf 6510338081)) (lf 3326247)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 7010402336126691033100) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145129) (lf 1044923081460154400) (lf 16175145129) (lf 16175145129)) (lf 3342697)) (node (node (lf 1532075) (lf 9371954907919625748556) (lf 1532075) (lf 1532075)) (node (lf 14966907023) (lf 5903633721598635327502) (lf 14966907023) (lf 14966907023)) (node (lf 141303419347121) (lf 999900278654894136) (lf 141303419347121) (lf 141303419347121)) (lf 1008906381015384118)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228185172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906152589) (lf 9371927891819419615318) (lf 15906152589) (lf 15906152589)) (node (lf 6107619411) (lf 6789140487533087719438) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8191327249606954909756) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1080983766262743130) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1022425977131155478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 972880879511109652) (lf 15101272217) (lf 15101272217)) (lf 3514795)) (node (node (lf 2214797333) (lf 9371900848231422787630) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1022435875286089788) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 972859988790345750) (lf 843875) (lf 843875)) (lf 3309885)) (node (node (lf 15369412773) (lf 139651667968076) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 6125039685380314759180) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 891802891542118436) (lf 2056395) (lf 2056395)) (lf 3473789))) (node (node (node (lf 172037) (lf 16107217008) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 138001326563388) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704818709) (lf 1044913185855504398) (lf 5704818709) (lf 5704818709)) (node (lf 17248755897) (lf 1044942872669454404) (lf 17248755897) (lf 17248755897))) (node (node (lf 783705509597364358) (lf 1080990363332509798) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 137999447359520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402701) (lf 127550328799252) (lf 8389402701) (lf 8389402701)) (lf 3326223)) (node (node (lf 1794235) (lf 8043699249423435006004) (lf 1794235) (lf 1794235)) (node (lf 69823216607263) (lf 140752723673156) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 747685504442744864) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260753)) (node (node (lf 8486322024707362447494) (lf 138553095848026) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1044953874296258756) (lf 7010609501709550452748) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941733) (lf 7231952435987167510576) (lf 1941733) (lf 1941733)) (lf 123154362794014))) (node (node (node (lf 335879) (lf 1035940073407561804) (lf 335879) (lf 335879)) (node (lf 62125695688745) (lf 1022439170599796748) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 140747554865172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701)) (node (node (lf 11879456909) (lf 16107044894) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552431766) (lf 140754334023716) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101321435) (lf 8560009908611962896406) (lf 15101321435) (lf 15101321435)) (lf 3211553)) (node (node (lf 52231030431767) (lf 131953610063926) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161633475) (lf 1130525566756962392) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 7231979448788838760480) (lf 62129454243941) (lf 62129454243941)) (lf 3318163)) (node (node (lf 15637749927) (lf 8043735291414593568844) (lf 15637749927) (lf 15637749927)) (node (lf 5167947789) (lf 140746884251660) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 140749300170800) (lf 16040911023) (lf 16040911023)) (lf 981883683739484212))) (node (node (node (lf 1253521) (lf 1135023663256404052) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 124807186710548) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1044925280483049492) (lf 53332287348821) (lf 53332287348821)) (lf 140203773386943)) (node (node (lf 1237015) (lf 1135030259721961502) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 846777891659677752) (lf 1531963) (lf 1531963)) (node (lf 6510288977) (lf 7305757412386998288406) (lf 6510288977) (lf 6510288977)) (lf 3309873)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 738667307118788620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909387) (lf 1153040262600785952) (lf 909387) (lf 909387)) (lf 3375473)) (node (node (lf 11745452171) (lf 8412679184486756958292) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 7010438366023221690382) (lf 122059348295822) (lf 122059348295822)) (node (lf 1085498367919587504) (lf 1153049060304551992) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 12482723845)))) (node (node (node (node (lf 1138823) (lf 14630821978) (lf 1138823) (lf 1138823)) (node (lf 1062952877965000844) (lf 9372081014206750490710) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14295916691) (lf 8560081961807954444302) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 882809985938522174) (lf 8389566517) (lf 8389566517))) (node (node (lf 1207006482650996740) (lf 1026943869269082208) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 103915996995749) (lf 1022439171270885398) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967070931) (lf 882809985133166612) (lf 14967070931) (lf 14967070931)) (lf 3227913)) (node (node (lf 5972959257) (lf 9297978767246163886132) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 140750105632828) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 8560262110191096102934) (lf 1892579) (lf 1892579)) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 720652911562194956) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 6789194543922755797030) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 1351813) (lf 17046683653) (lf 1351813) (lf 1351813)) (node (lf 131404458762415) (lf 1022399588180606988) (lf 131404458762415) (lf 131404458762415)) (node (lf 118761551708356) (lf 1153043559927758862) (lf 118761551708356) (lf 118761551708356)) (node (lf 17181638840) (lf 1044943972181082182) (lf 17181638840) (lf 17181638840))) (node (node (lf 3288473615) (lf 1144052852743716988) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957927) (lf 140752723378208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 140753058463764) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 1548449) (lf 7896161325630509187124) (lf 1548449) (lf 1548449)) (node (lf 140200551833775) (lf 1022439174492110918) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 7231916398394055458848) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 3288670247) (lf 131956428636256) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 1153024868095590412) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 1153022671488221232) (lf 1957999) (lf 1957999)) (lf 139647037456414))) (node (node (node (lf 335897) (lf 1135019265209892940) (lf 335897) (lf 335897)) (node (lf 1369155862660448272) (lf 1022405085873045518) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122610110881991) (lf 828750296124751892) (lf 122610110881991) (lf 122610110881991)) (lf 1153060609606910140)) (node (node (lf 1543675923) (lf 1008918473160097822) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 1022421580158320678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967070935) (lf 8560027923010472411158) (lf 14967070935) (lf 14967070935)) (lf 3195173)) (node (node (lf 1318945) (lf 7896161326730020814902) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 140752723886174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257893) (lf 1153025968949411872) (lf 15638257893) (lf 15638257893)) (lf 3457381)) (node (node (lf 12416589993) (lf 9298113888429124780108) (lf 12416589993) (lf 12416589993)) (node (lf 112713499443340) (lf 720654007852498958) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 846777890384609336) (lf 1974385) (lf 1974385)) (lf 1026919680147488820))) (node (node (node (lf 1646745) (lf 981902375571374166) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 127558583386132) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210304249880) (lf 828759092217905172) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1148555359906676926)) (node (node (lf 84023517546404981246148614) (lf 98967723868206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281258) (lf 1044959920468590648) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 141302345490649) (lf 8560136009401529499670) (lf 141302345490649) (lf 141302345490649)) (lf 3408183)) (node (node (lf 1351717) (lf 7896161328929044070458) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 76971182817292) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 109412288176133264657432618) (lf 6789194542823244169252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091)) (node (node (lf 12685025451) (lf 8265123246295321624660) (lf 12685025451) (lf 12685025451)) (node (lf 1071978770662473870) (lf 8559964868217642598414) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974965) (lf 8191210156016643063868) (lf 974965) (lf 974965)) (lf 918836587625283642))))) (node (node (node (node (node (lf 155655) (lf 1135009369739460666) (lf 155655) (lf 155655)) (node (lf 11879620749) (lf 9371981933915436531796) (lf 11879620749) (lf 11879620749)) (node (lf 62128917192721) (lf 6936696425724523053070) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 7969885255928744820796) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 1135024762768031830) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 1022407285433204758) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384969) (lf 846777889042399252) (lf 14564384969) (lf 14564384969)) (lf 17249050849)) (node (node (lf 963870386017198214) (lf 9371783754641110941742) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325099) (lf 882808887701962812) (lf 12819325099) (lf 12819325099)) (node (lf 123709958062240) (lf 8191210135125922136086) (lf 123709958062240) (lf 123709958062240)) (lf 3277113)) (node (node (lf 10773348927598900822020) (lf 117661435084876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497987) (lf 6789077436038792790028) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941675) (lf 8560118002699601379364) (lf 1941675) (lf 1941675)) (lf 3449251))) (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 9372026973210245202010) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569875) (lf 7010609502809062080526) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 140750239694910) (lf 8523800663) (lf 8523800663))) (node (node (lf 1679501) (lf 1080987064931844192) (lf 1679501) (lf 1679501)) (node (lf 103366241173668) (lf 1022413883174158368) (lf 103366241173668) (lf 103366241173668)) (node (lf 6510305357) (lf 107757508788244) (lf 6510305357) (lf 6510305357)) (lf 3244301)) (node (node (lf 12416458905) (lf 119858847760436) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 1044959920871243838) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 6936714450018637217824) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 7231916387398939181068) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 1153022670817132582) (lf 8389501005) (lf 8389501005)) (lf 1089566))) (node (node (node (lf 319495) (lf 963882479369502796) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 1022418279878557708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 828744798566531092) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 140751984590928) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 12482723870) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 1022420480512458788) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001951) (lf 6936696430122569564182) (lf 53332690001951) (lf 53332690001951)) (lf 3227927)) (node (node (lf 34636831121431) (lf 9298167918430513791028) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796011694) (lf 124809468690512) (lf 139650796011694) (lf 139650796011694)) (node (lf 131407277777063) (lf 828750297735561248) (lf 131407277777063) (lf 131407277777063)) (lf 3293529)) (node (node (lf 7046766629) (lf 139653278580836) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1153025967607234572) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 1153025970023153712) (lf 8523735087) (lf 8523735087)) (lf 1135002772669693998))) (node (node (node (lf 1253511) (lf 981901276059746388) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 140752723230734) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 999887084514967572) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544902529086)) (node (node (lf 1466515) (lf 1008923970718318622) (lf 1466515) (lf 1466515)) (node (lf 101717107974297) (lf 140752723427366) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 7231916392896497319958) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 15100813465) (lf 9372080996614564446262) (lf 15100813465) (lf 15100813465)) (node (lf 125908377182403) (lf 5903597691702104670220) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241481) (lf 8560181050895361425440) (lf 15638241481) (lf 15638241481)) (lf 3178857)) (node (node (lf 3959775267) (lf 8412724216084984234060) (lf 3959775267) (lf 3959775267)) (node (lf 13624729743) (lf 999877188910219278) (lf 13624729743) (lf 13624729743)) (node (lf 132507192074417) (lf 882806687403638840) (lf 132507192074417) (lf 132507192074417)) (lf 918834388467810358)))) (node (node (node (node (lf 286731) (lf 13691314252) (lf 286731) (lf 286731)) (node (lf 15906250893) (lf 8265123247394833252438) (lf 15906250893) (lf 15906250893)) (node (lf 1728595) (lf 8191075022739054264334) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 999902477678149692) (lf 2056371) (lf 2056371))) (node (node (lf 13624270987) (lf 1026940570734198874) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1022420479572934678) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564368585) (lf 855787287454646292) (lf 14564368585) (lf 14564368585)) (lf 3195139)) (node (node (lf 2214797335) (lf 131953073193006) (lf 2214797335) (lf 2214797335)) (node (lf 173726931304500) (lf 103360737443900) (lf 173726931304500) (lf 173726931304500)) (node (lf 140752589619360) (lf 7969876227838769135638) (lf 140752589619360) (lf 140752589619360)) (lf 3391803)) (node (node (lf 125906229436579) (lf 126457528238156) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 675616915288408076) (lf 15503909063) (lf 15503909063)) (node (lf 1958059) (lf 855774094523088932) (lf 1958059) (lf 1958059)) (lf 3391869))) (node (node (node (lf 1597603) (lf 15435874309) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 9372081019704308629600) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973385285) (lf 1153025967741452302) (lf 5973385285) (lf 5973385285)) (node (lf 7986667575) (lf 1153049060707205182) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448974183116652550) (lf 1035953267681312868) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638441930775) (lf 1022421579755667488) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389353549) (lf 1044943972181000212) (lf 8389353549) (lf 8389353549)) (lf 3162383)) (node (node (lf 1794195) (lf 131953475846196) (lf 1794195) (lf 1794195)) (node (lf 34638307647519) (lf 1022435875822960708) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 6789149504627947126816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663)) (node (node (lf 6715398561535624495238) (lf 125358956118106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 828739302619283468) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 882796791798988838) (lf 1974509) (lf 1974509)) (lf 117656804573214))) (node (node (node (lf 1368199) (lf 1008918475643289676) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 1022425976460066828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 972859988789870612) (lf 52232641372183) (lf 52232641372183)) (lf 2089211)) (node (node (lf 10805715087) (lf 14362001438) (lf 10805715087) (lf 10805715087)) (node (lf 855785096552530086) (lf 1022435873675477028) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 69825364451359) (lf 720658409120333846) (lf 69825364451359) (lf 69825364451359)) (lf 3490079)) (node (node (lf 52231030448159) (lf 112162400469046) (lf 52231030448159) (lf 52231030448159)) (node (lf 13624713411) (lf 17181728848) (lf 13624713411) (lf 13624713411)) (node (lf 1044962122311188646) (lf 7969840204539308245024) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3539291)) (node (node (lf 11342766245) (lf 139654083887216) (lf 11342766245) (lf 11342766245)) (node (lf 5436448837) (lf 972854491232206860) (lf 5436448837) (lf 5436448837)) (node (lf 16175194287) (lf 891809488611885104) (lf 16175194287) (lf 16175194287)) (lf 12080021511))) (node (node (node (lf 1253509) (lf 1035944471588290644) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 124805575901204) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962077846) (lf 855774093314916372) (lf 999917878962077846) (lf 999917878962077846)) (lf 141304358887647)) (node (node (lf 83418980840614172431630340) (lf 1080983764853276702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 124806381568048) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 8560117995003019984918) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 639588118269378572) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855486620552901755048) (lf 140748226428960) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083)) (node (node (lf 1400971) (lf 9298239989218691383372) (lf 1400971) (lf 1400971)) (node (lf 16040648847) (lf 6051207674188580175886) (lf 16040648847) (lf 16040648847)) (node (lf 141303419314353) (lf 1044936275599687736) (lf 141303419314353) (lf 141303419314353)) (lf 1008906381149601846)))) (node (node (node (node (lf 1138821) (lf 14362001413) (lf 1138821) (lf 1138821)) (node (lf 846773498378748044) (lf 9298167937122211463254) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14430150867) (lf 8560027918612425900046) (lf 14430150867) (lf 14430150867)) (node (lf 137454121795762) (lf 1153040264479834172) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1206973497100812292) (lf 1135026961791287386) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93091568025196665124454420) (lf 124804636737558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265118743802991411352) (lf 999902477677985812) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3383707)) (node (node (lf 3825410069) (lf 9372026949020989390894) (lf 3825410069) (lf 3825410069)) (node (lf 1548475) (lf 999902478013808700) (lf 1548475) (lf 1548475)) (node (lf 811075) (lf 1044917583902015510) (lf 811075) (lf 811075)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 119860995244116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 6493974566855176880140) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 8560181053094384680996) (lf 2056363) (lf 2056363)) (lf 3359103))) (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 124807724097604) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852433429) (lf 140747018469390) (lf 7852433429) (lf 7852433429)) (node (lf 15638143161) (lf 140750642348100) (lf 15638143161) (lf 15638143161))) (node (node (lf 1187857) (lf 1135033558995271782) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1022435873407041568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389304397) (lf 17180524564) (lf 8389304397) (lf 8389304397)) (lf 3178773)) (node (node (lf 14698373267) (lf 8265060178308352278580) (lf 14698373267) (lf 14698373267)) (node (lf 105015911309487) (lf 140754334285892) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070778040484) (lf 8560036935707285307424) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342673)) (node (node (lf 8486322024707295297670) (lf 139652607492186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 846753701128798220) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 828759093828583472) (lf 16980484301) (lf 16980484301)) (lf 126452763508766))) (node (node (node (lf 204817) (lf 1035940073541779532) (lf 204817) (lf 204817)) (node (lf 1369121227842846736) (lf 1044959917515800588) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 738678302235164692) (lf 122610110882003) (lf 122610110882003)) (lf 8389566525)) (node (node (lf 11879587985) (lf 16912449566) (lf 11879587985) (lf 11879587985)) (node (lf 855784546461073558) (lf 1022418281623388198) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140202833862875) (lf 6493992586751244533782) (lf 140202833862875) (lf 140202833862875)) (lf 3244321)) (node (node (lf 52231030431759) (lf 138550679928886) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 1044959922616074328) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 855771895499833376) (lf 62129454243881) (lf 62129454243881)) (lf 3514795)) (node (node (lf 11879653541) (lf 8265096220299510841420) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 8560262104693537964044) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089199) (lf 1153040263674527792) (lf 2089199) (lf 2089199)) (lf 1008905281503756340))) (node (node (node (lf 1384593) (lf 1135023663390621780) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 124807723646996) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 846767993437601812) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153061709118554334)) (node (node (lf 47832447049751) (lf 1144037459110920222) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665770) (lf 1022420481854636088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288929) (lf 846759198686937110) (lf 6510288929) (lf 6510288929)) (lf 3375413)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 792710503452540940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909355) (lf 8560289137286418513952) (lf 909355) (lf 909355)) (lf 3441009)) (node (node (lf 12550758563) (lf 8486466160781729382484) (lf 12550758563) (lf 12550758563)) (node (lf 130855441318030) (lf 675618014800035854) (lf 130855441318030) (lf 130855441318030)) (node (lf 1153054011731837104) (lf 7231979464182001549372) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12483338298)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 1062952877562298508) (lf 8412724223781565628506) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698602707) (lf 1153018271159943182) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 7969876249829001691198) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155211) (lf 1026943869403299936) (lf 1155211) (lf 1155211)) (node (lf 103916265447589) (lf 1044959918186889238) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070923) (lf 104458973855764) (lf 14967070923) (lf 14967070923)) (lf 3260681)) (node (node (lf 5973155865) (lf 102266661453876) (lf 5973155865) (lf 5973155865)) (node (lf 2072765) (lf 140750105829436) (lf 2072765) (lf 2072765)) (node (lf 1859779) (lf 8560289131788860375062) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 8560009903114404757516) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 8560081975002093977638) (lf 7584194661) (lf 7584194661)) (lf 3473791))) (node (node (node (lf 1613957) (lf 17046741118) (lf 1613957) (lf 1613957)) (node (lf 131403519221903) (lf 1022405085738827788) (lf 131403519221903) (lf 131403519221903)) (node (lf 14497259730) (lf 720658405899026452) (lf 14497259730) (lf 14497259730)) (node (lf 15571026104) (lf 140750776565830) (lf 15571026104) (lf 15571026104))) (node (node (lf 5435957263) (lf 837765192095219742) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 140754333990944) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 6051252714582900473878) (lf 53332690034775) (lf 53332690034775)) (lf 3293461)) (node (node (lf 1548429) (lf 8412670159695316156468) (lf 1548429) (lf 1548429)) (node (lf 105015844192430) (lf 1044959921408114758) (lf 105015844192430) (lf 105015844192430)) (node (lf 65427989127239) (lf 792721500716531744) (lf 65427989127239) (lf 65427989127239)) (lf 3178841)) (node (node (lf 3825541159) (lf 138553498501216) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 855760900383555596) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 846773492338098224) (lf 7584211047) (lf 7584211047)) (lf 810743599498428462))) (node (node (node (lf 598041) (lf 1135019265344110668) (lf 598041) (lf 598041)) (node (lf 11879702673) (lf 846754801915494414) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 846764694902669332) (lf 122610110881943) (lf 122610110881943)) (lf 140754468946108)) (node (node (lf 3422724115) (lf 1135019264605519902) (lf 3422724115) (lf 3422724115)) (node (lf 11511025036863824265240) (lf 1022424878693253158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612375) (lf 7305658333195195957270) (lf 140202699612375) (lf 140202699612375)) (lf 3227941)) (node (node (lf 1297054836638023696) (lf 9371900852629469298742) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 117111478853827) (lf 140754334498910) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608659625) (lf 7305793446681575456800) (lf 128108608659625) (lf 128108608659625)) (lf 3539301)) (node (node (lf 15637815465) (lf 9371900864724097204300) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 738668406630416398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 8560136028093227171896) (lf 62129454063665) (lf 62129454063665)) (lf 1035926879402246196))) (node (node (node (lf 1646761) (lf 1008923973201428566) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 138004279394324) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 882802288551657492) (lf 123709622509781) (lf 123709622509781)) (lf 17249067261)) (node (node (lf 118209782145171) (lf 7527082325669036064814) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751532957909034) (lf 1130531062167699512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025179297) (lf 1153024868766679062) (lf 123710025179297) (lf 123710025179297)) (lf 3424567)) (node (node (lf 55528894308389) (lf 8855419042361449857082) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736542807803314182) (lf 1044912086343385100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958125) (lf 792723699739787300) (lf 1958125) (lf 1958125)) (lf 3391859)) (node (node (lf 11879669901) (lf 9298140914424935563348) (lf 11879669901) (lf 11879669901)) (node (lf 62127843418185) (lf 1153003977508569102) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 1153025970828460092) (lf 958547) (lf 958547)) (lf 954865384510095418))))))
set_option maxRecDepth 524288 in
private def p24176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3441328a5b14d202140218b29015a1abc3c486d31d4d2ca6327865302960d14594474396a23cd455f80c90c7a2d6c1d1811d09f6102c39987850e8611f423d84471e760e441a6842f166d3cee2ca858b168611345508123010203441fb4f398246020279bc23503613cd67868e730c791b0e3c486c29e6712540404e73824e39ca3bfc7910efe182234fc69f00c539fe79880ed0d731d04352c78b0d7109763528e7f04b93cc61cf847c9e233c4c34d4a058e861e144ffc6d702c9275e25489d693fb12bc254885093c327f425b89e093af12bc25689d693d7037407d49e58b163c442fb49dd93ca27744f584ab1409277625284a713b9279651089e5096227fa797c12502013cb679289d0923b09c4139891c8dff1e1c37f4f2b8c421e063c387810c113ca63c287429e4f1b4c3c486ae9e471d0c3c286d69e2b0d0c1244f119e1e280432786531e2218f478a8f2305da3c94130834116513c964bc832712ad3c8e2b682691076020278ac64f13a13c46787856d105a148c50085950bba3c44273849509163c54790c5950b16224278ac081016e035406883e106f22d4452d8a69166e00cc1e98085073a103404c87311e271e2c3524f11937e162c2ca889114023c3c2b68f0d16a213e455f4f0d825239ce06b80809123012c02883f6905b162c41685650be120b6500858b112220b450fc1dd0ada17ca500c58b13b315ac2f8482d93b22804134882c9403162c2fb482d905620b4040489191222c8450f8a01061a271250fc65312e5280630782a312552766448860f0ca628042b28b2113b22c0c1518a83051e24aa4ecc565138a15944ec4a018c7204ac31d49d99ce60c344b948919e2618f444889d902522afa4ecc8911e2618ec2b5856d1e1a2afc2ca858b0bee3c4406b8f1491233c4c31d856b0ada3c344e2858b112217dc7888a01143e3c442ca858b13b23c560408e7b00960fda4ecc0d514b62d44328859507c20f4c4f184ad13b1287e31e863b0ada15ac245889f1e29280627c8b5091233c4c31e8f0d138a1254248865116a213e450f84ad1401223e448888f01013c7e44e889f01013c7636e869a8d3f1a7c07687730d793c6e23e854780c6151c3a24f139e1e18dc5ad8f0d0c1a3c4c0a08abf0a1e2a0c21f84f708622802789cf0d16a2165452d83e11e253c5e78b869c9e331d0c78bc7850e653c5613480809e270f4c4c64f1196a2165401f803b07be2cdc52d83d110a53c3e2c585f08dbf1e1436f4f0d8c16162c2b285f3040a14da785c12b0101198632686608e9f0bec3a7849a9e130b5c16780e10246040a783c1c303013c1632885d70cf93b4632785d91da11d3e38987190e9d3c0e32785d10cf13c0632583271dbd0ae631782b883cf079c0c0465b8c9a196a77fc0d702d51cee3c3873a9dfb10642514ebb8e321c4a3b2c77b0ec91e5e32583271d75199e3cb870d0c8e199c30282f69df739943c64ef98bc6094c1244ef78c4a170c33242b981ee0ae277ac36300613bce1dc83da9de30ec40404eef8db23bb62a380629dd71b5c382c7850e091c263aa87089dd316b42f847718b8219922bec7710af93b5e2e586768f1f16bc1e18ed68d271a4c3c746978d2e1e3432c4ee783e6166a772c36f07b53b5676a873a9dc716ec053821c8cd7191c3354ee1871e393276fc6290cd13ac60318eb105c53b7607081089db7106c20e80309db3171c32386290662199a76bc5cd0b353b563c3879c878b0f141e080309da7191c31285c30ccd3b1e1dc8ec69da30cec33c4ecf867a19e2766c1d5039e14da3b7c51d0a4206c23a6c57d0f1a1e643b746958d2a1d32246c48d01013b2e3c8874a87770efc1dd80309cc7398c3a547638ec61e72764c51f0a4200c2763c5bb1d253b1632386669d873ae43cb47638f0e1d8a760c21f1d7f03541354ebd814e087a75dc27305ed199632386649d731e643c64eb7835e17540d94eb5809e06bc2ea8e6e9d670b840318eb18e0e151e3b9869e8473013c2a3823903613abe01e81cf02e2065a756c2c305e53aae02781d1046a06ba754c6b90f161b52753c0c102bd3a9613b83089d4709d41684ea18c2a11a274fc4570c2d3a7674e8d39039a350274ec1c90396352274dc0e9087612742144e999d3235cc1d28d689d330e9c1d18d6c9cfb15241d68e7c9d2f3a5c6b1839d1ad93a5e1d283a11ac13a561d483da9d27194c0f6859a9d2304ac1d98e889d1f174c746c3b90b3500060088001086a0d6a745c1bd039634da73ec04f1cf93a2602781d301013a1e19f85d906853a160e482dc98bf04fc62f4e8383d216ec740c3bd0b3539fe3c586ee9cfb06cc01783909cf701441d680809af735ec2ef8d6e9cf30a9c1794e77827a0a9a73ac141054d1b763c586dc9cdf073c7374e7385e215944954e71824e05aa737c04f02e206ca393c7890e4d39b63238629066619b2735c4191cab194426a8e549cd301d424b4e678bb60ff2732c7990e19398e349879a9cc3191c19585c703ca19ac72c82fa9cbf09dc1534e5d8a3614d20acc0f702b1396e328841f09ba39561e184a29ca3191c72d470f8c8e395434b878d1ca21c3c349879b1cb719a433585fd0ae21962728c2f90c02394272cc79b1caf1e443874e558c8e1c343cb82f90c0a19a2729c27105ed394617d85730cb1393e3cc87969c9b14742ea81ad0aa1) (q (ReplayFast.packedGroup 6 0x16cc1b58e5c9edf1dfc3cd4f6d811602d27b5c0e1024604027b4c1e10add3d9e0ee82f29ecb07cc1844f63865a1c4c17d4f5984e20be237ac69b0dea096a74dc5a51d351a3e34786b09e9303f436186909e870ee4772c5b31dc93cee1dc83f29e6f16cc1b78e5c9e130f0c2514f078b6e196a76fc5d709b619da767c1df0add3af607081009d5b134c20f84a29d370d642944e7383ca0bfa729c5d70ced0fd62c683f498bf0d341c84abf82363aca4f5c033157d20b63228f3a8e9f192c3a7408d809602323ccc51b1eb11e467a18f088b8b191c2e245458a2a15123c5c6511e911e263278ece8f0f192c7294785808a27aa3c1c51510591df60278f368ef7077473941e7806e079a3bcc0371e0d1dce0918eac8edb16ec75e476b8c8e3b7a3b0c13b18bd1d5e22b8e9a8a53144c29440eb806a03aa2a1c5150a85061e01b8186830700dc0c14185806e06120c0c03703010d6e01c835a86bb00e41ae409b8066026a04bc033012d02660198098813b00cc04e40fd808a03f207dc04501f503e602280f881df00d407740ab808602aa057c043015d02b602180ac8163010c058419f808e067a0d0c04703410676023819c834b011c0d240f3806a03ca0c4c0370311068e02381a281e300d407840ed806a03b21bfc04906fd0e06024838086fb01241be438580920e121c1c049070519a632386688d431e6435047358f321d82390c7730e411b863b986e08d531dcc35446f38ee61bca359c7730d651cae3b987348e531dcc39540158f0a005238fc7850e3d1ba63c286e88d8f1e1436346bb8f0a1aea38cc7850e511bee38c86fa8da31c64368473d8eae1cf2367c7570d9d15f63bd857c8eb71dec3bc46f98f0e1be23a9c7870eb51c5e38b87528e4b1c5c39247558e2e1db23a4c7170e911cde38b87368e5f1c5c39747518eaa1daa38ac7550e291bd63aa86f48dd71d5437546e38eaa1b8a347c78b0d1d1c763c587508dcb1e2c38e468d8f121a32351c7890dc918263c186088d431df430440638d46018a34dc6a100c51a6634d80628d231a6403140158d220052347c68f00291c4e38987190f4619b217dc4cf065a0be4303864705f615ec30285770cda1d2e3cd87910e96126a17bc64b05ed0bfe32582fe85f3192c17c42fd8c960bf2336c6470cd9126e324849a8a57144c295452d8a2614b2297c5130a5d3d5e2d78f569e5f01347974aa18c9e2a825adc5ad16b5148e32685229daf193c76b4f0589c23c1211cc1d104713ad60e78eb49d6f013c75b4ecd8a363b3276ec04d1db93a963298ea49cfb075473e41af809e06ba0d8c04f036106ce02781b2836f013c0db439180a20e4233dc64f0cf519e632786788cef193c33b467d8c9e19f20dac04f0369128e32884a29dfb194477e465f8c9a197a0bdc52102f5154628e8550820701340814105809a0412084c04d0211041e0268106816b012c05a4101809a040229bc51b0a6d14e628d85388a9f14742a7454d8a3a15322a5c51d0a95065e01e819686e700fc1b94371807e0dc21bbc03f06ed0dd601f837486f300fc1bc43098ca60c2229dc51b0a751976326865c804300f401045358b5214d2594c5af16511dbe027876e8b8b0cd426885c48d1b1a3400a4f61818e032c6a3408d816a0234047c08f0b35108e1c8851f06a6185a0fcc59303f207dc30b8421084600c25a1c11900722d0a2a2c5c30a893d7e025804f04952a0e28e81ad15053d7628d85370c7607647a74f5b8aca18e2510ca21099213044784a219442133c47a45c58b8a18943364f598a42164c0cb821a9463144c28a8a309eaf09a45ad4dad985e08a46d64f4785da3d1a7aac4810c793d4e2878f3389263cca7a8c125024618f27a7c6390c7604ac1794f4d8b9a3d2e1dc83f89e93106430b4f4785d602027a2c56d05d618ea010c0690042065a7a1c04d009e0b5a7a0c48f0c7127662e689d88d2f191434b4f3f8a2a17143168f3e9e7b168c30c81e506563cf279fc19b0a893cf62e386678c8a199a787c03f1e1d3c8630c85a30cb3191432c4f178a3a2a0a788cd8d19360a446f04f0f8916111275cc4b710253a9e01e8e5e9ca707947294a838ac22a0a73fc1fd0b352d6e2e685f68ccf196475c86668e1b132c33246978d2e1c325a1c4331cfd116622c8616966f0a1c30b4b29807600f413081e904352c0e01e827505d20a92574c1bb15c92b567888062957f018c788809c9543172c33c4a838b92153244bc8971403106422145358a36159429a475d8ef61d72291c523007600fc2ca83df007600fc500880a94b7122c2204a0196a22cdc1e88a5a8d5f010c3c486af01592796327865304760d12460c8c706662532416c5c30a851a763c2869d00c51b6e39b81610e2e1b6a3a1c40b1e2e018a321c8c10656231a291ca011e1e15b42c585f7105a27947908f350ac2154c29186430c1e17745a88abf0e8618dc5948081091204942488a831d4e2d0c1cb8f3b006a2a840228b0302362d44064858b0bee09845ad802f02da0dd45748ad5038a0a4478ec0631e3a0602574cb3715422c0c5a8860f0b2a3abc10382d315d2296c1ef82b107a2253a79dc6190b46144c15282a302fa0c2c29586590eb61e1c3c94ea7950600d40648391005e0d3459b839d04c22d6e55080451606046c0d88ae9056206fc7594b299606046c5a880c901aa) (ReplayFast.packedGroup 6 0xa345374ac7851e0a4456350cf838e070456050cd874a0e8459650c7a18e1a62865c0c101922942864c69d0d321a9c80dc6a52035431e35280f2a18b00d401c8a76a187034411d826aa16b177c85a50b7875642da855c06d215524ae491892b06b2248259ec51b0a422cf2860c10f01f542ce024804515292ade86090b3156d430627c84f7168942fe28d852103b6065a85ec40106b22cb285dc2690bed42e63a8869aa16f147428f845d072142d611486f496b32d645a784fb157942ce27a8ab2a163146c28e806b00d215ba857cac30a4e2be20b1c69d02c52d4e7578248967b07640cb4a9d967a2d4c2268a9ca15b146c28e807d00f615ba855c07701ae034c3cc50a9826604bc0184bff8126039c09c4641808a19045ff45478a8e11da853c69b0e123a12852c57f0b0e0932851c179050d41667578c338b6a3972534c34d06e9299e39087448c83011c60c8049186629a45338641024a11841d59059009a0b2c162863b0a92108a84fc3c307f119060238c19009230cc5348a670c82119430b82cb02f2427c0d981d50c71427e024838f186519060238c19009230cc84f864082c71b5c0b14641808e30640248c33214a39f485181230c814296162863ca147041473e802b0c8242860e981b2a13f152431c4309850607dc184509d8aa23de42a5509b8b660d9429d5099819e3db284bc415093542563148ec4a12717242b085f0862b0c5432e5091882e185a2fdcf7d0cc917e62fd857f0bf1423e09081028d4309bc31786a0a11b107c234508b871e11a2386c6270e1927fe34e89fea11316d410e500983d607bc804508787860fca842c4d31f1142060e580c3012e420412c50838186095c04b90819e261bba83fcec50aee0bda83ec27d061141ee26d8f8289af135c33b507987620de283bc3b106e541d6327907384ea185a838c4c11ded41be2a982530bc541b61b78534a0d705c40d75069877a0f1c1b9415986660562833c1950b6a0862832c27b0545418e110821d031607bc0185061883210fa82fc5550a513a8e1748ea2a0bb187418686589f6716d47d94fbd8ca63ef282dc0e3024a040c797845b05930b2430b4e8f9d1e0e4282cc10501c7039407186169f8f0ee42ed8fc68d6b1cbc35a5057824a118408150558aa215ba1f2c3e50b0a0f7236dc0c90db61022829c27904fe0bca828c0eb209f0b7438486bea0670e541a580ed20660d6a826c02f06e6412e0c690498b6a14da746c37506e216cc74650478d46067411180b4a08b00cc0628690a0870304019804501ba1a7a820c5870b320f8281fc127019e3bc21fdc06100ba0164502847687eb0fd41fd503d81f2004c0ce503b8bae166a81cc26b03ba077c3205037877a3bf27a5c5d71e9540d62bf858d07c13f1e2dd8fc6a0671c9436050318baa06b42a6502f838a00dc02281111dd940b608c80dd089a03f2815c05700b240a638482dea04f10ec30b502587720f82811c53306e940860738616a03f0374076501d8d7e1c2417146ab82ea065a0c0c05f00b601840c086e30d7e1aac80dc0eb001a025a80ac05f00b6003c0099014a0330afc30b50178d4e025a80ac09720273f7c07650118d8a403e35280eca01b0d3462f855d06e9401e0429006a01727044ca84b513a13fae0758feb01f5402613d8030815f02140575007815a1ac47898098a00b184c16950039d8a400672c82f69fff075c0cb4fe9878a3fa27fec0d71ce13bc601f8ef08e870e8c27d80c90e853fee05983449ff30ee47c04ff7883e11aa6a7ce0d09e6353a302c60505ed3fd605e80bb1a7d300e06480bf180531c601a8039006e31c27f9c3a316953fc6068823b1ed93a562d683b90b9a3a541fb86330bea034411d80b5010e0f8262fc3a918bd3fbe0b781809d2b1a043198ff10b9a16b42fa805107723fbc1348e951e8d3fc62e685ad0bea0ee474a834704620d0c1dc86530b36147c28d86111de610fc1ba4fef807e00ec1ef4fa7858208d47d34fd38ca63f4a7f6c5d3035615427f5c6a50d893fa62e9859a9fcf171c3364fe585222e627f1c1f31f7d3f860e38eec88a703dc2294fdf8d521af27eec0e102053f6e1748fcc9fb307b418b8308856f03dc15b4fd7867219e27eac32d12ed3f4e13e86168ed70ccc3b5457b8af60bfa7e8c3350cd13f3e19a8fce8f0f0c343c34fcf8b8e19aa7e6c27505451e262ec87889f970ba431e4fc983d208727e3c1e90b353f16060809c9f87176419d867c9f8306541534fbf86263a927dec27703f23a927ddc3030c2d0ae60cd82b88de31bc47dcc70505c53e1e2e98f869f6f021c0184fb18b863ec43ce8e6c9f6b06541544fb3832a14da3b1c7631e7d3ec628a862d0f013ebe19289809ddf3bbc0af4fad84e60ae2304c60908a53eae2cc821c9f5304940834fa783a606d27d2c417087d3e8e1b1843c9f43029c0a14d1b84ee0a8a61ccd1b028a30e27cfc2130b353e7635286989f3706547ccc5b50a753e5e2d983749f2b0ef47c04f938b723e4618f86609f1f09dc30b4f8d814e0f8a7c5c1ed1d493e261de84a29f0f0e3c1f94f8586a20dc27c1c5d10ced3e062dd8f7f814e0f8276aced508a53dee2ae854b0a9e15fc2ea8ecd1ef606ba7becec30cb13dee0b885369deb09e477a84428c131cf43044f7983aa06ba7bbc4751c853dd61ad872500c53dce04683f69ee3))) (q (ReplayFast.packedGroup 6 0xec10b433d8bb20cf433e51c5805a04e28e1d02102713a062d68e8099a3062c10f4c0d99a2054c6064f8b81c2457a633cc3f18ce054c5ee4ca186223e2a1ecc43519410f5e1eb83d90b3516362bf858d07b547061a78376a37f0ebc1ba51bd8b6e3bca8b1c33722c542e6031873708111dd61d290b88e6b1cd43ba51bb8bb609227b9c58f0b2616647b9435586aa10a2766cecd036146e61f283e1007e0eea38cc3d30e31104e32484130efd040e09181029d4b07cc75251b783e206a40bd51b58b46186429551b3a35e42a28d8c3c9006146be21283c7094546b61de80a70b760f8a84ec02f06a642728d5c18b02f546a68d48615094546a625184250542062c85451a79cae0bfa8d2c5cd09aa0fe28cbc1ed04313f5e7eb858f232d3be62ea9031035a154c77c509b8f1a15dc84d51a383d216bc2cd474f899e19ac33485770aea180c3a75085883e42127becf7d1d89468682e8efb0f0d43fe08a90fe9fd314747f440938b2a024a8cac5a12329299e1cf8a669e4704747915119821e446238cc0c50e3111e608c8478a1df070487748c580d22312001c0490005439e08a90e6a0a3045c8284743823a1d0a7d8c6471f6107e632981f888470144211476d86361db28c1c3a3230544463299110a22713b488946d189a21b420acc4d102b1410e08790429ec7133c7b147998b021e6284ec5d1213942562e09094a2fb045c8be50fb817e43ea86cc1bb21b1287e2d78a1ea33f0454076503f83c240fa806c3b12019467626a850aa30b076c8c2519b863a1982883c1d9220d43f61d890fca277075489d4fef83763fba855c581215546662d88f90815f02e40574ff5817e3fd2601c0cb1805151631285448f0b04343c247838c4a1e0a3bec1d10ef91d5e1a8875693bb03344ee4f078d0e3c1a835c1cf20d51906021864094d30ea453445238b06148a75ac1711d69024e81080930271465e19c907ca2e309ec8b851959efa425235cc1190d71464e1308fc8a137399417b476d832a1db484d81ef03d600c413d82a69e1715c42b990028dfb077478542b58efe1bf415a4eab85823aaa8b7c4f522dd453e1b8914f06e946461d180cb0d21463e2ed8f6ca31b0114089869ca317173413551898b0a0fe2237c48508dd461e2ed83f6a30b14cc0cb518389de10228c0c5af0be90d6e01c871f0d3a002c1ad517f81a23db280ad015030145f614880f28d5f1b4c00686aea2f73c4c0ed853300be016c1c9901b013a0a241e58197005e43f28bcc57f0b1e086236fc05f00b61b7a8bbc02306e545d637986d8a2e7024c048859aa2e309e401847bd8f7a058209bc137006145be1ce842f079e299e533835a9daf1a0476b4f8f8ca63e3a749ce9322db04c40968ec8a2d716b41dc8f4d049f08cc046c0d10119091e127858f048d45a62d88660a2cf1e8c33546d182b21b443d18e6ca2cb06340bd4f979f2e0f821eec3dd07c216cc534516384fa3d928b0c51f0a360dd282fc59f20bd443620f84df0945433e06e90cea03f043480f47198e3244328afc123058604028aec3f518be44bc1dc85d307f1456e1b8912f069e0fca8acc6c10e9211f28abc5a90a6d42e685c855aa2ab440c1c8502181d240828a9c3d322a3021405c8098a29f16cc29b514d8406166a8a5c039073a3bb28a4c3ab0101451e280816aa28b1cbc031514385220b8a8a0d01d01d508861d9913c842f085c2c38220a27f1c9c1be47298d921ca41be513d825243ca807c533088511e623c900f0e81299e5338476a27715240d9513987b60fba89bc34b06f944d61d88374a2670eb41c851319866065a88ed11d01d544be1a683a906e144b61d78496a22704540a491188e331ccc39887191e26444c895c39706f944a60949127819e05aa867c10d2022433a803c0b9200d44960e982f2a247038c081512182be3bac170511f81da447635286d502bd2a863408aa0a2371b540b2511981ba439a88bc3cf06b5445615d86169cf7076c73d47bd8d5e1b4a3ddc7bd0f760202889c0110131444613b8e9e803f006400f8080a21f05d4143401d802e0074040429b8536185a886c3970811406e789901aa2170f5404c5109869e0dca36fc061202a060c36f86e10d4e1af404b800d01d9441e14d8196a20b317c881c5d30a99440622f90f4a1ff00d40b286d50dae1a9434e800701d943f62998372a1f7053405650f9819202fc60250238762408a34fc0350d3d43de01a811907461a7a85dc5af217543d60928fdca1e700ec069808093c3175c33e49dd8bb643524ebc4e31ca527561a8837687df0fbc4ee89e1096612d44ea43ef93ae277211fc3e707de166a119c233047e166a878c43520653c8e27b843102c23c8c23b5029a0521a6a877c0470736150434d86eb034143b601b8113008a0e9c7f046b981da1ae423b446388c6039408150eb81c23cba734c0791cd143a620b84810881000e3948eed00060df2873c1611d5203b2872c08b1d91438e1748b3ca1c301340279004918b012c032825104d52306460897b12b20c9446c48c191820c9c19688c4958725c4193895294e32b1c5618af7052629c286fc0bb14c54376147811701d5436e08690cf81ba03e2866d0cd16660e745a54ae9a19e2ba456850d985263fba86bc0cd21ab021c05a50d3807a00ec10f4fff8a3614847ff50d185622462563cac714ea) (q (ReplayFast.packedGroup 6 0x18442c085a1138e14a4953c43d133e12dc7c6cf8d132914a630c85530b26146c2c0851d0a5127c628e89ca8a530d5c1d885290ade1d4c0ed879313e20862767c51d0a364a942c4859103be3b3c95383ad07ed4ace1d79160a55f146c28e92af138d4ac628d89c6a55f15544e552ab8bbe2bc2952c5890b22184c305851d1f2618ec31f92ab0d16124c95252ad8a4e271a955c63b0c7e121434552a98c26147429081b1068a0b3a953c0d104d6184c11d8237059d11a630885010a0611a2952c4fd08460fca951c00d233d2c9e31e83b31d9d2996593814b14ca439607090e4a54311841f9529f8a3614740ea863d253b0ecc2b7529b8a364a627ded21b1f79329608a815e97d73294642822d17d546262bf9188a533105c7e94e4789f213dc7235297890218e226bc68309ad4a562b5856d010115d61e1857487fb175c1dc83fca5271734948c05100964a3e1dc83f6a51b17442a8528b8b9a16142f8522d87560fca046c5cd078619442fa808d07ed3f462b0854a9cf700f473d40ef81de004c0c2468f87863bf2056c68f015920561968fd11cb239ca409c813102a02023dec0850f7947ae1e99006a29301448a4500187720d341fb4fad883e48b2794c1231fb93bae794847c8ccf171c333466d864a3eb22bdc419249115d62eb83fc85ff132c20a85750af60bfc3cd85770cd91d3631384d10cd90f263288591079247aa34bc5130b461d3479042fd8d2e0bf2762ceeb02c9199e3338ec50c024002762cec50bfa199a944c327212941fe2d086588e231e8438882730c5241fa943cc271a96051467951d599fe0514614509b86ce110a785c6250bf51c4e04480308c0f19448ea46038c0e180c19587131ce515c630385ff0aee15c434b82f69c033c2c7be909b0cb1014e64a84351c01005635d801500a603aa942c5ad07b5464e2d79192a50716b4940c3bd07b525362d68ef286630cac198894c93e30c2c79048e386662542470c9f111c6132c47049f1899e13444f852358236059477582dca34b0f0c8d24ec39d8619aa7f6c32b0cd53e1e91a838f1f0e3fb407f83c48c0b19ac33485770c0949fe03e816aa4fb1704335462f882211d4304c64b04e603dc3178608a23b045488e47978c521e5a773c5ad1dcd49ee245863ca4f3175c1f952778b8213443138664a4eb0fcc939c3ab0721470e8b991c29fbf3f7c80f527181c249be0458138a4db16ac342865aa4d71314934c6270ee1499e245850ea4cb07c48e95263825202041d583f4a07b105c240846a8dd313941f946c78d8e1ba481e40ab810a02aa8c5c0d123160232930c0e30201497e0b790eea4bb0d5c222525b8336272a804c3471fb13e6e1898d1a9dd31734774419586363e6c0ca8fc106ce402292cc0dd0d3d15f61db857ca4af16ac3305255863a45a2929c30d12650bee19682fa943f099c50f4ee78ca63b9a740c6511d01460e05f9182a117136484552518b5a481a74dc61f1d3540fe025903ea20f05d488341958b6a0c6c7cd8195043e3f041b3809f22e1493e2dc8660a49b045434f4e878b72196a33dc6771d0e19ea925c1f1067d342e07b8d0aa493138478445b18966264a29dc5b10a753fae06e8feaa48f079417b524584c24602765c34d06e515ee72b8ecb0af5490e2e683f6a2eb17042f0506fa2ea057a246c443087e0db424650679f6641bc833457b8af6126a920c171230948fe1b98442a47b0ebc221523b86ae110a23fc47f24731364282474f863624c217dc2fb1cb21d3a91bc1e90b9e09841244695882e11fc21f45759d761e8c3888695082a132c33685750935422e20b847f211548d61c78470a467032c34c479784e60c9c78586590f2e3df2104c1e9049507ee0fd82090b35028605083bf07c148c62d983bb246200c2844c1ed211148c61b283daa3a719448e94f7d9e163df23cbc78d0aee39943cb52138b9a484a2f9c5af0be546562e09194943f07648bc8a1ea45f137c846522d871e422c915d0eb08e148a6731870ca44f1704386429784e20a5a801c32b0b8e079480152258b1e0872911c5af043546c68d791b1094548862d7821c91cf132c47350a78392429a90fc5d70cf148760a180890271468619491a0850309fc1405079a0f217d22ccc599078e0f248698030853b0a7430b521b807a0a9a507c4d1141d48662e685f4a42f30a40a68d529dcf173c77352159c2e38142198c9aa347173c8d15213a2d62d6a886c3bd22194846270833c9d07193c2ec8e82a41f1384729520d89be19da905ce191852054c67f52098b5a4092903c3b907bd4816130920383d23b8a900c31922c547fe094816a9ecb0cec7b251fd8ba2152a8fdc3af06f114ee01f803d0a7547e60518142a3ef05c410d51f58b5a0ef41f051f38b9e0d1a0c1c527030547c635d8732a3df031486451ed8ba6152a8f5d1710c2d38ae2ef8e2aa3d30e940b151e7874a1a728f2c5db07f10ade31782b6a3c70e942044551809e01442a851e18b32086a8efc17105a53c9e7938160a3bb16cc72e51db9d52058239ac7350bc546de13f91b6966f00b40178b36a3b30c6c8ebc0a720823b8a8eac41f0c2d0a061408030a3a7176c1e1859a8af315e43c051d1814e40d28d5c2792355473e2e8854ca39b0ebc1b84d779aee30440a98cd4a35707ac8d551cb8b0a166410f51c987ca0ea41ee51c7807a) (ReplayFast.packedGroup 6 0x22f2537ca6f02d529d6223851d0a3e112c2278b2f24e62caa537c4ff165e2cb41d1923294cb29947f88a6094cb05140a98ab11662049c06b816b0a022cd2519c1dd0a3a14840d98fa70ede0b1411b82ab16462a4c530815121b5281e02381c10d31272e023804515be0b1454949c78c662cd22b8cb350ae2271c16c863f0a063bfa4e3c2d9025218fa2b8c0d70ae2088c0ef8b350bde09aa316c00f012d15c616c8b5d0c5a0ac454985710726144431e8ecf11fb2cb445ec397165515c62b88ab105b22d7431682ad164629dc56482910c260a9408b90c5037e011c47e823b14c202ec75845118a3614741c988910a222cca448c393117a0e6c3f0cecf165515c616c8b5d0c5a29dc5648291022e06fc2b880db228118b653b8117037e2b240b78291033a1a8c38082dc8ae30aac1588a9302420402288c1df0bde15ba128c1bf056206720dbc51d0a42088c11781b715bd065e08d80c720de095a0bfc19706421444489825102fe20fc46c8325140d09462c485930096013c128451182fe065c19788d882ff05fc4ac419782fe25644488913032e20fc421916c832f14744e5862d0a36271c7c989d10c32168c32287e104a6065c185851112f609cc79087950f261d6c3c0857104c2273c95785e293e3146c28e8b270c75257e28e852103a206ca499c0f300920e6c7ce47e18fc224cc2c985891ebe20fc503493385ea1f840cb817f15a216242c9851d1cde3c523f0c891122517c628e852103aa06ca0cbc9f10fc217c430982a3126617c40bf851d032e2b6c7378a70922b021484141978be22bdc1588a8f051217c457b851b0a422b1c85f8197163601fc2a08b0d1d9e18fa3f0c5f10a3624544af802114e21f824afc9151f26257a503d16d12f5257e74989d0922b17c47f948b995122a7c2a08a9491231474290817f044606dc92d834715b91dce03e807f05e517c630985f1122a0ebc305851d256605fc24084230916257c7c9803f115622445b08ae71682150445c87731465257e31a89158be21644308851b0a3e10fc7c083768be324542f8829f167917c628d85f1138d22f61d083a7165d17c6532817f11562b0428e85f112be15044e548ab8a3a148485045f195a617c434485f10c2218d42208b5900a2277c1f7852911562aec45e49df8b2216041ed495f9656149c56545f19122160456985890be124565ab8a650c22184c28d8441122a0a9c4cf8a75138e257c5648a77052624ca4afc527159e10cc53749158c222d5c2208ad314ca22440bf85910b0214747378b3d051244d41038261219a0f7c58a8a0712be24544ef819b217a2b8a58ac5910b020f7c8ac91ef162a29da8f7d0c5162a2b7c5978b2d008e070408c91ee962b2c549585159949a294c2198a3aa26b16242c088910bea2b4a5abcad3112216242c086350be129964488b610c6a22445ab8b330c22299453e4b598d0a2b4e5698f93167a0a244488b59166629f45b0868b0c6a139c5ab839f023210cc8ac80f296b34abc4e74ad395a62d644e788910c6a4abc5998b57085e267a5acc6110c6a10f258ac35913292b4e448851b16c22cd49568ad294eb2c54584843314e9224689a8b590b12164444850bd95be0f445214b59a17a15ac31981e116b220fc79a4b598c662d6431b850ea4b7496c4ac50bd8c6642f25accb5913814a7e091801f22bd2d6694f86330c6e2d647fe92b8a53f18cc31b92b51ce22d62191c97b06462562516c611087d05fe7c9817e944b29341e98b2c82ff20fc4218a2d144a05fc176929504d228945168633253d28b641f8843144a05fc290851f21524aa4516525393a2494c4bd52b98b1216042fa86330bed4aa62c886110c6a1a2421f8f8107dd2b462c98581027e086a512c9d1107e2b4451290e10b26160410d80a7132a14a47a3c4af136d28965688613144a3d1a749c83f0b1216442c092531d2625ea512c31702fe2b445124f4785423d1a952c07700f605aa94fc17f217b16242c085f695a32b4431f90bf0c2642ae18d82a295a305fc2c486130b0242ac56885f4a15700f487085890b0215ac2b68631217617dc0408f510ef93fce30982a29e8f29c44994ecf8a3a147c230839096bb184c568cfff040a0a8a560cac10a4e2b7a55dc4b3096a277a512c20b14491dce294877294cb10cc85e4a2d8b1216042f8477d8c26147429082d10efa4012512c5930b02086c13082672551210601b81c513fd1dce51684a9144914a6290851f215111a62c0865a82ff14a417489cf255e20f44208843107e146c4e38b5d0a522cf44998f9313a20bac176929f0c6618d45688b5702fe4a9446c84691d9e3d1c7f990aa88d31844234846d15761dcc5324ecf87523b3a952d2af16ae14749528b3f18be3b3a952c9ab089a3f7454f50ab89ce02dc8558abb023a27fa94fc9cf255e2d8429491359f26274428d85910c2214747b4863707623e044ca84b7217b10f44cf4b5d96ba3e367c9868a96bb14a44e792af16c2270428d89c70b2218442c0851d1ed218dc1d8843d133e42f47c645298c264a9485692b50a5218f494f82d3226a05ac4e08abd09da44045ae52b795a62c041488a80a26b160432d851f0a3649ec89a85910b020f6c4e8899f096e265295ac51b0a3a4a9e03c80770add14a67c985289d9f16443088581254d14a64e889cf254a3b3c28d86310b22)))) (q (q (ReplayFast.packedGroup 6 0x27ce0f08ef09397146c28e89f713ea27cc2aa86390d1227e24e3c3a308123c6423b4547889a151a4b2c049008e2b824b1cf1322a5257e06490de91fb19cc1a148bd8aaa272203ec5f100f922ae318843e91232abc5518259154a05bc06d8087019a29b454282b3027e411c55686b70d6117c62c88f810be11f86069816a8f9f04347f547438d52025a389c10d24b11ace2c4859107ed1a5e16288aa8be3184428d851f06ee0dcc1d7843e8ae32d849558b4e8a232a74288844908962a52288cb3b089e2a6a1e6c1211fb908ae2c8858907f108a625584b711e101f603e8a76844b1844026805108d906de0ea863a8163012c7db407d816201f457c81c9038a2bb45ae8ac881632cb403e8af9022e06dc54980dd044a293411580eb0d7a08a437080cb01622bb456f877d12bd08ae03e8af905220a3c5648211161108960db8a9301ba0114596807d15f2045c01a8a370b12146c2c080c5045203ac1448291051e2b245ae8eaf217e2bb456f9005166643342fa8f930562177c4f589630dea25941e6822b044a1a5a114c0dd008a2cb403e8af9022e00d428e851f0d6e1af43618eed072643341cb8b2b0722111c07e82ab056217c456f41b7965a01f457c8117006a01340db82290d7a14442b88a6100861a6478986b315920a4407580db0e86148428f803b0e251ace5968511006a06dc03e8af9022e15c453080430d323c4c11486bd009a148428f803d0d660a2407580db006202243a1ca4d144a4542359c07d16ba2bb40218af9022e00d428d8eaf217e2b7c85a8b328ae301342b88ac9007a43922b8c2290d7a2cb428881b700fa2be408b8035052203ac00380131e39144603e8af9016e032c05f80c501922bb45308a4d156215c40438adf046e02d2114cb2d0dc208a406580bf01622bb45308adf04b3074411b876e845300d459681b700fa2be408b8eed008e2b7c003807d15f2146c1148eaf15920a443e742298c26147414482a520a20aac73741b787260e8c1cb87e1165d025636b8705022e07148a1407d836e2bb403e8adf006a011c0de809515622cb41148743165e18d459a4229958e2cd2057c3d30139025605786dd00fa2b7c0588f13012a04ec5264095812a289404e41b7845229840db8a4d010a02bc36e807d15be02c47898096836f04fc1038ac900fa2b7c05786dd036d08a605786dd00fa2b7c05886a500960964564822915620454288803b010e3b2406d820b16121ac614980ea8a2301f456f80af0dba02c412c822915623c4c5268a251f89096602580af007a2cf41038289149a406c08690e5152508a605786dd00fa2b7c564813d036f436458440b1965a032c06280c915da29345588141040e2c2486c8ac880fb06dc59681d30ede01f406580bf15da08dc530407d816222ac1628a9301ba04340e9876f05822c8c4e582ab006a16242c98eed1e921b2453a8a3321b601f4598824d028e2ac459a80cf228d02c60e9876f044622ac1608b23058a2a4c11486c90d660964576823714c2054405842599156070c54f422991560b0459182c51526074c3b782ab0b12164c51990db15da09340aa81470386072c5988ab115922ccc06783ed007a2cac748902d165d02be01a85890b261b1405788ab03a60b141608a330556272c3b78a93036e2c8c57690db049a04340aa8b3107da2cb459580cb205a1a6459781cb14dd02be01a8adf008e22f40578a93021a29940db8699165a03145268613019603245768ab103ba081c0a081271cf106de5478b2c815f22f43588123036e2c8c114825915da02bc4488a4d0a22298411d80b5004a0402448c25915da077409188bd0c26081c1058e788a231ac40db8b230452096457685110726048c45e8adf008e00d405c8107090e2cbc08c8aba8a2302bc0ee929e815f034406a8a61015e293212cc5890b26094c288824b0166224456f81bd0452011c377803511fa2ac408a82590d3123f609188bd020e224456f81bd008e00d40b589c7165e046447e8698938f13642c48591254122460658b2c8a23144405b80c3017a293486a8a6084b3146c28e839311222ccc7b485dd04b1144656f81b71646048c45e80350b12271c5998891140e04645978635020e0d1c22f86768453048c45e8adf008e00d4111851115da06f41148a610202009405a80b7019e2ac459681150d322a3e1d190cd0c6e2cba288c223036e2c8c45e8a8f0a2219cc59a451183ba2b7c01a85890cee3b5c31985110c6a09ac5998b2f016e04645034a8f84460d1a0dbc123117a2b7c1908a8f044606dc1138a6115da0344550817f03ba0c841798ca106612a860ee8aa104d52a3e56f86ef151e2bb40de8b2d01962cd412d8ac78bbe18cc5994a8f951e2cd255dca650d312a3e0ee8123117a2b7c02380350c66144459982f30c6a070459781190d322cb430980c9018a2ac452682071ce922f656f86e7055622f416189c716660704547819d02de2a7e8718ac8951f2c8c111822f044e29848bf8aec951303240b04a6f8c6e2cca532c1c1138e2cca47ec3a3165922f61558adf008e1b1401a861315260b5c08680dd21b603f42238a6515da06f453a8b3100fa23f445e8a6f14c20514558407d821a037407e84470c26182c28e807d0256108c597902d165523f6309860b0a3a01e405b842311fa1a6245eca6f1562031c34c8b2d07da) (q (ReplayFast.packedGroup 6 0x2a0c42c4771882a005c3138b030fa2191c3ce878104e248043fd46659e1e1e9c01f90e90cca21fc253887a8ccb3c3c3d385131606005c3b887d71116188433285c10b86229454188a08ccb105458187d7002e189c038806f00da01cc23786470cca1e743c082712402200a3b8c0170c4e16943d3807100de01b4039846f094e1dc4332879f0eb649b444a84010bc2154c2aa903111251dc600b85c10b86225454188928a7714ec037806d00e201cc43587a710c6223c4298f0f094e227218ac315105600fc01e8f988ed700f401f8f9910c11c4e0228712862b01bc036807100e60c5478788128b57158431c43158efa00fc3da83150fda110c20c87eb094e1f9c43184a90fe50c5641180170c52191c18a879b0b561dac43187a7103a129c405476b807e225c253887d10b916ae289803f0c323c84254830b0886103c30a84190efe486c13787d4862b005c01f90e90b560c543b545ab898a1eb218ac0170c523c043b8803b007e01c43fb88350ac2494440584b5107216ac34283151e9d1df63be87b48ed7005c3b587b310fe1eb626487ac8f67131426887b28ed7005c3b58ef70f6d1f3624586890c711df601f90e90f1a393c00b877d0fd22ca43f885c10e1a1e9c3f5477d8f1a393c00b877d25122ca441a477d8fee005c314803f21d21e3472787930a26191c594877d0f9a206441a826f0c421dc426287811046103c52d489b8b8216842fd489186423be2444c23505a5221e0228f4890f309f477081ad0f21218e01d803f0b6e481a21cc5131e55005e00b843890c32ca4458401780de01b401d8019002e00fc3f2886109ce20e40b5814308860c6420c81388fcb1f94430cf0f104520fe2bd81388fcb00fc00c80170fca280409c47e5826a12a440e47bb9a4a0a4c6a247a7807e2802317c1c709af0e848214439907e1ed4317843909c23f0c3fb44398bb218bc3dd87e52422138426b82f500de01b40b58073087201bc00c81010d0200f401f8ff70c6214e43d3841f1f1200fc41a880b105610041ac8d611a1a052471947e58bb2135c41147bb85ea01bc2ec862f09ae01cc3c4920d0873125c21c462f8032005c3178ed1027118be34188230cfe12cc41c443980de006408287f70fca20643d3882301ee00fc26384751532313c68784390c5d1ed6039806f00e201b4409477d86223a9a237c46f01021df43d347af84ea181a3bec46f01021df43dd83c31d5a218423780810f6a21e43d7486188de020443e84bd067a21842688863108d21f601d803f07c921e62688f93096e221a431c77d078611bc0408ead0f771eec3d747b58efa11bc04084bd067a0f0c3da8efd10f11ed63be846f01021ed43ddc4d10992396c43f47b5897a0cf423780810efa0f0c735887909a23ab443145b9863e16e23d8c32d04e20c347be45b983d216e486947af897a0cf441f477d88de020425e833d103a20fc26787a688df12f419e804d009601443be8e670786226c3dd84cd0986222423788ac8efb0144025804d097a399c1e1877d0f5e1ec4260846f0f691ebe25e8051009a133c264846f11191df63be84d1099e21f23bec7af09961ec237ac3a91d951ac62ef83a50de90966489817f865a2412058c2911931016e02d86b1027605fc35880b114ba02fc55940b180b6081c358805700b202dc058813b1eda08ec448417f954e032c55940b18076148428f80b080b723840bf805b018602e406286b1016e01f41ab86110c262acc54b8a6315de2d1412c8ae31ce22bec3be82b1088229e45ae82a508662b34148891891c3016c0bf80c50d622acc394c129146d1b2e03e83570a4e2b0485782b1150d05fe02d817f018a1ac45598503169d05fe308817f09b211aa0bfc17f00b6031403e83570b2216041ef8a9716722d142268b4500fa0d5c308843d07aa10bc4e9417f89ce016c05c80c500fa0d5c308851d0a3e44cc54b8a63168a2d2c1f68b470896110453c84331395016e0bf8a4f00b61b2c27386b1147e1ca42818a588e5301f41ab8a55147a184428e851f14a611ac225913314ae456422089ca80b705fc527805b14aa1b2e1f68a51017e28e202dc17f149e28f43588a3f00b602dc30884bd0d9647fc23546cb9476037403e83570c26182c28e8423075645645298471889611e20bfca3d00fa18441bd834b147603744af84bd089e11c40bf86cb1472054c39446cb889e01f41a586b1147e015c02d80b721321ca41be81550e5e292c365824301fa290c1588e71148d05fe27384bd14761ac451f807d06ae16242c886111482140c33b84a3088605fc21a88e09483113c03e834b00ae016c1ab915914a611dc89f873e92bf01f41a58a3d0d6228fc02b835714aa257c51c8a510196291412c8a43148229b427384ff22b2294c1e7844d14cd290651d8a3d00fa0d5c3088613024e04a45ae8a470efa45642208a41054a0a448684a6d8d6228fc51bc0b702d5257e05f8a508d63432c51b80c912be082c12c8b1115c61ac41038acd21b229e2358c0c9146e081c566895f009600ec0438ec901b6082c02b86e10d7a2c443588a7894cb016c02c87510ab51ca602b805b0e512986314827305fd1ca639480fa949b3c4c35292a3013128de06480c715dd28ce0638164944b0514803496592ca407a4fcc3971dd927de1cd8eec93eb03cc4b2c6a522351a5e4b286972165) (ReplayFast.packedGroup 6 0x210e0398811103612dc7ca880880e701cc41b483984d217e2296c59f0a5920d626880f71daa13447364297806e00d418682968a5b00dc01c85550a5914be30c852e906325a418689208a531af414c4017802e14a2415c01725290f2600b83c89047005c8a4481d802e3e1a40cc01724c5065600b8194891b005c2464815802e48c2140c0170501204e00b91b09017005c8d94807802e46a23b6c0170ed9201600b91709007005c8544801802e418a3ffc0171fd11ff600b8ef483f3005c0fc4799802e1e623fdc0171ea51fe600b8f328fef005c79a47f3802e3c323bdc0170ef50f1600b83c48777005c1dd47ef802e3b6a3f3c0171d1100c600b80308103005c04045478226151a3e3c7c70a770f5429d47c797520f3c5d345cb827a1f1c0698fdb0b96464c1a345cb9fb6172c3e3868121751f1e09e87c70fce1a0476b863b0c7213fc73847e7827a3f6c1a3813b23251f964cb87d3895e26123e3c0171fb61f1c94a82f10252346c1a186810c791f1e7ed806702d604ec34491931dbe0d1a2e5c5cb23e51f16308923b00f91746761907e836317642e881b081f3044407c4015806a0052237c04908dd1f0e0608a4c8bfb09dc7de42ff8c4e0bfa2cbc5970bf904de04881368f5b01243d6417f866a05fa388c3270e211efe26e8fac8c07171c3014299821a0a623d4c395226d1a4e19b88788aeb13842ba40ab817202aa2fec5871ee517162e6916a8b7b458474645998b0a1662049c591012515ce02788c486b7005c1d981df1e190a6606e80ea81330f441ad86a70132001400882988a571524211446f819227e218cc3191aba35e40ab8c1286330c64716814b18790c660a7814d185d0bde3498e5704e241742b982f68623005c18881311cbe062c76d410385ae0b3c07281028573012c02883f50fda0c6427283c307ee173415c88a708de3e4445d446f896a3e5442d42b990860c64028804b07ea13943d483c307ee174c2de858f230e1fb4033806500d201ac15c85fd11021f0c45185c50f3e1e6c3ae875b0d2611bc45485a10cb20c2c3df8f1f0aaa14ac00c817d04a645e23dfc5a1026a20148d090670fb511be44085c50f3e1d7431387bf113e49548b487db061611bc3e347bf8aaa417c1ab83db10a23a6c50088688bfb012c02887ed10860fd418c84e50786461c3d485fd097a3bdc3cd87c11cae04d43fc832d107619848cd830b05f2398413887be8f8312d47ca880e8bfb014402583f5063213941e183f70ba620c215cc8430632014402583f509ca0f0c1fb85d3230e1fb42fe86010572228c3e287c1116e19841859003026a25d23e0c4b30c3212d443788af0fce215a15cc60110860c64028804b07ea13943d483c307ee16248c387ed0f8222043e185c5066a1e7437f82b90fde1f94454861d0c361f6c3e988688fcb18042fe86610616400c3e3c13510091f06028804b07ea12f4421831909ca1ea41e191870fda1f942fe86010f8e12d43e08135102a1ff23e3c7f31f261f1a3f9c5fd0c021fcc33081350616400c3fc47f38c0217f409a8815100d1f96028804b07ea0c643d5cf9509c90c664138e5b06321eac20b87e48f571eac25484a510ed1eae43384b311310c6602580510fda19841858e5b10860c643f887ab094a207a3d5c8670f560bec40047f1882e120421f47ed8afe16141fb47eb8296054466747e9886a037408690328fcf0ef477247e580a20134240846c8faf052c0a38bfa8fab13d46b541f79e760fd44ee9034826f005c0fb81368fa709d43c547d180fa0d5c4ef42338466462a1f8c3f107d2166a3dbc0cf1ce1118e0918463203249823dac27521211ece2d690928f5b0e6c33347a7822e0a4416e479586960e541ae477d8066031434d4771829a05823b5c0330d3a1a44353872722a20df41e5834906e11bf690f84e48dd30e741d28e308cd700d40198b728ccf00dc7f04665827a04840708101079a426404591631cb604e22f1c01701021bf40ef863a8b9316a42b285368b73005c0268f38862b0abc86d429980720f441ce8f74835b1a0c76f40b18162377c1498c8a80e71a1c7434071a22a185c14c8f4e80db173426a9086802f01cc18a801700da01c413581ac8a770f4c6e4446f84e2400a039c46f00e6495c41c446f80e60c7c41c431580e620e20d6c31f238d02c614680b0807f0c3401f407390fa202c3f28eb8807f0cac01f406f8b923f4201fc1e50ccd00f613784388077399472784c9065a181200dc79f0eb645d200cc5c10bc5005e00b887d1015005e00b85b91071005e25b83150a76199441c803f002e280401f90e90ed616840378b0300320c2c0f490d30b6a20aa00ccf0f0cb218743eb84a90fa9005e01f90e90032168c0378f211e1e11142218615083206b400d807307220c2c00b8663007600f40f491cb21a615fc37441ada06239340d6863720ae0b4a037c07100de01b4039846f002e1e543c6875b1c9e3bdc33587710b8249f419081e91df11dc654188348cd7005c4428b2924d222d2332c3150a7621d43328b030fa61874038806f00da01cc237801703d22ca443885c10b4219642fd87950f1a18943ad8e4f10da2244335466596061f4c185830d22c61ffa29dc3150a761ed42898b0300e201bc036807308de005c01f90e90f4e218c7878665109e211c3e8884b0c421dc477b926b10aa))) (q (q (ReplayFast.packedGroup 6 0x228c4498894915b31a4451d01d203d225608881c91466218e7dc86d685bb0724144842b1142004c6298c6905ba031c0e4828910c629fc53e90911db90b7630a827b04ea0b72449c4f91969218e155923509ee13b465c910119751c0607986a50daa059427c8dee8c1b18fc2488481020903e602880f885bb3cbc21f40f981f2050a128c467021103e630a808908860d3440240138026094409e8c8b009e10ac15182a90c2a09d475a81cf1cde03e416e854b19de2ec4061887101060e34402425184a209d4159c13d0545094609e82b30026013c15190650552185413c8eb51cde41ac2a5860d085641ac111804f0c2a073c16e82430e02407c35e86f31d6a39bc2a581c9039e185421f812904a2208a380c1c916fe24545f4460d84a6183216ec75f05b918364318443069a00c2159c1c9051210ac15982ab0b16183216ed13d087d0ace0e488a318a604f407cc1211149004e44980f91126004c6d2842b1916094c44282b31bca37d47cd833f044610ac645901f0d7a1bcc09e82a30c2a0674128816b025210fa128c0b704ad004e21588930026407c35f87090222094c442828905c50676281843e8027067463d889304a6221414482510026328a0cec89301f303d413a82d280270ac4088828905ba1c0435186c31f360d0c0098cbd0ce603e465d401380260674111833e81f3044407e80f9098e112c4a9850319710ace80f86b70d460acc113819d001e04ec5d880c310e1094608882b11d0a1c04351822704a2003c09d908316fd224e4498c53112a224c306cc5314fe29f43064895824229fc53e8107112a0402452d0650201224e4528892914f0cc448948a584a62214451c2890856228608b889da03a03ca44ac27b2121224e57e8aff19de0484326d2610c1b1ed442c458b822e413c07944bf98d21c4c66a446b90f21a9a220c44108d613b42758ab488d7110455c84f91691110630685950b1612fc44a8441087a0ea41f9444189ce11ac4498895113a12fc327860d0b2a162c2c1864d0d1617d42b083f318be110244ec64f0b2a162c326868b0bde18fc3bd804b07f1225644984e702523bfc44a44bf897e13ac23584bf09ce227444b84f516a9227632885950b06193489c4897825244b244ac64f0b16160c326868b0c6217d2449c893097d11ae44a860d024204a423548958b2a162c44a489389d62d7a25fcb490ca2193c30685950b1612fc449846b025222561fc84e7224d224e2738121224e22462ca858b07f1223e327865109c9222e023804318012216442888b039606f46d2488b910a36740e08dba910b06fc0e681c91b3d22066d381bd1b7921fe0e081cd1a5d21f669b81bf1a91210608d884090f704944114879839a479a0fcc27d03f121d66dc8ded0bbe37ca41ac627106921c67ef809690df21bc1e983cf179921be71b83d517a91f2e33f87ca8c3f187c209486d86c600c23b1c33f1e051c7e0f4851b0b6a166a334c7631db118b631384c50cd1061e14c86bd0d521b840c4818700b218b2000c3cf073a031420487330e621c7c7898001221521ae1a5911690cf233c46c84cb11a1218e0458091049903be08b829101dd218601a90c890bb043487843bb82e208e402783b10a6607ec1dd910890b3038c8474479889a037423c48578252125a012c027004906ce0bc81b290ab35841ea8b9c90a7108c0168390909f0e8c23e484381a2020241ec83d16fa030c640483d818a032c5bb4829897e20a447b8a19099a288a41bc83716fa03245b94837818a03046324025804a0a1a419ce5924f9075602781d5010120be37a83f2905320a450788ec9053133c4734735839a046c76282e28a871cd42a144bf897e132426384c3142912fe41488f3097e23aa414c4c50982239240ec907117e0ccc480402d805a00bc143407b80fe01ec24b481b99460a446f248118fa2484a404c61d061a1e5a3fac4c924f91f2e09e865e8be307244ff43c9878e0f22156c6170be210f203ac07505e506de6478c87055a31da0d7c1af03a606da3dfc4d510151e960ed81e105491dde13884388ebf48f421f47598fca12b425b8988802b07ac8b2400b87620d441ba400983ba076410b4007801600240038005002a405a3a9c0dd21b90bde18682f68b6f107c26e85b70f7d0cc61988903064e2412386c04f02e2202a37dc51b0c2d1ac60e586b0815702e479380aa8d2b0cac7f342a183ae0a82228c47308a119268de8a6903ed17867a690d7241116de2e98551103915f6324857c8a5b13dc27a8d64852f01cc4178821052e205c417852d106e12a42db452d8a5a466441445b79cb6206a296ce8724da20cc29687530eee1d6472785550b3e16fc33f85e1107a13ac77b429790421a544148297109e14b441b926d10650a5e38688090f4a00e403e87590ebe393c37d85b7106e186425484b31036204420c8135025e04cc3fa82970f961ff43c545b78b6e49b432d88330cfe49ac41e470d896a129c2588837103620449368419106614b43ac8e4f24d6492441e46958d2a3e4c41b469590421a5440d83c30e1a12d477288088e1b12cc408469589522082039c07310861a5425688108d2b12bc404882f0e1a1a5440b470d90a61e7438681ad1079214e3a9884f1e8620a2427c037007214be2d1852e8e1b170c386484b8aca3eca421c8431cd6206a423c1d905e5) (ReplayFast.packedGroup 6 0x262c080c4af1359015e02b8615215502762c1859507c1015e18d805681073194626814517c9015e002809d07663e6c02b8253051210ac2ee82a320ca0aa413a81db09223d54082810104aa3ed42b7825701020884067833f0105095e01185510b1e3b8c91f425586be050a041c253061e020c12b825511422faa1afc005013a0ecc15481db1f6a124405380a3063b0204011923e861f094c02c883d11422272080c09d0bba001415481db07660404151805704463d548328275013a124408280050552076c1d98289085602f404080b70146050c06780838106095e6468cf1176622d461240838392020c12b811118a90b766238c5d028a2f8a12bc1c9022e020a080d00f0add03c60e488a0817b17542a8409d8c7a015e002863300ad023e0fa808f0495015e18d805681071bc412b4057800a0a8c30a88aa802701441d48080800b004c16e8127085604ec3e2800500ae177c0e58cb717aa2d44061864d1a321c4c4388393073615640428e3f0dbe30dc0288d9b019e076404040578f8a0a242158bd9197a030c7258b6307a6027435386bb053203c469080db079a1ed40804005802618d418e835f0bbe0b74296813b027a0a242159061087e111420d841d082e001402b80bd018603cc5b78bb70d7e022c38a813905ea0c3a002c1cb0512001480f87130d7a0e9c1cd86a9179e38ec04b8051220a020c45740059a2a00145c7431d86be072c2ef82dd002614b4129863502762df40198c4d107a04f4215843f088a32c420d841d082e0e9c8c686a7012e020c04288f717ca441418e84e70f6d0d7e009863506bd151e1ff840513150d7e00982dd06be151c296813b051210ac47586bd0d821aa43a4854f0d5a2f5c27a860c8d5b032c057460d821a213c5eb454f8196153a296c7f107990d7e2a3813b027a049c144842b169a2f4c29680c31a2e407c43886bd0106003c04286a90dc21de461a809d1b32012c06783d503b2020471a83930ebe0d7c389841d115e06f46d845478276094c41e8b7f196a0f4c04e86ad0e6e18d465c83a309ea1022296c7c50c990b762968d7b018e0b74144842b0c1a205c2ef8cb7022a151c27680f31c7e392435291010daa3464652814507da30da40bc4f91c9518366bd860d0bbe0acc65b460d9af60acc65e454f815e2e42296c2dd0c6a004a23cc1d9054d0b762a7801305ba050c14f8313087e1074222906104a60a2421582ef05e222dc3068e990a5a177c6b28ccf18ca11e46b4452d91e62394296460d818e205c2ef81cb0c1a04542a380f30d7a344c71d90ed1b2922de02883a9010249bc06c460d96fa32c43068c4d006613dc1d380451e35205e48282b30a59153e21f8417116e004a296c8f3196a31a46298cb918ea18341d18905008a00dc0e18f1a85bb04fc044843f0836107447b82dd0bbe10fc20b8445220a153c0098289085622dc48088170a5a151c6678d3511fa35a22a3c0350396031c08a89328a5b14b471d42dd91e610fc20b8445220a004c144842b116e0b742a382b3120b13e427b8e448a8f32d427c8546916f048c1748106863b0c7441e8b7d1962313445b8caa902f0acc40b490198f232c46268cab11fb11342a089a4902f333c6b28e991ad2037422686b88a8f32d46298cb918f632bc1d181bd089a205c2a348f7809e22ba479c0c7019635b2475c0f30532046468e48e785de020207ec0dd01f923966968cd5173e070c80a871291c304548ed80f2918b05ec3f748bf86a6110a45bc0330a8f01142a348b5810a21c2458c14d028a347a457c805006205c415346ef829a0514628460d821e0474627431d874e0e6c65642dd9d1635cc6b38399097d06768d5809f0fdd004e0ce813d0026177c16e863f033a04a415182a90c2a1d7c18e80bd018630845d7804b032243ca18ec2dd0026177c0e5819d02762ebc151827520ca3224144842b0c1a33b40868871203602143778c2104ae088c84c419d8026177c16e8c89006a37c40ce81cb04a60a2421585dd1a8e3d8408a80f30d7a1a9436a88ad1bd622bc18e868b02be228c6769113028e378c3398874915f03e415148ad809227da44ec0bd01862daa159c11501e63aa4519419d85ba004c2ef8df1113a067430a82b2913b004c2ef82dd1912139c144842b1a8e3d84431c11513e9001608c83a701e6218435e80050e851f8e5c08b9b05c70e8438942dd88560b7414480130396228216ec2dd0026177c12982e30fc620f2171c863027a218c16e80130396177c14482a320ca09d43f18b7d0c1a313408882e30e061c1c78986f3012e095c042822321322f92431c2dd0026177c632483f848641aa3f1c13b18c90b7614480130396046c215889d05ba1f141448013018e3e6c3f1831d0236177c2ee886302be228c6268149028a051c64f8cb70d1619cc327902117ce022c41f48a38c7e22563f890f48fc7031c44a42dd8236004c0e5828908560b7444e87e290c7046c0e588628fc7177c3f182a304ea031c7cd8289196e1cd427688fd19651f8e15180c70396011413a811b02ba03e46558c9f0736051c15787e31ddd225614484e70e690b7608d801303960a24215889d05b91c06338917285bb004c2ef80c705121cd462682a30c2a10fc88084ed1965004e00982dd1a92031c2158c8b022a0a2438042dd85ba04440e48013051210ac45681110392)) (q (ReplayFast.packedGroup 6 0x454c5b845bf8b7e322c0e38c6c8b7f07140e68c7487ff0ffc1d28be918a628945bf42dd97be2dd4021803315aa454a105c0590cd62f7461f8b730dbe317205ec0050bba081c105833b037207448e780bd08f20b741d280b118e90b7618c805905ba0a5c620828d18910a5e02284f9052e27fa23cc76118ba0a3462b40bd88d602f216ec2dd17c6322c63684f902c2010c33386d888d713e449440bd80b230fc62e8c6918ae31644458111074a199c38382de80b302fc0648bdc80ab124431a848f0c6210ac2ee84d700b202f40a187ad08d6081402a8405074a16fc1488bb119de11e461145bf9746305c66e8479828a1ef202ac47900aa16fc3268cef038e3362326d01f0d7a193461186671829193635286d50c57051427c81608b7f07140e682db19ba200460b4479806a1c4c23c829117e62e1c8a9804315a911e6389803517062fbc1e980430f861a62235c7ad08d6407c35e86a908f222b45cc9153180911e66089153173d11ae3d6846b17d902f621580d5040e082c05e8479067606e42ca83a50162361c1478d8a8677081c06a87c50c9e3afc04081ff041e029c82485d90ae6166c43c833b0832024a2cac4f921fd11e60c884790e260e940588d2c88f332fc662828d198d02f605f90f901920a3c60340598c6a19fc248848f0902122c31880590f5a02f427c864c817b1eb421584d701e61af4354859508f21cd42df840122a202f22dfc005125111e61ff83a522a22e7a02cc42b09ae03cc35e8035000a035402c84790a8713e412987db0fb2251c4a080810b4206e40e88eed08de473c1d289450b7e18ac2a1447989ae001421581910e6a101449441918372064423c40598856016445090f89087350c60f814519d520060a290ce8fef0ec437a90548e6b1c4c39a804317d91cd601a90c68e2b021487d45598192156226bc117022a0434662447990fe21f21afcaf315e2185a18ec39d06b903e66408dd31b9236dc07c8ce88553046c07986bd0d520aa404b8085186a30c45fb81cd09ad0aa65e98bc901f22e3a12bc04b1085067605b87ad0096020202bcc8119062ddc63e805718fd0646027808081f3073417140bd973e07345cc4057823607341d080988027319474b8c5d187e2dcc6348c6102222272002c31b000a10fc30a82a70316015c05e80130c71015e025808b0fdd004e02b80bd1f660014222843f08360c6c30a835f0546049c07c850102d2004c1fa40f99dfe47641b9807902d500162458057025200140c880f9190a06745d6816b019e2254400419d8276015a07cc0f900ad064602b8129017a3ecc18d8f93000a0a2421585dd0d1618d418e87f1091e3f6c15182a9079a18540c8844301f2476437a837323fa008c0d98081110a02dc06787150fed03e60948efe80af02f47d9831b0286015c04f80a7063610fc222841b083a23dc1b9806b0339015e02b804b0636050c04f80a3014e02f47d98005051210ac18e80f9115e062c10387ef190a110c3af80350dea15bc085812b01e61cd435e80591a8637542378dd081f30c6c05e8005051210ac0c8835f109e03e46a18dd51b0637446428ddb022a032412b40578636050c05180a7017a3ecc002828908560c7445588af040e11e402b8735817a00141448d431baa376c6de84f90e6922be15382a90c2a04ac43cc4430ebe21e2455c2890322213c02b82a8863b028c053831b0c6a123c24882a3055218540c8831c90f345dc04048178e560f4c20442df85620b7a3d2c7a51c960e6c71f47a5874a0e5c7204715915622bc01988170d7a1aa438a887907961bd48a98db7022e1e9238acc1b183a1c545f848af8172031460d48018856200435386bb203e33aa455cc8111562f82456c3a5039a1c4a455c3d310f1228e31a88a2913b073404c48798066010c8a886a70d76205c6228c81190631f40888878909f075c0ee82a8902f407c079811719c11fde3fb8b769003307c8a98dd48fef2da45d58ba9170a02fc38a47b58f6a03040648ba88f6b2e5c0628d3e8f5b1eb43fb87b48de31bc460547f7818a02fc5b347b5973a02e460547ad8182032405d8b6e8f4b374c4568dce8ef3108c1fb47379a7e35046618715874a1c4a235c043006a2e0466a8cc522a6045c23546f18fd6355a36fcc6922a60e940228111039a2b52356c4f91899193621588628c1b30dc0a28d188b2b00d46028c0b17da304408b8045053207341d28f9c8633046c0878c4680af11e46ea8d43190a015c27c91011f160c64470456f809603340404559817630da23ccff51806306a1b7cc8109f2316a1afc4790545095e07987ad0d7902f6002842b0bba1fc418d859502860f341af8637076618c42488fb505520a8c0ed86150ade02f41ad8081016e033c6428ceb175a21c40428c1e817b0c6c0328257017a09aa1afc31b0b2a050c21f84450ab218541d8836f0f4a0a8c7b4835f0c661fdc06b80bd2071165618d80a70146156431b83b309223ed415482a303b618540408443004641da2acc43f088a185420d90fd054d154611089be82cf059c0b480808a9f45cc01840579a86015c296c4f91ba9015e60f8d43190a33ac05d814511c100162ee8253000a015c0f0863706bf0c6c21f84450c2a106c20e83b1054e3f0487e856f014e3b8c2dd858f0aa22002187c9b5094e264a110c22104ab12d425489888443) (ReplayFast.packedGroup 6 0x329c02283a100723bbc09f8083243a3d9486b40b1885602c46db80c71bce33b46f783a103961c4a058c42b027e02c202cc02d0c6a351c01680070c6a18c46328e9d085606c2016c013000e18d42458631000a10ac016819d036e032426b80590bbe33bc6f4804501ba0e7434f81c30313221482c8d8680b310ac0f3402d805a032408d8059031207242ef8ca918a600e41ce8045112627fa0c4c19119050166215813f00b100b60168c5b0bbe31a2016c02d1d3a10ac09f82dd1141004e003867f0c6a122c318864f08560d5c03e9027002606246db8d4719da32247b0810f203e444c35288750daa19cc0af81471bc50626215819d019206dc26b81e70bbe062467741e78192338406e84f92226439c43a81470ce636ca0dbcc7d0bbe322a0cecd390bbe3522009c35700fa193c215801302ea06740db811b0422022481080b11902313465a81c9018e01140f384ed196619cc64f8147055e44820f3c827104227fc018839b069a32aa058c11b0162072406388a1051e33dc80f91130d7e383c384867305c20abc6fc40b19ba636fc0e680b0836f3a7463281b1827e02c46a6419d82ea0d5c03e864f085600b4064811b0422022481080590322320c629889310420724022882713fe00c41b185468323046c06485df074a07341b78825104227fa02cc11b019201640c8828f09f2218a0c8c0c919fa062627c896480b303242ef83a5039a1c4c0588ce2805b00142158e9d0422029c02c802d18b5016606585df0a8e12fa016cd3b0e6e0a3c0db4013800a10ac009802d1afe31cc0e488a1051e04fc6c4402d885604fc05e8c93051a029c0164013800a10ac09f8013019201640c48d8118ea362c0e480b1851e228202cc1c500b202c445088931251016606485df074a02f4622836f008a2102009c0131d3a10ac02c85df18d202c445040598856316c14880590e6d06262ef83a5039a31ac3898cd6817b07140d840139a46177c6964007800a177400980bd0312001c0c88631031218d4215819d19da32246f78de71b0a18bc5d7419d891e0624240864f08560d5c03e8143209207f410681e71bd633b46448def1b0a2ebc1cd81c720850646318848f0922062431a848101aa01540ce80d500aa110c30a8089067601a40c8419da39e441409f8c891bba37bc6f58da31b0a0a4c2a0892c8313081c1028142830f046c0c4402d924224c425a8928800f02f408d80130922123c24086310856061c016844318e2106c003818999b631cc5d08d911b32011406e80c10742073434f4007838a046c21581891a1a313468b8b8f07420f5414880c1000e27aa0c4c1c5023601140c481d104ae067414b8b7d194e0f544f583a119690a5e14882a8831345540c48cb517a638d471e80dd07aa21720c4c189106e31e465582b124bd06260e2829122fa1af437081891fde149c6d741b185222282016c7c50c9e061c0a18635091e18c40029027060641240fe820d1ff2193c8848373005a166c01781d1036100b6327910906e6166c016867105a9061e248848f0c62177406a805501120cec0348187088618540c8c7ef03d605ea0c3c6312092123c3e2864f014e44240ff820f207502f600280130322050c10282970c6202f40c342978c6a351a0c3c7c50cfe124431a848f090218c42158187088614e430a841b052e015405b8c651d2e1c4c6674297a39e0b4c8aa82de830f0c2c24784810c9e10ac813826d060641240fe820d18ca35b46958b9d03ce333c8fe818683cf1bd41a68e8e830f0a4480f81870d7a167c29285550dc2252c4ba81e705f90646248848f0c62193c06a820700aa473c247849101aa01543188635032212042158297088614e430a82d30846351c16fc2df19aa30fc65f8ccb1982333429382910a82252216fc3ff1a560b7c6348c5918c6149c158854112c10b7e0888291203e1af435f87210e120b7c69b8d330a4e1e521ffcc611ac634a46988d5f05220ac42a0891a852f44146b28ccf18ca351c6b68d2b1a6a0e6c80f871305220ac481586be841701240238cde836f101c201893682df1b740c240bd838a07346964055809e074404040138cfe124431a848f0902122c318800500aa095c0dc81d703a2473c05e8013041605bc09f8319019206dc3568c41188600dc02389fe836f03240228297008a032427c81b6852f2dd427c803313fd05be7f8816e84170e741d2839719524414657416f86320324235816f188e31b427c8045036f00dc4ff416f863203240b78297188105be01b828d189206dc0228abe802710ac61f8c5d18d2315c62c85bf008a044401b82b102de082c41b801321de4414631420b98ae00dc62e847900b240a205ec25703a2075c0dc80050856135c05e80c904163fc41ff8405073a0e941cb85431b2644146cb45438522206c677814722310ffe06485948417032401a80d101e6150c35e40bd885616fc10580bd07fe03143898cc5052232fa1ffcfe5172502f626b803501e61afc352870907fe031405e43ff97022e6416f8b948417135c09f83ff041516fe74b83a5072e44146b343ff8f760b7614782911a4d082e01a842b01e61a9402c80bd8e2612fc5038cc080b30014203892880ab124431a848f091618c402a8059017a050c102820b06320ffc2df82dd006e18ac5ed8b6507a601144f5462b80861a7436b86a70c56))))) (q (q (q (ReplayFast.packedGroup 6 0x1c09f865f067503e6003863b1e8201c409f808908d6193c3e290210b1601a409c800503621e2c221911501f101a6327863b060a0ce41838617000a3d3c03481d903a6231207cd04d050d01c629b858b01f216c424e807b00d6001c327801700e218ea2d8c58b0602001c07c8e6900f619d4327859f8c76024c095882307ee3fc49378571204116563068d6e81f303e429bc46b028503e6003858b08d6193c18087c52042138431d84911e8219d49378093049a04e41fb802722aa49cc75580f905821d8a23ccc3717aa021423c446b8b1609ac003813d02523bfc2b886750c9e3d04002863b23fe44a403b85371e9e106c24e8fd705824554235458b800e487a2c2c99d0952265a2b9c3b9230d151e2dd821c8a87177c7174539837e36a229bc63b222a3d3a293c52510be129c44c452590a222a4257888c8a431d644ce8993095626d226bcc85086a37320dbd007183d06260db818911be12a446d44bf81a2178a23ccd19196e21c45ea40f981b203e43f3863a8443088416e446b81260fda203c4b3094a26d2201c4ad11a10ffe1f2904107720ebc2de834d07e50ff61e98b88840716cc29b91dd04060f5a16fc8b105be2ff20d9c287036607c412543bfa566277a014c3e500520efc7cb43df89f247a20b1c04502c503e60ea824301b1001e07c80a7000d0f0640282a2800f1a0c003867f06770cec4c585b113090cee19d89bf06df12dc4cc433b896212d44ce406b80d6019c24b40f98d06001c07c426b9cd247fa07cce6901f247fc0a140f9827e1a0c07c8589067619f428e851f24e6001c2c885dd1cd201ec18d879904d608ec7334363802e0fba19dc00709fa01ec33980f91f264acc2c485910b2616042ee831b0f3215cc1ef851f09fa148440183ee85bf052461d40f98d0604fc07c429d875e0d448a740f98c9e001c03d863106de0d8c2ec81e91f860f0419d8c33053a03e410691d3238503e62ec867d1f860cf431882df245a0fe493c8243063603e21e0c5d90c9e16ec74191c286c70dbc32780071cd218c41b185d707723db410083fd209229a41f243638bba001c03d8e6904d60dbc32790210c62175c19d8f6d18660fe484f836286e746bc126429d8426080414e84a123850dbe337864f20420dbc2dd917309c23b1c09c436f800e19fc27083ee86c70b7c1aa829c817b083473f402d805a02f46be81c71b750a7614e80b086770ebc8fd837120920d3c100431983be095a10fd0b70d65083e2c08593043d07fe0ff820f0b350c0e2c28faa855315fc912401f8fde007a008c011055108061008f9e812316ec1f040078902001a00fd09b0061007600f801d0271001e00381290a06449c00381290a0618c4181864f000a1f14247816b1dfe01dc03280d3042e4084048819122621fb40b9821c8123085c81386ab02ea16d41b3803101220872181c13d000d0406080898b131212a44c94101820212d425389b485c724ec49a84a9126d040608089be842b08548a642df8b0a478216ec993080226fa003c6311146001a0f3c02703cd0b5601a803900662dea058d1310d5602c2105c2bd0c2e164c10542c7828e051461542a989ae30fc0888c5c852f0e4493c402d817a00b2126c029238908460bc82c7050d082e126876e840b0e5c37441fd828e33b20dbc8dd036e23b20f3c02b027106de25788f48363107420c921c8313129c25a88f0830f147c59b40f98c9e473c429409997ee1fac68140598bae0fe41fa83c10721015e022820a804301441fa40138522162a003c01300420f940034011822a0c62003c0050c6218d4003802100ae02f400980590022026205ec1cb038607240c440118cfe18d4240848b0c62004402f80f9073a0e841ca848f090200142158def1c7a061c03b81911b3202f465a4191a26200bc0b89154830f0144248848f0856020468b8cb5203e02f435f81870e12073c17082b11b6103e60fe81b700be10ac2a38191203e1afc35287090daa0b8465282af029238743398e32802303e40d881e7002233bc2ef8cec802300441ea880c802310ac08d801083cf2e3c2ef8b90836310ac0878045007200440d88baf0bbe2ec207cc0f903ce07f668885df1a19079e01981b1036f379c2ef8de88363043c0228eef13fe3acc07b8987096a26a20c8cca70bbe32a207cc42b171a1c4c5bd4099804218c474b86310c6a004c010805700b2001c74e809901f2064466a85df199d064674e8191022206760ce8d46832310ac022801180721a7435383d5221600447ba40f988562e7c3f18b728133358c2ef8d6080b3031c06580c31739015e0108013000e18d4318800508561ed402b8c7d1b6a33846dd84d7203e0e8402286bd0e26199c0418d7c80af001c00987b5004218d43188005085600b40c8811b01f2016402b871301322e120c8cc5b1a7a330c1718d40805b020c01640998e26026467340218026001c31a848f0c62193c0028357087601f40a1902706064084010814306060d5c03e81b10402084c32781908363050c181904906e600a4924813880430d5c03e864f1e6e0d8c2dd81b102ea443c757802105aa1c0401841b18b76410410d41918bae15ec5ff859a8163148430b4083a0b2221202cc39d074a372a016c1c5039a3602009c0070c6a18c4009802d00b202c418c8c891902031c0e484430c2a107420c8c4d196a) (q (ReplayFast.packedGroup 6 0x1fb63f7843e8f331e6444047eb8ca607b42f6859a817b17a405e47e39c2e13d470947db9866441a1f8d2510772317c28f424184820fc2113c2271b8e36841178c1e8a73073429c47d9890218fa0bbc17723ed1f5620b846c823f047c08b8c948f970374443440d8bbe10323e1c3a308123c643e1455d8aba39723e1c3a308f51ef670a844d19f501d603b80748f770464624432b8256125a134c32b04d2491a2b3c5671ee11126224844f19f10db62b3836d1865126e20a849a84cb47b4881838d04c91ed63f78fd28f63031485c45d18a2a17422b1c275054903e681a80f8834f069c2b1854c8f5b470441747a78ff218e234ace091c0e112c67a42ff84e20bfa2cac695035f39642ca417982f206ba00ec01d1c210c7e18f8dc68f4b49cc62f88be8f3306fc0e48da0855b184c30882ac878326a44b6830d1249093668d824d07811e5638f81e916a515a61ba85691f09021e04390d7035200c23c4c78910ee1e24258885e8f1f222416843f387e6463c1fa4789896612d44224777865a25a2116c22d06891dc615491808edf161c2c785f48ed7048c89147639186235c18688c68ec31bbc5f34759985a341c0a28d5a8e6f38542188c9680a7014c217843119210bf630e827105f90f661ec8e1e8e6b183c168415f821e057a356c0dd249916561958e7287c716ec1818ee307c607bc0f5886c89d313a43564327864e1652389c5db0e3d006e00d927c8b2b25547d788f8864f255419387128b1716542c547018e0213d427b8d568e270ccc46444e989d213b46ac47098c36186430e893e8e0f021484047019c4613e46ac46e98fa20fba359c9b913320d644c5449b8b8248a424d464b8c961dda12ad24f04a91ab66ad84f71c5111ae4cf84b11329095612a81350d661ab434589a312e227044df89bd11a6189c2e0846b125227044698971065a268c7e5895306861b8676e8d0a8d671ab434586b28d5706342e4467f85e2239a33ac6ab0cfd154633a85508dbf07ac01846bf83963bb2356c2550d5a12747fc843f06751ace7238d7509ea35ba356c2550d5a1a3c19d467f8cfe1f546b846b18ca21e3a356c3bd0b5e3dfa355c4e909da13ac6b4467f89ee13e4721467589d2353a2a8cd5109ee385212ac5511f4209522a8cfa10aa118ae4df8971061a24a22c2cc0f02a2334a2a7c54f096612d44ed454f93de12c4504451f8b9a18ac5ad430f80fa0f541e78a5084ab095418741e783ce0934070854e814316b4050851e880f101c2c2466b876617e21d0c07d07420e5459f464d90d2227c1ac88508c5f28ac1ac89e88c57093c1fb42699d76459a010c04b004109960d5803084c7098c132808084cf099c13480808c1b0cb44bc45e38aca3d722e8c6470c4a3dbc77b45bf96b618c42dec5ad243116c62e18f0a8b3f12b44d6459592ee0cac487458b930223e41948916897f08c410f423d95862702118c04b097d08b6118823d0b35089e6d68227045a3062198c33106470c8c45344f389e6234a234c46906c515a62d990248abf02ec3b8443b8b821742081c615020502be06280ae853b10ec14e4559864e2982115c1c50f4d087e10f822a81fb043407e45558b9a3cea0c4c5690311150e05c876a8a6f0c6c403451f8c2a1ff223cc0cb0d6111ae30e87b083fb07f46f142f9865a0be222cc335065a20721ffcff907dd0c7e2a18e26813b04fc72d8481013a0c7c1f7409d9cb60f94820809d206a12041df848707fe16f422b8fbb0499096612c817f065225ea17cc83305f1108e1d7915a81070fd41158458805b020c01643ffa04a40d42c183fe87af13e4544430780a200c43f7834d08850b7e1ab807d048a09041eb42218dea157c62f42118a3e14742c8858924e906d67128e2b1b8906ce0d98bcb079e2f420d9c3d307aa38ca048c09110a906c64d785551361064e4c68555131d06260c9904881f30f9462f8f3a81b30b7c6bb40c3818603146ea401d9c060f445dd4007803a001c729409187a60f3c5cd4071a3aa354a034cceb028e371a00ec4db0039007e3d2855913fd007600e80690bba0ecc00f8497215a001c90f84e10cea193c8108089076604e476883050122435c30b842306aa0fda00fc4e10c9e1f148108007003a04fc32f813b0112440409c80a701463b447b682210b2a062200ec4e100d2193c1d9801d10ae001c90f85d7003e0ecc1f2904100e209342de40918c9e408476883050672185c84e8428803f001c00e8e8707dd0076270801f028601a432787c52042162c038867509220ecc93780f92386158c00e820d01b101c61808142803f007c1dc8090803f01a400f85630aba193c2c587c5204219d42ee800500e212743c58135088608443fb407180d20ecc248801f0ac64a3404080cf016e1f2c88080070856088423c401f8c9e162c3e2902109223bfc33a8007003e3b443c4912923fe01dc00280f903661e2a00fc0690c9e162c3e290210cea177484c807101f247fc03b8065003e4a9a07cc24d238649cc3f6401f860a0ce409881b5002a007a038c64f0f8a40842ee878b060a47fc19f8065254e04cc13f801e80d313840348e6900f603e41dc8071000e487c2eb864f0c76167c0958ed11046435c1fb4069800e18ec07c8071011211ac32787c52042162c33a813f00d204e40d880050f16110c88a828724960f5a07cc07101f2) (ReplayFast.packedGroup 6 0x304284843112522664830824c818304fc5d680c10862218a147cc851b7a03846eb8dd909e205741478dc1060249bc284843120c226621cac0951bae13dc04a8dd7072a119c6e88c85006a0cdc1cc80490bc627fc04a8395088e32146eb843107f50e5657986de812b440404a43378192375204ac78b1b8e1ebc0928dd9029a307c0708ebd1fba415c1668337175a030404a4337a1ae396c19b926e812b32143cc8dd91b7a2eb401a8dd10092178c276816513fe1b5404a839b072a360c6ed917b1b991ebe3c58f8b1b8d1e2e0a791011bb1178e08a8c848ae347442b845a986d20f92011c5a90aca14d42f386891eb6178c8e68f45004620e43fc47898d1214123bbc4850d1248e22f3c78b0eee15ac2b686890f12143a0ffc5e703fd1e2e90487770ada4a4c05287f88f134a4c0b347778d123ba23b5c62f0c7d17662ec86788ec310c423b454b9cde05c475b854a87fb0ff467b46e981c63cba36fcf510ba91b2e06e843501d91ace07181088cbb04d44c445978eee232a132d1ed00a2099201dc4c9065a0c3401d82f70f1a1e6c72844db882e0d2a156c65d055a23e207cc4db20f603e22c3c587204a3bcc0528a690b2d07be0f786de8d63044c06e878508624042326c64d10cd1a5e1d9928b2459198684f83f50ba649ca32dc4d11a0d19363268661136d0ab632d82ac8d2b133c330c4d11341197632d88e909a2132c477465b899e1344508464d899e13344d54617861a249a224c3351211090634a84490f79005e00b824087e3005c1f840bd802e02f2309c0170fd5184600b87b48593005c164422d802e08b2305c0170ed5181e00b92648a3f005c28f41ff802e07fa2fbc0170d6117d600b907283cf005c0f34203802e080a10ac0170429080600b82008bab005c891408f802e023a2e2c01710b10eee00b83ba88c7005c2314233802e08ca2dcc0171dcd07ee00b81fa8b37005c3d7424f802e093a046c0170119164e00b92988b23005c3034589802e462a2c0c017238515c600b8ec68a9f005c8b94543802e3a0a293c0171f8d149600b91d28a3b005c740451b802e468a288c0170b8913f600b8f8e897f005c88844a5802e408211fc017047d0a6e00b829a8937005c88a4469802e3a3a22cc01720e9103600b8fd281c7005c07143db802e416a1dfc017204d0e8600b878a86c7005c74f435f802e166a1a5c0170c2d0c3e197895885fb0d2c1c042ad944e133450d42a58666425214fc5a90be909a630e8619127108c647b91aa844b1d84633421f843e30340a6814917f1087e61c8d70842312dc4c8420f8cc61162105c3c323c9081e199895683a70ccc48141a7929e2424334898e832f0e9420641418996126a078c30d05f903be2e38268810f012c04340b188363e8a03ec5d5034d01ae021854280b7074c105404f8392065a020c1c501dd007e292852713fa12d44264017803e083c00b401f8c2201f41ab843d003e005c2c089df00d60104330401f809e005c1128051009a007c03e83570c16140415689df00b501ae03e851b01e1013e03e835713be005c308843d009e21141e78b4e80b71444406401780d6005c03e835713be016c2c08661020101ae00f806b09fe1214108406b80b6005c2c0807d06ae277c330860b055a148202dc13d003d010630582ad00820c3c4c2804f903601f2020c141003f01ac058801f07b6081c318821f009e08c402883a100fa00e4020804d00b61ff434c86a521c20144027804d0c26146c28e8b5d054a29c43e487dd0fbe1b2c45c8afd16361d4c53e4231846207340e08ad684632bf40df8ae4843f01ac10f85810cc21f1400b86e8843f0f6c103848508d1081e10383db041f012c10f420780d6081c03e835713be160432e87c506c5081e058801f0c760f6c1d989f1092a099a00fc06b0162184c00f82a7040e050a00fc07d06ae277c00f40f18f12193200fc0b100d63ffc10783db0c6a160405880d50f8a01ac32e833b07b618dc31a80b103ba04ac41186971ffe01f401c84e7092608c42dc805515d22af4252801e81631f443e283db016203c403585810cc20cea078c5910c22122c34384fd0cb502c603585810cba16242fb80b10ae21f141af806b0b1216042fb80b10ae21f140a188210c7603c40ec80a30ff503c62c08593043102c603583db00fa184c28d863705460a7c53880f1125501ae1ed87c5077e1f141ed862f016201ac7c98362816302c41ed862f08d313f410840b18f8a0f6c31780b108d1129608a810f14d502c61ed80b1092a124c25f446980d611a2058c0b107b601f41ab89df0c5e146c3e2806b027e0c3c3598985002e12944c4435f8a9e0d7c50140b187b6122c03e83570b221844058868709fa277c32dc4a30a4102c632d863b01622b42410c07d0a3621cc42d83591165196e2c485810bee196c1ed848b2162005c03e835713be148240ec09502c918be242809c86bf01f428d862e853f162428d85810a3a2d740ed85f7253903c621586110c260d7c5408b01256e03c2058c07d06ae1844305851b03b20a7c05843db956e0f6a40dc42f086a29ea1edc3db145a01f41ab89df0a361aca406c07d0a36212443283591105082e160820a900f10bc79843db80fa0d5c2c8858107b6184452d850f0d0e141c400c4d50a41086e14f821a8ffb1ff4554811115091ff6087811b1515))) (q (ReplayFast.packedGroup 6 0x7c3df448d803e27ca188c01f062104de00f813688ff007c89e435b803e0d6a227c01f10550f2600f83c887f7007c40c4195803e06521f4c01f09190f9e00f88148503007c14043e3803e16621e8c01f102507e600f81f8878b007c40543c1803e14da1cac01f0ed90e3e00f880286b3007c2fe4329803e3bc2191c01f0ffd0ae600f87f88103007c3f94067803e1dea032c01f0789014600f87ee8063007c018404d803e0202025c149181100866d582b11bc1007e00f804b1d0e20ec19180208097007c4138e87107612a43e0881e803f0ca415c8051009615d4010866f009a0ca432a9291003d01367c983590652008445d88a9071e19cc33783950f72019c032804b009a05ac04c439580a2012c200928f10bd0e3e194868a86b30ca4028804b0d0a22a4949885f094e22641e1924286530084343883b0647135440f84af1ff2203a180d2171c310b762bd89b2836f0ee40db42c7900a0d2a107c38f1ef506de2dd835e8037006c31581ad041e006c31581b7068a07a416385f713990b1e10782c7003618ac0db83450642494c3b186510b820f0c72a8e5b0e26103c49883c1138a1d34313864b0f39006e7ca8e5b041e006c2bd84e1133a139c18089cd05ba0f0419184c70ec50c8e0038f7707810c0610782c70ca224c4138876307863fe428d899312220ca47398ebb0f460c04258899c86030b1c194857b1cb6494c1e080f98b8e1d3200dc20f058e3e54273865124a60f0c00d82dd139a03e428d827112221d8c26485950c4e18941e085b71391006e1079253058e19441e187630c1a132400d80f90a3609c41a289111c4a13741e086270b29006e10792530ec618341e184e70ca21a2c713834503d214942ce89cd09ce1a2c92987630c1a1324713801b06860d142a98713206222f44e242c792f2083e1078f9510610936259896a841f083c25a862a841f03e41868e6b096e25aa0dbc20f13a21d8c3068651078613547358ff91cb6176c389899d13260f043d681b71389083e07c876312f2494c13889111cb60f0431384d10b2906de1ac84d11c4103e67fc80f9124624c425b883081f324c40d18927083239543158f9501f1068e4988ff9095e20c20aec3d10f61054608d80c70be1026637882c701310446107832281d7120400340c189be001a04ac48f088a18e44f9863c80d301a46a1824d19d602540758dd902a6307c0678c850182044421891ff1bad04460348d43049a33ac04a80eb1bb2054c60f8c8501ba03040aa8dc70f6e36f484c82431b420ac40888799044604ec5d680ed0d6e1b0436186a30e2e03f40d18447089e131c266853d1ba212e462f853a81d706dc0ae8dd100d2350c1268ceb018232146ea839701d6307c8948dd7089a10c427a86b881d705746e880691a8609346758c8502762eb46ea83d30fd2373409e8dc1021a06dc04a80c115e6054411491531b8e10c43538dd70d7647fc3ab80eb21ba0a246de849b00e906de03483011a8505760348d43060201a46a1815d07da307c64281b70862375c22e83e6836f01a46a1824d19d604341f1409580d2350c1268ceb036e375c0898301190a02546ec8395089a3744218813b07da2eb460f83e3845237521cacc8500d2350c0db8dd7049a1ac46754095990a06dc6eb80691a86093404a41b787c601a46a180c1036e0e521f3c0691a860304215889709ad06de6ea80691a860f8c0608e7107a601a46a180cf036d0f8e6de83e31b8201a46a1824d19d6030464287530d7a1aa46ea80af175a034c8ff43e380d204f46a14395975a034c738406980d2030429688d28603093467580dd19090a4e0908ebc849b013407083cd027604f472d824c851f085c15483030f290936060865f07fe0f8c08040f9896a20c2060c0c119d603e46eb824d2202142a126c0f91bae13fc0608ceb049a118433283f4849b03041e68cea81f311cc28784730a0a030467584d90799030e77586d6818303046428dd50186307c180810d01ba0a3a061c3011baa139c09d8bad0186321408680dd01f237441cb822187a610248f880ec81f3033c64280dd021a04ec5d6824d06020a4c6e6804507da0f9c6ec83951cd603e40618dd50a0a11fc094882301da06e411086bd1dda0e946ed40f988fe03e432643958526373419bc3a907ba44ba180c2931b9a10ac64284311bae13fc1d78301027642642ed915b07720f740fb4301852637342158c850862375c27f8301088e4572180cc850862375c27f8dd9183e054c6ea87850d8a3c4c8a9815c852732146ea84e7027600045d6428f82ba08a6809915282bb04ec5d640c18a1e350c08780691baa142c1eb86d30daa1b0c78986a50182307c8a98bad027e32146e080dd0532436c86e828905260aac6de8d830256211a060c0c100d2043c1eb86d90e56032427384d5081232147c9822922310256675844b0d6101a60ae8095108633ac0a48dd91baa030419b85e30a5a01a40b28bad102e1b620ddc2c1107d01a604a8ceb029237640ae884300d22bcc4ee90d707d2090c6d0828f037608546c1428f812a33ac0ae884315e6321406e81491bb20fa486b89dd049a37540608337008a178c92690b9085610c426b83cb1bae0ebc38f8378849b00d464240c1872e0fb46e84095812a0e546ec814d029e307c6e3815d011603848af8c851bae3764278804d051e) (q (ReplayFast.packedGroup 6 0x882031c0bf001a2a3402285190a2e02b2019cb0f0746003454680c909f629cc0198b17089605247914033806a00cc218800d22322a32019c00d151a05140198a5f0e5e018c1f68b0a80c7145c28a844d0701011e0238b0e80832bd40208ac4808f29cc02385170a2610d418e4055963207343ba404794e61c94360800d151a01743654033801a2a34022805d028a051c52f8b051fe22bac0638063039206f40e581c315ea2b6458c8ac502e20b041218f7880270374539400d801a0a4c555800d002643ac5894013806600345398013160e01741cf8433010e1b943a08477088e3b72019c00d14e6004c583851500662c4c1cf84f10866021c58b871b0e4a1c9c360919f01b63b74128844705fa2c2a019c00d146a1ba2009c00d14e600d40098aeb161e032c02e82931ed643ac76e8aab15ea2c4c22384fb03920e8c01987470e8a1b8c3a8846f1dda010407f8b0b008e2b1458c8ad902e244ea01cc03514e500ce02e8760802700e40098033088e2aac5878b1309f60e8c0648b13155601745398043940a1d82019c00d1db9004e01c8aab00262bd4587800d146a04941d780331632077c18c832914be0354524804301c60412021c517088e117c2308b1716161c5435a912a80670494064800d00ba146428b81cd074a015456281d7009a095c06a8a5f1492010c0199045010a05cc34680db020901560e6800d006e05cc7d4403980262bd4006803916260ebc1ad808103a22c6429c81d7158a3ea401b85150a2604540b98a650e5900e606b812100262bd4587805d0a3214541d1803900aa013456c81b903be075c0238b19158a03fc01b87670eaa1d4403186a30efa02fc0cf8a4914be088c86a40398746048400685170a2a0ec41d48b19161603fc3b387270702111c083401382463af4006c05d00262c4c01c8ad9001a048c1618b0501362c1c07281b9038206f458c8aeb0652035c06880d5161e2aac52f8a4909f6052c11780aa81cb004c58980e507462c3a072c2ab0a32145401c8ad90342144c00686ed0eaa1bac539803501362c1c091804700ba1a6c05b848d0ab62c6204dca7300262c4c1cf800d05862c1401c8ad90556146428a80870e461bac0d081a5037a088c1178aeb22fe297a006c03915b2004c58982ab0a32145457a81bf03421b9c3728a73001a2c1c1cf8086801b2bd401c8ad9037e0aac28c851503421b9c36e8a7300822b147e6801316261bb43aa80ff16321a94789805d076214cc8c2802f06ea43f421583cb014e03b4524800d0135010628c85130522061201cc039058a2bd4165801316260aac5398fcd00821c0c3b480e5160e03fc58c924104562b1207fc5150a2607341d3855a81cb004c92e8038808329cc2158af5146a144c35286dd00822b140b8834b00a2105c1e68089028500e61628af500262c4c155805d0a2a144c01c8b19039a0e9c2ad87550e160b82043c5170a2610cc1ae4039859628d41a582cb146a039411c808715d6045c1628af500262c4c155805d00920e6458780cb00722c1c1a89023158a00dc5398291214d03960438aeb022e004c589805d0a2e14542238465161601241cc83810e4e29cc01a9191161d021e07280ff161e07542328421161605bc05f80c514be021c52441d585960b32072c2cb146a0d2c1658a3501ca07540b7823996160eb429541d5946a2c3c06485c5155505be0098b130732012408b82c515ea017451a85190a2600e458383bb158a00dc5398699052205ba01cc01316260e64024805d0a2e144c01c80630e4a0d742198a72822f0b1457a8a35022e07140e480e5158a2bac0b883bb04722c1c0ea80131626017428b844722de2c3a0eac1fb07c60d52009ca35024a004c1c28ad9058a2bd47e68117039a07140e480e516322b1457583b303aa3abc0b883bb04be14c42ae8ecc870b004c0df81c115ea18dc58c4013a1ea0aac28c851500262b640d086ed0e5e145c2238461070a2c2a009c01315560f34165845b059b28d41a541d183a202020b9c4611616012402e811507364512009c2cd160a0b147e68af514e60aac23f8013160e43d422f8b17029e329436986d70e4e1c141158ac5022a05ca009c013086a29ca23fc0c9161d004e1628af51f9a0b2c5398a3500261bec092845b0ba905ce9208b1880270aac75780131589045e51a81bf15b20b2c1a541158a2e1454223846116160e6c1c0405f875e0d6c8c281db005e05cc23f854721f9017602e8aab022a29ca02ec05d0526017a02ec05d16260464539405d80ba017e546810d14e5017607082ab00be017428c85170a2a423c82b844716160e0439686eb03422b641628af5022e29ca2e8c8d311a212a446b45c79bfa33cc0a98c2688db268c26889c0847b194c39a823c87bf107c846846308d9000e0648002830303241ef400f808a071414888610532060435e800f0e850e762138030850b1074142834a82bb0e740ae429f8aca0a7a2ccc417059240f20f2c415099617420d7c1af03c915d60f58cd08a7b0cb43fa4219846a086229dc2590c86236229bc1a9068914b62a98264858f04942ea41e58b8e3fb2078c1e501e1007e00f82c6812b007c04a41ef803e07ba284c01f0fd9136600f87a689af007c30844cd803e19fa0f3c01f03cd098e00f82628143007c0504267803e099a25cc01f2371059e00f8166891f) (ReplayFast.packedGroup 6 0x33fc64d80dd021a03b4365842b1c0a0ebc00984ff1c2604ec5de91eb185242642ed84231e760ee41ee401380263864709800319fe005c6a9814909e5005e89480131c32384c001920b09d6234a009c0131c26000c67f8c9b01ba043400b8033213204ec6148229177900ce00b80131c26000c67f8c9b01ba043401a8d53006601c40a3917f1bfe01a41f680ed1c161af423781bd0392070c6d58de11b1a0b0483540339c26354c0648013000633fc64d80dd021a447a00bc01702762ef40018cff19360374086801301da1af43908e13018a04a402282291852033c1f68e0b072e21ac34f8e0503720ebc02640178026384c0018cff193603740868d530192005c038911e802f000c67f8c9b1aa6032411180dd021a0114076911f0d7a1a940a386f30daa37fc0b2823b048601a46d581bd249a101412d40139c26000c027801300e2005c0668142802f000c67f8d53028e37fc0388ff100d2052470c8c9b021a00d47b683ed0486382c6d581bd08de1b6427c8a328027013c00b87290025005e00191292415004e2158c9b086a38141d78857088e384c0018cff01ba043401a80331c160e5c00980fd110e1b2402f80168027384c21580331c160e5c64d84351c0a0ebc42b8457088e013c0018cff02762ef40098d8d00c6011a009c397075e000c67f8c9b021a00d4022801300d201546ff832f055e11e4021405585560ebc59080550c6e076414d8f4e80ab000c67f8c9b021a378400b808700d630a2027cc9b009e0ebc05f404f8856384c0018cff19360374086804f10ae111c07d86c900be01543e7405f800633fc64d810d006a0114033863700d2386c06583a50d7d0156144800319fe326c0868035008a3784788801300d2032c0e48eed22960e94702805f1c35013e2158e13000633fc64d810d1aa603241eb86d30d861e14223832b1bc2000c67f8c9b01ba44740af8f11009e1b4c36190db05560ac48358daa808701546f040218556000c67f86371cfa0082001c0db1936022c6a980ad1c2e047404d80c3008638640018c290602157c35790e68007010c70c808b0186026c05680030a1a266434780e124e204247eb882881b7022c063c0411aa5030e05580ad1c2d02fe21a8e04815710c464d4003815a000c90a80031c0a384c0218e190116354c0568e1709e204740648447079e271a001c0431c32022c6a980ad1c2e13c422380030796384c08e80c90f85000e0018e0b069a2c8437a80e3015607bc2da823e81770f4c5de40ab808602ac70c808b1aa602b470b84f10602234a001ce13088e02b470b83990116354c08e80431c3213c423d873f0e4e0e0c1be83490f5238143a2872b06f63a8459080c90006102c20485570796386c1d884db06e102b60458d530086386427680ab0116354c0218e191642234c0a783db1bfd02ae021808b0a15026e0458d53008613b470c408b8116385c64d81191c260e8c0218e1909de0f34223847b0e823c4c09d8665177a454c614408b879a1184705808b088e384c273813b0e322ef2045c2930086386404588d309d6384a045c3cd08b6010c70c8b210cca30a40ab82c91bfd01267848828808701246f08043079a44042238e17023e326c09d8bbd0cca30a405c84311c2e384c3f183d3138d012659084628087354c021910109ee385a021c0431e52012470583ed2202385c0458d530082190404d4049a202385c1cc8d530092010c0208f290137326c01a8d531c2e047404d921513fe005e6f081c5002d026e6a9811d0186059200bc0171b19010e22f8e1708ce382c6a9804109ee326c70b83991aa60474223804281170e8c709404f9bc2013c6ff83150d861b4c020815e809f088c08d804f1b560ac40df86c70dae057c06380bb1b823fc4614404f844608d40278068810f0aac158883f1b55005e6f08b21037e07240e68dab1b82005c70d408187da382a01bc081220200da040ce13074a015631b8e1a806f33fc64d83af00c6354c020805508ba382c223810d01ba011416c803702fa0ebc58f8b21001a0d8c31b826d1c36453c0e3866706921ab434887cb0d9210b421b872701f60e040a3853f0a820ad2031c17d00bb019c09d821680ab326c70983af0072354c0878045006e05f40208b21008e18dc70d829d038e199c0c0914f06961af40a382991bfe0a2424d8305030d011e64d817d1bc23c44817852880830324709403989fe215a019c3ab09fe117442b4017a48241941dd401383ae0202006c039001a00cc0a1400d80aa022c5878033155603240098b13008e2c1c0068a8d008a28d40668a730082051c0a480b5160a2c5c121823b05be005c1f68ad915d616d458581bd23f60e5c21586ac80832c3c0198aab008e2c1c27c8013162629cc0068a8d01ba032402e83d721ce1b5436c842b0dba1cac0438b0b069a44bc1e586db23c6018458c90230c6e010202ac03315562c3c0068a8d14be051453980dd00c60214524800d151a03740198aab14be051458780c9008e2c1c02e8a3509f20f5c87386d308561c9c36190c1088e0154585912f14d240348ae83eb0405021e5878033155601741eb86d30e4e015628b8515072e0dfa019c013162629cc01a8b0f001a2a34022805d0a2a144c09d8a49163a031431a863100aa2bd2009c00d151a004c5878033155629cc02e813b149203141d184f50862)))) (q (q (ReplayFast.packedGroup 6 0xe842c8842509421274305870d0212044c3c88345206201cc08b8393023644142838053041604ec7f891c9130a00741fe81b30f8e072c022811d1e36020441e411d9c1a0f4c5dc411b9f2618d406e81d900b21a2c328834b093a045c03c84a107e504661a5849d0a0d045e0b3850682271dcc460834322aa37ec64784310225016627086830ca218cc1e2870d02ea473c1a58591094201640a185d70429016673887b700f20162089cf9304820b5c4d589fb127a25f4404895c821b3e4c2708e550d1504260848cf9021a3252084c1130f7503760308f930232037434486810c6a046c08e801b0c6a1a0434485e90bda046c08e8ffd05da19440848117057e0a0408f83c7049d047e7fe928704b2098c12a8047870e011a08bc635022d0476206907d084a04da08dcffd0576045a08cc68901ba18cc17681190fc21dc208cc6890d0218d472d825481bb04d432884a50c6603742e7924481bb18cc06e85cd230103767c986810682006c31a83311bf637e408c87730ca23d9c2f485ed00ce048c1af8c8f1a9633cc1f180dd09f61aac8348b431bed046608d81eb0231046e32884a482331944143834b084a07ba08bc59104a90456174831b1f99043e7c989be81733e4c4da409784fe477a042c0850172097404b400f9a0e2fd40a68cc90a06340c682813b17ea341c00783d32306258c39841098bd217b42a741079f2626a2082cf93020a28bc2638a1c820b3e4c26484d1142d03fe7c9833a81fb3e4c47d80f712cd02ee2eb81b6815f02ec05740fb81ee11540ad837b015215ca074c46d098e13244d540e79c920f3c71c40e589a6033c2c840e38a6e0b4a070d12f06e201e41f940db865a0bfa067c61504fe039c1e840cb9cc61d32028c05107d103263418994818f0c6c2dd80a70aea12e2062c19d018a07f42ef8de5028e33ba062cce1028e36ca061c58f0afe086c10e40bf88b617d205dc335061d02be0e98912815b17942f5835e81570774150408985ca0b9c026406180c22354036808924da1742044c06100862352030cf9301120184055848b11a502ae27380aa811301b446880611f26235c2d080890f1a12bc4658005118641742b888c68113393c056806d11a202bc4679227011102be7d28060815b3e4c055c5d100db3e4c0308e6b11a6235c25a8f95119501864668f9300c2233403688d31f2612cc46b406d80da02260d688d880db233478388d7080601b426a80ab0c9101b60449283015629a40364089a10a233c46680ad015e12f404440af91aa170446b85a10c36189c2fd8135072a006a056d08509aa07dc8d78a69250246241f2813b21ae033428382b900fb01f493940aba10a1354044c3c30ca216cc7c48ef303ee0f848d7808901d20dac23483e722ba07c486b40a1978a177c5df409b89ea10c44cc409593ca430c11d85af0b11022e7c189d700b1021e12389dd0491018e0f4821d0b060a3a02fc13b026a017c031848b03da3e4c2a3852080c707b47c985470201017e18182a900be050c03187b707f1018e0f690890a8e0c0c1548063105e1112031c05f0ca6422410b9107028607b4282834b0c6600240b38135025a151c4ea83b506a60e24214405f9a36422410b81ed0a8e0aa4910805f00c63e4c09a852080c73abc31f81db00c5017e282805f03da48847c9868b0c79020e7b68079052d020606e847080e3319c3778bdb02920892031c6310fee111202fc2a90cee1a0c0f68f930a8e19f4182833b07420402021c68900c6499c038805f00c61a2403381270085017e040805f0d1217e2040c06309161a24287407180c61a2493d406380c61a242d7909280c701c4031926d133901c603185e7130a12bc4cb86890eee173426a806d0f1246bc34b839080c7018c249868900e202040b3856d0bf102062f3842b24da1a248ce852080e3018c24a849304c6179c215926d0a4245fc8d2406b9bf610c464740638f1210ac93685e71001018646b84b71195017e2b5856d02cd015613385f2809f17240fd829e808f19441ef404380f20252020c2f51e5900de13d80a0806b073c2a540338ca60a12010c3630105005e0988030801f2f0c5b68153171500361a885688007000c063800302762ef40628e12800700343f1800d1c2e000c67f8c9b01ba0114007801721ee384a00bc00319fe326c06e810d001e03b43608749001a385c030847c801f00340558e16801b000c67f8c9b01ba043458f800d0026139c0078d530082005c01090e702c21b4c36a86c30d4a1e1486d82990822188c13782db0d42378437b8637052a071c70d40218066384c00b8013001e354c02084e7000633fc64d810d072e0e947058e1b02c21b4c361878521b6111c0104033802e004c0078d530082139c0018cff1936043401a8162802f004c0078d530082139c0018cff1936043401a804500e2051c0a48dff1c323fc47098069002e00cc2f8869d0d5a3784399842b086a04ac70283af006e18dc6c68e1b03b2065c2b780ba8067003c6a9800319fe384c0a48e1900e20e5c0404017837a07240e18dab1bc206ec6c6400f8026139c0018cff1936043401a8045025213fc7098e19002e482c0aa80cf1bfe426409d8ff104862ef40348dab018a0f4c00081bd217238141cb83a51c16386c81f8e7b1bc2003c6c640179c26005c35e86a9027602bc5de40178006) (q (ReplayFast.packedGroup 6 0x13fc0ee809507f500e609e801309fe00e402f404b835a004a01cc0d70043077415c40138072004c31b863502523bfc2fc8021254a44a4135804b05e6001402d8227121d016e179906b02f20c6c73c404b802618d489480fd025209ac03186371dfe008403485d30a9a0af402d81ab0742107420d84e503de012a034d129025209ac77f87a503060fd41fb83c30df9018e31a8021243d00e631a80210bb204f431a822302523bfc03480130c6e008401c8ea505d21f84894826b11822f1c61780050e0e38ba01cc1291dfe00843f08062802704a477f80210fc244a400990a50c5e3f22009c1291dfe18d400987e10c6e17e4010807500f218bc0948eff22521f84042858b007202bc030408580d238bc5e38c2f0396021203cc0c30cf101d604e831f05d20d6403c88c0802744a4094816b0fc218d477f802100ea18bc01c801300f30aa433c403983f241f2009c01302ca05140a3806305520c0c264817f1c5a00d622e83f680530074258810e804318d4010813d0025008631a8e7101a6035c03c80210f6e0ba431b85f9006a193c01c867b094a022c03880c1000a04e4014811e811719ec32785f90116030400281608117018425e830b08e625544bb8fb3042e270c14d85130c32103c22b8609134d00e604584fd097e0c4401c403581ae0c2c3db8343068e194c27e827703e612940988e770bb6092c01a835311ed008631a802123fe035c034402184a618dc18587b723fe01e4069807505760b0404f865300423f5c13583a109ca017a04fc30b05520c0c104854d068a193c33b83630ef10146051809f00a101ae09e806a803f07c40fa801e833b12b43e9419782ea18f42b28f8c802f16d40968e5d06ce005a00ac5b503da0a0c184818d002a08648044123824612bc25a8942831712bc4cb416382c6249a011c5e70a4614d42e485651eb60ebc3e6863b00463e1414d418785ee1e6c18686051df639420c2c1ed0b6a0624760919681db130426280ec830704ec09e82a883030ce413e8fd882fb12a4259899682eb18fc007863882e70c4c7ed41718642110411e40fd911e2242041c0fd010505be418810882a704d400d405d88d627b41b780d880970fd48c4832324e5011e0a9804a808b00dc151400f801e05bc02e80450c6a138418d82550b22050c13c80a3071e011c266416f801e0bbc178831b005505b61a185b9068d00ae1e2905303160a9a00fc651073a007a013c027005608c202ec63500ba0116007804505e20bbc829818b1ced011600782f1008a14041e240458ca21f8477f831b042e011414d41659f26494a00dcf930035058e7c981a282c33e4c1ff415f9f26081a0a5cf930c1901067c98040828f3e4c3b141459f2618aa09bcf93080d04067c98100824f3e4c29041239f260b8a090cf930e9d047e7c983ee823b3e4c805411b9f26288208ccf931461044e7c9891c821b3e4c792410b9f262712084cf931325040e7c9895681e73e4c48840ed9f26284a072cf93141903767c989c881b33e4c517409b9f26259a04ccf9312f1020e7c98a1c81033e4c4c140739f262742038cf93139901667c98a28804b3e4c498401d9f262672007c1351f26018400e86510c6a009417682eb00b201cc1e291af20a607ac1a585910c16040c38681ab035204fc09e84a101ba003c04185070d15003e31a8633043e01c406c8431074e3c147c982590d16003c3ac40738ca2009403982bd093a0d2a039c651003a009402c846305ae09fc3198f051f26194424f848f0d1602f43b785f680b3009400e865109360aec1608425084e07bc328804502f6084c25082010ce214941a2402580e6009430a842703de020402c8044810301cc00e8025084e07bc328841f0c1618543b980750c6a4184030830b093218cc16c810b024e04fc1c784a1093a05b404c80811eda278429387130c0e23047c286750b3a084c0728985013603b46808d5502923882076c3d5100e2f0206fcc9d07aa2de204dc7470e821b8c352871d09761c2432c87930df2037c6378c9d0136328a06fc0ed01e6407c06f82951a02342404dc1c70305020631a8633043e01c406c8431074e3c1446084e90eb22664007c081001d02661a18671067e1a0c100867502f62664121821f086201c2012c01d0c6a418403086510c660d2c089877302121f6c01280730ca2129485181ef0132026c9248342813746ec1068524813304fc091812700ea0cfc05a810d093e087c038850701360262086c651094603740864113803a18cc3b9863520c219441a581090fb601cc7b383c30946129409f81ef24460432084c0730ca2453c252910e81cb0f6421784311939037605e922280b3211c892817a808b10941c7401d803a01143418059024e3bfc3f0821680b33e4c06e91af0ca201640228683003a04d400d86350c6615444cc8053229e0ea491786350c1609044d140dd89c20112039c651084a061a02cc57b008b3e4c06e868b003a04d400d86510c6a011403c877301ca182c02c805d89aa141a02cc50102760f148db83450a763db45da8df9184e171c8f54045803a01747c980dd0d16194431a81191f26037434586151ca900767c9813501ba194431981d9094a01643458133003a05d488387db221e0a041e282ed06c214048fc804c803b3e4c06e80590d16139c32881d9026a006c31a86330696) (ReplayFast.packedGroup 6 0x15c268806080af04240298057130a25a40c38115096624da02bc053022a04244b4818700ae1804134812312d219441e18713035e23fa02bc10912d2061c313898b095224d41d0826d00363802029c94f12d2042402988091241014e4a780570086014a02bc053000a0004093405392d203fc00282730c52042432387f1130e014c4c5865702021314328841903763c044c6879d0792144c0b387810c062422029c6630fe2261c002862902121e5c38885ff0c321cf402981bb13ce12a44f140538fe2418420c847300c20124229402f831e068a013c02f004d011e05f90f480073b740698003036d00b601684e1206e0ef493c8f4b0a86435c8e4402da49203642bd8047005a13841e18f83001e0f0427083c324f203642db80070bae05d42a4838d071e109c30a865100a608040f7817a80a7036403c84e10af616dc00d8007078649e48978052808f492427080d9078649e420f8425000e44cc0ba402d933210044c2401180c2046c02c400d80de031c1bd845102e9000e030834722fe011a000ce550c2a04d426a837300c204cc1e180011d5a06b4735865109ce4674283800f01820b1c31884930cc2000c03b80b71ff602cc06880cd05a2044404281b5018a003404183c100c201f400882d5005a0174386819100ae05741028d5502a2370a03ecd030292355a02ec01100c20174268898701be02441e980a080070fcc15c807d016900060d683c31cd6135427381351caa05a4756813d02760f3430a80e30686230400183f305460cdc00d8df91bee2ed40008c8e81c706b426a8135091e033c00180e305a1000e00780030a0900e60d4819f01e20ee40e5803880e30c34038411f8112082206cc4e102c9011e02380d88143363c40e8de2809312f4024408381422e92023c083008e2fd40a68cc881d704244ca927d0f3e026c3ae91b51319036606c875881cb10542bc8140802f412c00b40e18b82133c3a58e6c81b31f5c2c240bf817e1ba2058c67301a501b607580b10c9e12940f7806c8193396c08f409b832612bc0d84083808e053c0ab8bec80b30364261805880bb018472d83c31dfa04d402e80830686230404d80c9130e01a44ad409b896e267a041d1af1cd60f0c07081351cb63b7403080e50106026c04083250686340421a8c4a839f02e42558108839b107c915908c830b17740c24021a50a00820b6c16d0041011602280208047008c01040ad815a0082021c0430041015602a8020809f013c01041cb83fe00820e4c5e10041071e2f38020838b47d401040398072008205ec0bd0041070e309802083834a2c01041bf8b560082015c02b004106f61318020806f00dc01041bb909600820dcc5bf004106de2de80208367253401041ab8aaa00820d4c7b3004106962e580208347455c01041a1889e0082037c06f004102360468020833f3ba40104183a46e00820c0d079004105fe408802082f348240104171a40a00820b5c51d0041059e28d802082cb3b5c01041638a2200820acd06d0041055674a8020828f2a0c01041439eae008209cc535004104a64ec802081fb3c5c01040f99e9a0082078cb5b0041039e291802081af159401040d38bba3e32063c5610041030e340802081831a2401040bb8bde0082057c5eb0041028e2f28020813f173c010409d8b9a0082049c5af0041022e2d680208113098401040878bf20082042c3b903ee472486b83f90ba6317c2c6407f826a040203cc1ad026a01d62b8810080570ee401540718036058a023c155008d01b632780ba80b70cd407c40398b5a0fc2015c5ad0a3d008601c89cf004201c4254802a807300e44cd802100e212bc030806d0042016c17d897680b701840368fd500b60084267849900e20c2c4bb8991030e058c05380c704ea0a8c0a1841d000610fa036c02100e212bc2b8899080c73efc184813107ce161a02dc0630fe20084038805b12aa15c401089770ab2269a02dc4af1321008601081351365008601c899b05ba26cc036805b134e0084155834300ea0c9c4d9805b01ee3b7401c8e6b09aa196c505407580420aac19389b3068601b47c6805b0042269c034c2ab0dc1017e2409060804300e402f89b312aa266c03484df067a060426f865100422782034c0610b3601c42c9892f139e25dc01d8e6b1379017e4d989a700c6255402f806d139e134420c865100d209f41d0406980e225dc7ea81870bea24ba02fc41900e21164036892f074209f44bb805f1322169c8d09211121d017e0388f431386168c078805e80c700e44cd405f8a86243a02dce5b1365012e196818680733fe41088070805706b44de40218b320cfa009c33302b21b443668577234d00260b88b248007004c0b4802100b6004c281813d000600e402584ff025200ac31b80090bf2051c00d81650a7638b418f84cf0172185c4bf402b80b6004c0b48039027a012c27f85030252018c29d8e2d0056059c3f381e1143e46ac18f805f078a0ab2015ce2d00fe120c1d9866b00560c7c1564063802604a402d813d0013124c0f4816902ce1f9c043800880bf1214009405b80be04f4009803900960d1402d92030686140c00184ff02de059400d8147090a0aec34a8b5f01ce0ebc1df8f850935017e09e80130072012c1a2834302d213fc09482e5011200ac02f8245012648b202fc16909fe0fea02dc01302d2))) (q (q (ReplayFast.packedGroup 6 0x18c40194041821a0104024402185da0bac010804d06d206ca010c0a502f1002601080088033008400c401180420042031c021032d017601088c080830084020405b8042095202ac0210685013e010834480970084272404980420202023c02100e500e6751808b013e079a014c4a90019008e09a8014803f008400885948027027c08f400d804600844e08061001a0cb4025400d802604d400640138042270401c80070c5218944a9814713750036010800d125225c41388145021e187470089c0801b396c0098999007219440878007013e00342fa8425003e05ac014400d8042004c4cc89a308222704313806101d2043c30d813512e20cb43288645000e254c1a180f704e63ec44dd800d0d661ce4548877e8027008401c813512e22704030832d05121944003842b0832418422183af008e12443f885f5037a268c4a9834301ee09cc0098c4b0566339201cc0391252012408a89528073008448689c100c200e44d1805b0f36395c19a810f00461e1c0254049921a001c0248021121a270403080391346016c3ce86ff004619b4025c13512e101260cc819b01fa26ea01cce5b004500ce049809d028604a40d08054804700cc00a802300c226b44b889a30ab2036c4a98115125100ce3f889990b3e043a011c9c10043001c0b284e30065000e00380c101fe001c0d980070182008c07c81ab037209ac0198631075e125c0928021000608dc8824023800e06e403d8033097a139401c804880430084003803303720ee4060807b013a070c011873502c6013c02484e48047001c045816d045a0d14307878e80030004734807b000e00cc0108061020a008c00b81b90072012427281ab10f60022024c3b9000e022c04e8651046606cc80091be807306e403d80210ace125c09287ab001303e40b180950011008e00083cb01fd000600381c70002073a010c635000e18dc04381dd0382008c010801710de035426c80fe8047001c09583af092e071c01191fa8067001c0d680d90c9e030c01c8100803326dc2548072802b001c0218074800f3fe40038017095e005400c8033035a26b2019c02d000d005600c8017000e3d1c00a80330032001c2d0804900ba265c493896f20ba1e3472780610a7a012c19689ad0d2a3b4c84589b080bb001c25780168093001c01980190092005a00ac0330032005c0038015009300140c5401580ba00540198061000e04b43298019002e19142578997124e26bc30e804904fa103426d8131081e268434a92770c4e226c3cf879d0eba10e414591b50aa6099404d4049800e187400c8017095e26bc322895111c609bc31482a5232a1e7c3ce81010eba1bfc21c87f10916103c4d0843d056e0d5c146852e802b0c5c0198019000e018c00a81270202122c0244063862e458c0988185031a135c3f2405d8032005c4db84af000d012609885088067001c014c4b7002d006600c80011cb6001c01489a3005b12d400b4029805215ec08e40298c4e04d400385c10cc600140a984190b42018402485fb0c02187417c891e800f001c039802d020e00cc087926b0f36395c02e8017005200f40028061026a052c036405d805a041c00380730066043c935879d0c4e3e5405c841500ba00147a180250216192c2b8809880bb0584019c05d000e01cc01685c100de001400e807700660c4c0308107082a01cc032862702e6040c0af8e6d025a1e743d0873b0d9e03ec1a3806280ef01bc030802d020e001c03986270b8202647b1855906163f6c081406f80c200b40838415000e01cc03285c1004a036c04c8571002e0edc037827d020615c400b83b701c101be7ec83210196425a016c02d1cb602e2036c099004a006c7ac402d9ff200b4019c4ab002d00b63f8801c800f06b4016800702c100b6331806d0065001e2bd8001021e198c0198061221a041c2638007005a014c9078f050162390a032c4cb00bb000405c403b818603044db80b900c200ec02e896e8077030c4db80c1135a018401d89270172194c13b8fe3034a12cc4cb84db1f36139431a8674807702e401d896f096a005c18b817080bb26b401d892706360224901810080b3129c00b4057821e037483880b8806701cc0d680330af603fa029c10708ea0072019c0b9002e06b40194051821e00f625380b88067129c08740178212005c4ca81ad020200cc00b857b132900ce4c284ad1312006600080fe802f005c021807f00a5005e029813500c2005c08480530cc6191c4c689890c32133c019894f003224242248fcf033a10ec3cf879d000a1d744908131025a164c4c3862701ca0a2c075852d236900ce00b898d131201843238629054a1e740808127000a2484245803d1f4a10544c340198212005c4c686190b42170402991630d260c2c785898e802f042402980170642018419984491fc624844a7861d22c61a4c1858135131e262431284cf1135005e02981350cc6016400b84e500ae261402980330ca6136c14180652536083c33180d3252e1c4c2a981a6802f042402c84bd24fa1e7c3ad8057130a168402983170b6a005c0c485530032094c8cb9089031a014202cc10100ae2614245818906da045a02bc10900a612b432e405380c2014c4b4805713120bec1858fdb02dd015e000859700b2015c4c3805300ba166c080405d821225a40c3892080b3262c264806080af) (ReplayFast.packedGroup 5 0x3400084990026000c3ec802100b1000e01580050016018400a800300aa041c04c80db05f600941858fda8007001c0068005001600ac030814b002a0064001804b01da2c940838099007a036c2ac8017004a00e40814019800e000c02580190392005a00cc0050006014200ac003000a02e2005c003002900160018015001a00b401480050006002c013807112dd002e00380050002056401480030056001c01d890b12de3cf44d7400582c2000e00c800d096a041c0058003000a0072005c135005601840a580310f36395c03640038002000c005802b001a04d400d80610992007c019802f001e194406783c50e6e18c4163834b012e0a72017c0070066007c000842b001e127c017809d00c6016c534813b038a0fdc1bc9099016649fa019c007003e0004001842b001e19440198093006e127c01780bd013a3fe40318180806f19447c480cf235e1bec1bb401f801a46b400f4033800e10941c784a10c2a04d40078651017a04fc049816702ee013c16740318c5a0032001c00b026a006c215800100ba0154001806b08560004001800d00aa0174380402f80060002005c42b001a00bc00f80070002003c32883bd006617d421281c5001600c42b14033800e04d4000800d00ba0154001817902761c02005c00b237e18fa017c0070272035c0178033002e0d941c7403389620032018c58d042900ae023802b001900060068001005712d400ccff9002d000600380e7000200640cf817f0056035c02587f114d200ca00cc1010003001c00c8047001a0094018801d1cb6041c0298001082206fc7e580dd0206170c41a80608063006401281350ca210642fa81030082017c083806100aa01a200fc4b1002d006600380930512011c0068061026a132400d809904e203bc07981e90a49004e00380c1001a006400380c10c66031c06b85530026007c02280dd00ae170c312879f0f361d942a2819900620a2409082a28063001c3b280c701ba035c08581190c6202ec05180af0aa6183c136827504f209ec0818f3f01e6023c018861f003a111401b834f002e02b42d281e30af9007e003803b017226bc4d8890b0cd2254413a882c8027001c06380d70c62154c01f8007018200342608015008a0464085802501ba015c04c86210c4a1e7c3cd87a104e21d94367841303ca1e0c2a2801d020e0dec0cc87d501ea007c0798013030602a4190815b00c1007e312801e808b001c0608028807f001c01d80b9135e249c48585a3007e00544b74033800e06ca013c0a7000e0c6c7d091d70b52019c022400588321d7c0ca844320d204cc18d8027025e0c1c002865102ce41840498491011a)) (q (ReplayFast.packedGroup 3 0x166c174827500261dac1514009800e000400180050082003c00a84891cb6004c0db84870c5e18d4045809d0022229400480ab0c1e1602004c0070772027412b80350011005600380010006396c00981b7001a18fc0aa8ffd0e01003e00187f10191002e2c884dd04f20e3c1c581cc800b018400280150016006c4b7400b802a002c006802b0992000c0008017001e247c30e80190fb2093200cc00701ae031c4b989750b4616c200bc015000a25ba00ac00b001a00ac264832d00e21c3a005c0050172396c0014005805202640038029001a00ac00284c9094e0bec0898017061606bc0b880f2800b12640068137000e) (ReplayFast.packedGroup 1 0x380430046000c00280010016003400180090fe205f2000c0050006003c0004009800a000c0008009001f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24176 : (runProg 6 (evenMask 217) (s24176,get4 s24176 0) p24176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h79 h86 h96 h103 h104 h110 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4384,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1107 86),Z5768,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2044,Z6933,Z2044,Z2044⟩,⟨(R u57 Z2918 57),Z7743,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4596,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R (R Z6166 u64 64) u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2271 124),(R (R Z7112 u74 74) u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z540 u79 79),Z5208,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u77 Z1476 77),(R Z6530 u64 64),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2490,Z7257,Z2490,Z2490⟩,Z3581⟩,⟨⟨(R Z885 u22 22),Z5583,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1789,Z6749,Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z7510,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4441 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1128 86),Z5821,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2123 121),(R Z6986 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z7773,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4654,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1336 u122 122),(R Z6232 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u77 Z2339 77),(R Z7140 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3357⟩,⟨⟨(R u68 Z577 68),(R (R Z5340 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z6568 u64 64),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨Z941,(R (R Z5617 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1834 4),(R Z6800 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7577 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R (R Z4467 u32 32) u96 96),Z88,Z88⟩,⟨Z1169,Z5974,Z1169,Z1169⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7039 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7832 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1372,Z6350,Z1372,Z1372⟩,⟨Z2404,Z7189,Z2404,Z2404⟩,Z3420⟩,⟨⟨(R u78 Z692 78),Z5383,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1601 u96 96),(R Z6650 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2623,Z7432,Z2623,Z2623⟩,Z3726⟩,⟨⟨(R u4 Z980 4),(R (R Z5637 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6851,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2808 53),(R Z7651 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4208⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4510,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1212 86),Z6070,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2224,(R Z7074 u74 74),Z2224,Z2224⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5012 u79 79),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6422,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u103 Z2441 103),Z7227,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3493⟩,⟨⟨(R Z780 u14 14),Z5494,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1741,(R Z6710 u64 64),Z1741,Z1741⟩,⟨(R u124 Z2697 124),(R Z7462 u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3784⟩,⟨⟨(R u68 Z1016 68),Z5680,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6889 u74 74),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2880 u64 64),(R Z7696 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4421 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1115 86),Z5784,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2052 u39 39),Z6937,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2929 57),Z7751,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4620,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1288,Z6182,Z1288,Z1288⟩,⟨(R u124 Z2278 124),(R (R Z7122 u74 74) u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z545 u79 79),(R (R Z5235 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1495,Z6538,Z1495,Z1495⟩,⟨(R Z2503 u110 110),Z7263,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3586⟩,⟨⟨(R Z890 u22 22),(R (R Z5590 u32 32) u96 96),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u103 Z1796 103),Z6754,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2742 117),(R Z7525 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4445 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z5837,Z1135,Z1135⟩,⟨Z2131,(R Z7000 u64 64),Z2131,Z2131⟩,⟨(R u57 Z3012 57),Z7788,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z281,Z4668,Z281,Z281⟩,⟨(R (R Z1340 u74 74) u122 122),Z6306,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u46 Z2351 46),(R Z7150 u74 74),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3376⟩,⟨⟨(R u68 Z590 68),(R (R Z5345 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1567,(R Z6600 u64 64),Z1567,Z1567⟩,⟨Z2581,Z7403,Z2581,Z2581⟩,Z3645⟩,⟨⟨Z954,(R (R Z5623 u32 32) u96 96),Z954,Z954⟩,⟨(R u68 Z1848 68),(R Z6823 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),Z7595,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4480,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,Z5989,Z1177,Z1177⟩,⟨Z2194,(R Z7043 u74 74),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7841 u64 64) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4975 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1379,Z6370,Z1379,Z1379⟩,⟨Z2411,Z7193,Z2411,Z2411⟩,Z3427⟩,⟨⟨Z712,Z5403,Z712,Z712⟩,⟨Z1659,(R Z6664 u104 104),Z1659,Z1659⟩,⟨Z2649,Z7442,Z2649,Z2649⟩,Z3732⟩,⟨⟨(R u4 Z987 4),(R (R Z5645 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z6857 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z7661 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4256⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4564,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1224 86),(R Z6100 u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2236 u123 123),(R Z7080 u74 74),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5025 u79 79),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u124 Z1424 124),(R Z6448 u64 64),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2455 46),(R Z7232 u104 104),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3501⟩,⟨⟨(R u78 Z799 78),(R (R Z5509 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1749,Z6719,Z1749,Z1749⟩,⟨(R u124 Z2707 124),(R Z7474 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3794⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z5689,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2018 103),(R Z6899 u74 74),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2894,Z7710,Z2894,Z2894⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4429 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1119 86),Z5792,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2086 57),Z6944,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R Z7757 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4628,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1302,Z6197,Z1302,Z1302⟩,⟨(R u124 Z2284 124),(R Z7129 u74 74),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3321⟩,⟨⟨(R u4 Z554 4),(R (R Z5245 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u86 Z1531 86),(R Z6546 u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2507,Z7270,Z2507,Z2507⟩,Z3595⟩,⟨⟨(R u86 Z901 86),(R (R Z5594 u32 32) u96 96),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,Z6762,Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z7540 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4452 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1157,Z5855,Z1157,Z1157⟩,⟨(R u46 Z2149 46),(R Z7010 u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 Z3095 124),Z7801,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z306 u39 39),Z4678,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1349,Z6318,Z1349,Z1349⟩,⟨(R u46 Z2359 46),(R (R Z7158 u74 74) u104 104),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3384⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z5350 u32 32) u96 96),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1571,Z6618,Z1571,Z1571⟩,⟨Z2599,Z7415,Z2599,Z2599⟩,Z3690⟩,⟨⟨Z966,(R (R Z5627 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1860 68),Z6837,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z7621 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4488,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z6006 u104 104),Z1181,Z1181⟩,⟨Z2210,(R Z7050 u74 74),Z2210,Z2210⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1390 u123 123),Z6394,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2420,Z7197,Z2420,Z2420⟩,Z3467⟩,⟨⟨Z722,(R (R Z5435 u32 32) u96 96),Z722,Z722⟩,⟨(R u65 Z1694 65),(R (R Z6672 u64 64) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u123 123),Z7450,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3743⟩,⟨⟨(R u68 Z1002 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z6871 u104 104),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7672 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4574,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z6126 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u123 123),(R Z7087 u74 74),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3246⟩,⟨⟨(R Z465 u14 14),(R Z5034 u79 79),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u124 Z1436 124),(R Z6490 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2461,(R Z7247 u64 64),Z2461,Z2461⟩,Z3547⟩,⟨⟨(R u65 Z840 65),(R (R Z5514 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z6731 u74 74),Z1760,Z1760⟩,⟨(R u53 Z2721 53),Z7480,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3806⟩,⟨⟨(R u117 Z1062 117),Z5753,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2023 103),Z6905,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2906 u104 104),(R (R Z7722 u64 64) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4434 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1124 86),Z5801,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2115 121),(R Z6970 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2951 57),(R Z7767 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4644,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1315,Z6213,Z1315,Z1315⟩,⟨Z2295,(R Z7135 u74 74),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u4 Z561 4),Z5317,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1536 78),Z6561,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7282 u64 64) u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3620⟩,⟨⟨Z917,(R (R Z5610 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1827 4),Z6782,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z7555 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4462 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1162,Z5954,Z1162,Z1162⟩,⟨Z2156,Z7028,Z2156,Z2156⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7816 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4708,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,Z6340,Z1367,Z1367⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7165 u74 74),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3413⟩,⟨⟨(R (R u77 Z651 77) u79 79),Z5357,(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1592,(R Z6630 u104 104),Z1592,Z1592⟩,⟨(R Z2610 u122 122),Z7423,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3718⟩,⟨⟨Z970,(R (R Z5632 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6843,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7640,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4498,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1205 u22 22),(R Z6026 u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2217,(R Z7069 u74 74),Z2217,Z2217⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1394,Z6409,Z1394,Z1394⟩,⟨(R u103 Z2432 103),Z7204,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3472⟩,⟨⟨(R Z728 u13 13),(R (R Z5442 u32 32) u96 96),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1729,(R Z6686 u64 64),Z1729,Z1729⟩,⟨Z2678,Z7456,Z2678,Z2678⟩,Z3775⟩,⟨⟨(R u68 Z1010 68),Z5666,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,(R Z6883 u64 64),Z1969,Z1969⟩,⟨(R u117 Z2847 117),(R Z7686 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4287⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4586,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R Z6146 u74 74) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u60 60),(R (R Z7101 u74 74) u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3259 u123 123)⟩,⟨⟨Z514,(R Z5053 u79 79),Z514,Z514⟩,⟨(R Z1470 u13 13),Z6502,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u46 Z2469 46),Z7252,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3566⟩,⟨⟨(R u65 Z851 65),(R (R Z5519 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z6739 u74 74),Z1764,Z1764⟩,⟨(R u53 Z2731 53),(R Z7487 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3829⟩,⟨⟨(R u117 Z1069 117),Z5757,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6912,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2910 u104 104),(R Z7735 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4394,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1108 86),Z5770,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2046,Z6934,Z2046,Z2046⟩,⟨(R u57 Z2921 57),Z7746,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z175,Z4600,Z175,Z175⟩,⟨(R u121 Z1279 121),(R (R Z6168 u64 64) u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,(R Z7116 u74 74),Z2273,Z2273⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z541 u79 79),(R (R Z5209 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u77 Z1479 77),(R Z6532 u64 64),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2499,(R Z7259 u104 104),Z2499,Z2499⟩,Z3582⟩,⟨⟨(R Z887 u22 22),Z5586,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1790 u39 39),Z6750,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2739 117),(R Z7511 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4442 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5822,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R Z7782 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4656,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6294,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2342 u110 110),(R Z7143 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3359⟩,⟨⟨(R u68 Z580 68),(R (R Z5342 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1564,Z6570,Z1564,Z1564⟩,⟨Z2560,Z7399,Z2560,Z2560⟩,Z3639⟩,⟨⟨Z942,(R (R Z5618 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1836 4),Z6804,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z7582 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,Z5978,Z1172,Z1172⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7040 u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3105,(R Z7834 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1373,Z6358,Z1373,Z1373⟩,⟨Z2405,Z7190,Z2405,Z2405⟩,Z3422⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z5390,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6652 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2634,(R Z7433 u64 64),Z2634,Z2634⟩,Z3727⟩,⟨⟨(R u4 Z982 4),(R (R Z5639 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6853,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2817 53),Z7652,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4228⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4554,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1215,(R Z6078 u104 104),Z1215,Z1215⟩,⟨Z2228,(R Z7075 u74 74),Z2228,Z2228⟩,Z3211⟩,⟨⟨(R u65 Z427 65),(R Z5013 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6426 u104 104),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u103 Z2444 103),Z7228,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3495⟩,⟨⟨(R Z783 u32 32),Z5495,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1743,(R Z6712 u64 64),Z1743,Z1743⟩,⟨(R u124 Z2701 124),Z7466,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3787⟩,⟨⟨Z1023,Z5681,Z1023,Z1023⟩,⟨(R Z1975 u110 110),(R Z6890 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),(R Z7699 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4317 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4422 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1116 86),Z5785,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2055 u39 39),(R Z6940 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2939 121),(R Z7753 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4622,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1293,Z6190,Z1293,Z1293⟩,⟨(R u124 Z2280 124),(R Z7126 u74 74),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3314 u96 96)⟩,⟨⟨Z546,(R (R Z5239 u32 32) u96 96),Z546,Z546⟩,⟨Z1500,Z6541,Z1500,Z1500⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7264 u64 64),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3587⟩,⟨⟨(R u86 Z895 86),(R (R Z5591 u32 32) u96 96),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z1802 103),Z6755,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2743 117),Z7529,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4446 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z5839,Z1136,Z1136⟩,⟨Z2136,(R Z7003 u104 104),Z2136,Z2136⟩,⟨(R u57 Z3013 57),Z7794,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z302,Z4670,Z302,Z302⟩,⟨Z1341,Z6309,Z1341,Z1341⟩,⟨(R u46 Z2353 46),(R (R Z7152 u74 74) u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3378⟩,⟨⟨(R u68 Z592 68),(R (R Z5346 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,Z6602,Z1568,Z1568⟩,⟨Z2582,(R Z7405 u104 104),Z2582,Z2582⟩,Z3647⟩,⟨⟨Z958,(R (R Z5624 u32 32) u96 96),Z958,Z958⟩,⟨(R u68 Z1853 68),Z6827,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),(R Z7596 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4084 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4482,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,Z5994,Z1178,Z1178⟩,⟨Z2196,(R Z7044 u74 74),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7842 u64 64) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1381,Z6374,Z1381,Z1381⟩,⟨Z2413,Z7194,Z2413,Z2413⟩,Z3430⟩,⟨⟨Z713,Z5410,Z713,Z713⟩,⟨(R u1 Z1663 1),(R Z6666 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u123 123),Z7444,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3735⟩,⟨⟨(R u4 Z989 4),(R (R Z5646 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6860,Z1924,Z1924⟩,⟨(R u117 Z2834 117),Z7665,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4566,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1233 u96 96),(R Z6102 u74 74),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2238 u123 123),(R Z7083 u74 74),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z461 u14 14),(R Z5028 u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1429 124),Z6453,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2456 46),(R Z7237 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3505⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5511 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1750,Z6720,Z1750,Z1750⟩,⟨(R u124 Z2709 124),(R Z7476 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3799⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z5691,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2020 103),(R (R Z6900 u64 64) u74 74),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2896,(R Z7712 u104 104),Z2896,Z2896⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4430 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1120 86),Z5794,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u57 Z2089 57),(R Z6945 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),(R (R Z7758 u64 64) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4630,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1305,Z6202,Z1305,Z1305⟩,⟨(R u124 Z2285 124),(R (R Z7131 u74 74) u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3331⟩,⟨⟨(R u4 Z555 4),(R (R Z5246 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),Z6549,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7272 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩,⟨⟨(R u86 Z903 86),(R (R Z5596 u32 32) u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1818,Z6779,Z1818,Z1818⟩,⟨(R u117 Z2748 117),Z7544,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4453 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5868,Z1158,Z1158⟩,⟨Z2151,(R Z7021 u64 64),Z2151,Z2151⟩,⟨(R u124 Z3096 124),(R Z7805 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u103 Z317 103),Z4680,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1358,(R Z6326 u104 104),Z1358,Z1358⟩,⟨(R u46 Z2360 46),(R (R Z7160 u74 74) u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3386⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z5351 u32 32) u96 96),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1572,Z6622,Z1572,Z1572⟩,⟨Z2602,Z7416,Z2602,Z2602⟩,Z3691⟩,⟨⟨Z967,(R (R Z5628 u32 32) u96 96),Z967,Z967⟩,⟨(R u68 Z1864 68),(R Z6838 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7634,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4094 u79 79)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4490,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,Z6010,Z1182,Z1182⟩,⟨Z2212,(R Z7051 u74 74),Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1391 u123 123),(R Z6398 u64 64),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2428,Z7199,Z2428,Z2428⟩,Z3469⟩,⟨⟨Z723,(R (R Z5436 u32 32) u96 96),Z723,Z723⟩,⟨(R u65 Z1700 65),Z6678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z7452 u64 64),Z2666,Z2666⟩,Z3749⟩,⟨⟨(R u68 Z1004 68),Z5663,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1939 46),(R Z6872 u104 104),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7676 u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z4274⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4576,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R Z6129 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R (R Z7089 u74 74) u104 104),Z2242,Z2242⟩,Z3247⟩,⟨⟨(R Z466 u14 14),(R Z5035 u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1441 u96 96),(R Z6492 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2463,Z7248,Z2463,Z2463⟩,Z3548⟩,⟨⟨(R u65 Z843 65),(R (R Z5515 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z6733 u74 74),Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z7481,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩,⟨⟨(R u117 Z1064 117),Z5754,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6906,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2907,Z7730,Z2907,Z2907⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4437 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1125 86),Z5813,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2117 121),(R Z6976 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2952 57),(R Z7768 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4648,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,⟨(R Z2321 u13 13),(R (R Z7136 u64 64) u74 74),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3352⟩,⟨⟨(R u4 Z563 4),Z5322,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6562,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7284,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨Z935,(R (R Z5613 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1828 4),Z6785,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),(R (R Z7556 u64 64) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4464 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R Z5958 u74 74),Z1163,Z1163⟩,⟨Z2164,Z7034,Z2164,Z2164⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7818 u104 104),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4716,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1368,Z6342,Z1368,Z1368⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z7170 u74 74),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,Z3415⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z5361,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1594,Z6634,Z1594,Z1594⟩,⟨(R Z2611 u122 122),Z7424,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3719⟩,⟨⟨(R u4 Z973 4),(R (R Z5633 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z6846,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7641,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4500,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1207 u32 32),(R Z6028 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,(R Z7070 u74 74),Z2219,Z2219⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z387,(R Z4994 u79 79),Z387,Z387⟩,⟨Z1396,Z6410,Z1396,Z1396⟩,⟨(R u103 Z2435 103),(R Z7209 u104 104),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3475⟩,⟨⟨(R Z731 u13 13),Z5453,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1734,(R Z6688 u64 64),Z1734,Z1734⟩,⟨(R Z2690 u60 60),Z7458,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3778⟩,⟨⟨(R u68 Z1012 68),Z5668,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6884 u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7687 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4288⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4590,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R Z6150 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u60 60),(R Z7105 u74 74),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3260 u123 123)⟩,⟨⟨Z515,(R Z5056 u79 79),Z515,Z515⟩,⟨(R Z1471 u13 13),(R Z6510 u104 104),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2472,Z7254,Z2472,Z2472⟩,Z3570⟩,⟨⟨Z859,(R (R Z5520 u32 32) u96 96),Z859,Z859⟩,⟨Z1765,(R Z6740 u74 74),Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z7488 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩,⟨⟨(R u86 Z1103 86),Z5759,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6914,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2911 u104 104),Z7736,(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4396,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1113 86),Z5772,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2047,Z6935,Z2047,Z2047⟩,⟨(R u57 Z2922 57),(R Z7747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4602,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z6174,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2274 124),(R (R Z7117 u64 64) u74 74),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3301 124)⟩,⟨⟨Z543,(R (R Z5222 u32 32) u96 96),Z543,Z543⟩,⟨(R u77 Z1485 77),Z6533,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7260,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3583⟩,⟨⟨Z888,(R (R Z5588 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1791 u39 39),Z6752,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2740 117),(R Z7516 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4443 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1130,Z5831,Z1130,Z1130⟩,⟨(R u121 Z2126 121),(R Z6991 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z7784 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4658,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6298,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u46 Z2349 46),(R (R Z7144 u64 64) u74 74),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3373⟩,⟨⟨(R u68 Z581 68),(R (R Z5343 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1565,Z6592,Z1565,Z1565⟩,⟨Z2575,Z7400,Z2575,Z2575⟩,Z3641⟩,⟨⟨Z943,(R (R Z5620 u32 32) u96 96),Z943,Z943⟩,⟨(R u4 Z1837 4),Z6820,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z7586,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4476,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,Z5982,Z1175,Z1175⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z7041 u74 74),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7835 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1375,Z6361,Z1375,Z1375⟩,⟨Z2407,Z7191,Z2407,Z2407⟩,Z3424⟩,⟨⟨Z710,Z5398,Z710,Z710⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6654 u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2635,Z7434,Z2635,Z2635⟩,Z3729⟩,⟨⟨(R u4 Z984 4),(R (R Z5641 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6854,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2819 53),Z7657,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4236⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4556,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1218,Z6094,Z1218,Z1218⟩,⟨Z2230,(R (R Z7076 u74 74) u104 104),Z2230,Z2230⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z5021 u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1422,Z6442,Z1422,Z1422⟩,⟨(R Z2450 u79 79),Z7229,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3498⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5504,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1744,(R Z6713 u74 74),Z1744,Z1744⟩,⟨(R u124 Z2703 124),(R Z7468 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3789⟩,⟨⟨(R u53 Z1038 53),Z5685,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6895 u74 74) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2890,Z7703,Z2890,Z2890⟩,(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4423 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1117 86),Z5788,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2056,Z6941,Z2056,Z2056⟩,⟨(R u121 Z2940 121),(R Z7754 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4624,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,Z6193,Z1299,Z1299⟩,⟨Z2281,(R (R Z7127 u64 64) u74 74),Z2281,Z2281⟩,Z3317⟩,⟨⟨(R u4 Z548 4),(R (R Z5240 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,Z6542,Z1507,Z1507⟩,⟨(R Z2505 u104 104),(R Z7266 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3589⟩,⟨⟨(R u86 Z897 86),(R (R Z5592 u32 32) u96 96),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z1803 103),Z6756,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2744 117),(R Z7530 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4448 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,Z5846,Z1137,Z1137⟩,⟨(R u46 Z2143 46),Z7006,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3014 57),(R Z7795 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z303 u39 39),Z4672,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1346,Z6310,Z1346,Z1346⟩,⟨(R u46 Z2354 46),(R Z7153 u74 74),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3380⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z5347 u32 32) u96 96),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1569,(R Z6606 u104 104),Z1569,Z1569⟩,⟨Z2583,Z7409,Z2583,Z2583⟩,Z3649⟩,⟨⟨Z961,(R (R Z5625 u32 32) u96 96),Z961,Z961⟩,⟨(R u68 Z1854 68),(R Z6828 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),(R Z7604 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4086 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4484,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,Z5998,Z1179,Z1179⟩,⟨Z2198,(R (R Z7047 u74 74) u104 104),Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,(R Z6378 u104 104),Z1384,Z1384⟩,⟨Z2414,Z7195,Z2414,Z2414⟩,Z3462⟩,⟨⟨Z714,(R (R Z5418 u32 32) u96 96),Z714,Z714⟩,⟨(R u65 Z1689 65),(R Z6668 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u123 123),(R Z7447 u104 104),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3739⟩,⟨⟨(R u4 Z990 4),(R (R Z5648 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,(R Z6862 u64 64),Z1928,Z1928⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7666 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4570,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z6110 u74 74),Z1235,Z1235⟩,⟨(R Z2239 u123 123),(R Z7084 u74 74),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3237⟩,⟨⟨(R Z462 u14 14),(R Z5029 u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1430 124),Z6462,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2458 46),(R Z7242 u104 104),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3506⟩,⟨⟨Z811,(R (R Z5512 u32 32) u96 96),Z811,Z811⟩,⟨Z1752,Z6722,Z1752,Z1752⟩,⟨(R u124 Z2710 124),(R Z7477 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3800⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z5692,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2021 103),Z6902,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2900,(R Z7720 u104 104),Z2900,Z2900⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4432 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1121 86),Z5795,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2095 57),Z6948,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7760,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z228,Z4634,Z228,Z228⟩,⟨Z1310,Z6206,Z1310,Z1310⟩,⟨(R u124 Z2287 124),(R Z7132 u74 74),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3337⟩,⟨⟨(R u4 Z557 4),Z5276,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,Z6550,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7278 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3603⟩,⟨⟨(R u86 Z908 86),(R (R Z5597 u32 32) u96 96),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z6780,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z7546 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4454 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,Z5914,Z1160,Z1160⟩,⟨(R u46 Z2154 46),(R Z7025 u104 104),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3097 124),(R Z7806 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z328 u79 79),Z4694,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1363,(R Z6328 u104 104),Z1363,Z1363⟩,⟨(R u46 Z2362 46),(R (R Z7161 u74 74) u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3390⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5355,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1573,(R Z6626 u64 64),Z1573,Z1573⟩,⟨(R Z2607 u122 122),(R Z7417 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3692⟩,⟨⟨Z968,(R (R Z5630 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1865 u104 104),Z6839,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7635,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R Z4096 u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4494,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1189,Z6018,Z1189,Z1189⟩,⟨Z2215,(R (R Z7052 u64 64) u74 74),Z2215,Z2215⟩,Z3158⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1392 u123 123),(R Z6400 u64 64),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u103 Z2429 103),Z7200,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3470⟩,⟨⟨Z724,(R (R Z5439 u32 32) u96 96),Z724,Z724⟩,⟨(R u65 Z1703 65),Z6680,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z7453,Z2667,Z2667⟩,Z3756⟩,⟨⟨(R u68 Z1006 68),Z5664,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1942 46),(R (R Z6873 u64 64) u104 104),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2845 117),(R (R Z7677 u64 64) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4582,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),(R Z6130 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R Z7093 u74 74),Z2243,Z2243⟩,Z3257⟩,⟨⟨Z493,(R Z5040 u79 79),Z493,Z493⟩,⟨Z1447,Z6493,Z1447,Z1447⟩,⟨(R u46 Z2465 46),Z7250,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R Z5516 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z6734 u74 74),Z1762,Z1762⟩,⟨(R u53 Z2728 53),(R Z7482 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3826⟩,⟨⟨(R u117 Z1065 117),Z5755,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6908,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2908 u104 104),(R Z7732 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4438 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1126 86),Z5816,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2119 121),Z6980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),(R Z7770 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4650,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1319,Z6222,Z1319,Z1319⟩,⟨(R u77 Z2334 77),(R Z7137 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3353⟩,⟨⟨(R u4 Z564 4),Z5325,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1545 78),(R Z6565 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7285,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩,⟨⟨Z938,(R (R Z5615 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z6787 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,Z7567,Z2753,Z2753⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4465 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1164,Z5962,Z1164,Z1164⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7035 u64 64),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7821 u104 104),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4730,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1369,(R Z6346 u64 64),Z1369,Z1369⟩,⟨Z2401,(R (R Z7172 u64 64) u74 74),Z2401,Z2401⟩,Z3417⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z5373,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1597,Z6642,Z1597,Z1597⟩,⟨Z2613,Z7426,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u4 Z976 4),(R (R Z5634 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),(R Z6847 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R Z7642 u64 64),Z2806,Z2806⟩,(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4506,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6042,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2220,(R Z7071 u74 74),Z2220,Z2220⟩,(R Z3206 u122 122)⟩,⟨⟨(R u1 Z389 1),(R Z4995 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1415 u32 32),Z6414,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 Z2438 103),Z7213,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3489⟩,⟨⟨Z758,Z5464,Z758,Z758⟩,⟨Z1736,(R Z6706 u64 64),Z1736,Z1736⟩,⟨(R u124 Z2694 124),(R Z7460 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3780⟩,⟨⟨(R u68 Z1013 68),Z5670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6886 u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2859,(R Z7691 u104 104),Z2859,Z2859⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4592,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),(R Z6162 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u60 60),(R Z7107 u74 74),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3263 u123 123)⟩,⟨⟨Z517,(R (R Z5195 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1472 u13 13),Z6526,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2486,Z7255,Z2486,Z2486⟩,Z3574⟩,⟨⟨Z864,Z5542,Z864,Z864⟩,⟨(R Z1787 u39 39),(R (R Z6742 u74 74) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2736 53),Z7501,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩,⟨⟨(R u86 Z1104 86),Z5761,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2029 103),Z6915,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2914 57),Z7738,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4416,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1114 86),Z5782,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2050,Z6936,Z2050,Z2050⟩,⟨(R u57 Z2928 57),Z7749,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4614,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1282,Z6178,Z1282,Z1282⟩,⟨(R u124 Z2276 124),(R Z7118 u74 74),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z544 u79 79),Z5234,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u77 Z1487 77),Z6537,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7262,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3585⟩,⟨⟨(R Z889 u22 22),(R (R Z5589 u32 32) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1793,Z6753,Z1793,Z1793⟩,⟨(R u117 Z2741 117),Z7520,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4444 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5834,Z1134,Z1134⟩,⟨(R u121 Z2128 121),Z6992,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R (R Z7786 u64 64) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4660,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6302,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u46 Z2350 46),(R (R Z7146 u74 74) u104 104),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3375⟩,⟨⟨(R u68 Z589 68),(R (R Z5344 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,Z6594,Z1566,Z1566⟩,⟨Z2576,Z7401,Z2576,Z2576⟩,Z3642⟩,⟨⟨Z950,(R (R Z5621 u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1838 4),Z6821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z7587 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4478,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,Z5986,Z1176,Z1176⟩,⟨Z2189,(R Z7042 u74 74),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7836 u64 64) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1378,Z6362,Z1378,Z1378⟩,⟨Z2408,Z7192,Z2408,Z2408⟩,Z3425⟩,⟨⟨Z711,Z5401,Z711,Z711⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6662 u104 104),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2646,(R Z7438 u104 104),Z2646,Z2646⟩,Z3730⟩,⟨⟨(R u4 Z986 4),(R (R Z5642 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R Z6855 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),(R Z7659 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4560,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1221 86),(R Z6098 u64 64),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2233,(R Z7079 u74 74),Z2233,Z2233⟩,(R Z3233 u64 64)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5022 u79 79),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1423,(R Z6446 u64 64),Z1423,Z1423⟩,⟨Z2454,Z7230,Z2454,Z2454⟩,Z3500⟩,⟨⟨(R u78 Z797 78),Z5508,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1746,Z6716,Z1746,Z1746⟩,⟨(R u124 Z2706 124),Z7472,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3793⟩,⟨⟨(R u53 Z1041 53),Z5687,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2016 103),(R Z6898 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2892,(R Z7706 u104 104),Z2892,Z2892⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4424 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1118 86),Z5789,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2083,Z6943,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z7756 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4626,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,Z6194,Z1300,Z1300⟩,⟨(R u124 Z2282 124),(R Z7128 u74 74),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3319⟩,⟨⟨(R u4 Z551 4),(R (R Z5243 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R Z6545 u104 104),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7267,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3591⟩,⟨⟨Z899,(R (R Z5593 u32 32) u96 96),Z899,Z899⟩,⟨(R u103 Z1808 103),(R Z6758 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2745 117),(R Z7533 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4449 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z5852,Z1146,Z1146⟩,⟨(R u46 Z2147 46),(R Z7008 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3015 57),(R Z7796 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4676,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1347,Z6314,Z1347,Z1347⟩,⟨(R u46 Z2356 46),(R Z7156 u74 74),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3382⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5348 u32 32) u96 96),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1570,Z6610,Z1570,Z1570⟩,⟨Z2585,Z7412,Z2585,Z2585⟩,Z3651⟩,⟨⟨Z964,(R (R Z5626 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1859 68),(R Z6833 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7606 u104 104),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4486,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,Z6002,Z1180,Z1180⟩,⟨Z2207,(R Z7048 u74 74),Z2207,Z2207⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1389 u123 123),Z6382,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2417,(R Z7196 u104 104),Z2417,Z2417⟩,Z3465⟩,⟨⟨Z715,(R (R Z5431 u32 32) u96 96),Z715,Z715⟩,⟨(R u65 Z1692 65),(R (R Z6670 u64 64) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u123 123),Z7448,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3741⟩,⟨⟨(R u68 Z999 68),(R (R Z5649 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u46 Z1935 46),(R Z6869 u104 104),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2836 117),(R Z7667 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4572,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R Z6114 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u123 123),(R Z7086 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3245⟩,⟨⟨Z464,(R Z5032 u79 79),Z464,Z464⟩,⟨(R u124 Z1435 124),(R Z6470 u104 104),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2459,Z7246,Z2459,Z2459⟩,Z3546⟩,⟨⟨(R u1 Z814 1),(R (R Z5513 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z6725 u104 104),Z1755,Z1755⟩,⟨Z2715,(R (R Z7478 u64 64) u104 104),Z2715,Z2715⟩,Z3801⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z5703,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2022 103),Z6903,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2903,(R Z7721 u104 104),Z2903,Z2903⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4433 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1123 86),Z5800,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2112 121),Z6957,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7762 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4642,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1313,(R Z6210 u104 104),Z1313,Z1313⟩,⟨Z2290,(R Z7134 u74 74),Z2290,Z2290⟩,Z3341⟩,⟨⟨(R u4 Z560 4),Z5309,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6557,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7281 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3613⟩,⟨⟨Z914,(R (R Z5609 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1825 4),Z6781,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),Z7550,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,Z5923,Z1161,Z1161⟩,⟨(R u46 Z2155 46),(R (R Z7026 u64 64) u104 104),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u124 Z3098 124),(R (R Z7807 u64 64) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨Z1364,Z6330,Z1364,Z1364⟩,⟨(R u46 Z2365 46),(R (R (R Z7162 u64 64) u74 74) u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3412⟩,⟨⟨(R u77 Z644 77),Z5356,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1590,(R Z6628 u64 64),Z1590,Z1590⟩,⟨(R Z2608 u122 122),Z7421,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3696⟩,⟨⟨Z969,(R (R Z5631 u32 32) u96 96),Z969,Z969⟩,⟨(R u53 Z1879 53),(R Z6842 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z7637 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4102 u79 79)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4496,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6022,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2216,(R Z7068 u74 74),Z2216,Z2216⟩,(R u46 Z3177 46)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1393 u123 123),Z6406,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2430,Z7203,Z2430,Z2430⟩,Z3471⟩,⟨⟨Z725,(R (R Z5441 u32 32) u96 96),Z725,Z725⟩,⟨Z1712,Z6682,Z1712,Z1712⟩,⟨Z2673,(R Z7455 u104 104),Z2673,Z2673⟩,Z3763⟩,⟨⟨(R u68 Z1008 68),Z5665,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,Z6876,Z1957,Z1957⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7681 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z4286⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4584,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R Z6138 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,(R Z7097 u74 74),Z2264,Z2264⟩,(R Z3258 u123 123)⟩,⟨⟨Z512,(R Z5041 u79 79),Z512,Z512⟩,⟨Z1469,Z6494,Z1469,Z1469⟩,⟨(R u46 Z2467 46),(R Z7251 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3563⟩,⟨⟨(R u65 Z849 65),(R (R Z5517 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z6736 u74 74),Z1763,Z1763⟩,⟨(R u53 Z2729 53),Z7486,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3828⟩,⟨⟨(R u117 Z1067 117),Z5756,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6911 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2909 u104 104),Z7733,(R Z2909 u104 104),(R Z2909 u104 104)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4440 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1127 86),Z5817,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2121 121),(R Z6981 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),Z7771,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4652,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1325,Z6226,Z1325,Z1325⟩,⟨(R u77 Z2336 77),(R (R Z7139 u74 74) u104 104),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3355⟩,⟨⟨(R u4 Z566 4),(R (R Z5327 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6567 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7290,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨Z940,(R (R Z5616 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1833 4),Z6791,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z7576,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4466 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,Z5970,Z1165,Z1165⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7038 u74 74),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7822 u64 64) u104 104),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4923 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1370,(R Z6348 u64 64),Z1370,Z1370⟩,⟨Z2402,Z7188,Z2402,Z2402⟩,Z3418⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z5376,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6646,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2621,(R Z7428 u104 104),Z2621,Z2621⟩,Z3725⟩,⟨⟨(R u4 Z978 4),(R (R Z5636 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z6850 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),(R Z7646 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4192⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4508,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1211 86),Z6061,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2222,(R Z7072 u74 74),Z2222,Z2222⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u1 Z395 1),(R Z5000 u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1418 u60 60),Z6418,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2439,Z7220,Z2439,Z2439⟩,Z3491⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5472,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1740,(R Z6708 u64 64),Z1740,Z1740⟩,⟨Z2696,Z7461,Z2696,Z2696⟩,Z3783⟩,⟨⟨(R u68 Z1015 68),Z5671,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1973 u104 104),(R Z6887 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,Z7695,Z2878,Z2878⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4594,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),(R Z6164 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,(R Z7110 u74 74),Z2269,Z2269⟩,(R u124 Z3291 124)⟩,⟨⟨Z535,Z5196,Z535,Z535⟩,⟨(R Z1473 u13 13),Z6528,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2487,(R Z7256 u64 64),Z2487,Z2487⟩,Z3575⟩,⟨⟨Z879,Z5562,Z879,Z879⟩,⟨(R Z1788 u39 39),(R Z6746 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2737 117),(R Z7506 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩,⟨⟨(R u86 Z1105 86),Z5766,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2042,(R Z6916 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2917 57),(R Z7740 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24176 ok24176)

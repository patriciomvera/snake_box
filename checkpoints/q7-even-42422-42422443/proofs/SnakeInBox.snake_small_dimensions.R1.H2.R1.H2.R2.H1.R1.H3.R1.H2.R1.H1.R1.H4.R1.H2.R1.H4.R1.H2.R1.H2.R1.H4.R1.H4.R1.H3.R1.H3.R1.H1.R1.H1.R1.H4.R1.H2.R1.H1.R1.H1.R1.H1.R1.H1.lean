import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26374 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482723847) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 963886874261880908) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 828750302433181718) (lf 114912858267791) (lf 114912858267791)) (lf 16443449529)) (node (node (lf 13624254603) (lf 116553870131228) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 1022435872064864268) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151126) (lf 12752224416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925)) (node (node (lf 12013756563) (lf 125354929586206) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 127558584090728) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585320401457348696) (lf 140750240546872) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357)) (node (node (lf 17044242358287) (lf 12080218164) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670170696942895236) (lf 675618015739559950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389500973) (lf 3506559))) (node (node (node (lf 1597579) (lf 1144027564110495822) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 9371900865823608832078) (lf 15637749925) (lf 15637749925)) (node (lf 114912791167120) (lf 140750240268310) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065756252)) (node (node (lf 94567664820356) (lf 14227767324) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288719405) (lf 1022425977131155478) (lf 3288719405) (lf 3288719405)) (node (lf 103971162662587912732344344) (lf 990900780410830918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408159)) (node (node (lf 47832447049751) (lf 11543167020) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104749883086422042) (lf 124809066037336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108474179749) (lf 140751448539216) (lf 128108474179749) (lf 128108474179749)) (lf 3227993)) (node (node (lf 105014032031887) (lf 9371972909123995729972) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093574) (lf 104463134867470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718415) (lf 8926265372))) (node (node (node (lf 581639) (lf 786437) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 125358553464916) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 846773497304055834) (lf 51133264076821) (lf 51133264076821)) (lf 1720444884832141422)) (node (node (lf 7600770206283894702214) (lf 17046683676) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959873587) (lf 124807724400708) (lf 3959873587) (lf 3959873587)) (node (lf 14765605018) (lf 104466222448676) (lf 14765605018) (lf 14765605018)) (lf 3309873)) (node (node (lf 3825410069) (lf 1135001672419639340) (lf 3825410069) (lf 3825410069)) (node (lf 103916332548268) (lf 104464343203852) (lf 103916332548268) (lf 103916332548268)) (node (lf 1071983720075411622) (lf 8117504250012521594950) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408231)) (node (node (lf 11476967587) (lf 117654187327542) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 936836693356052500) (lf 15638012103) (lf 15638012103)) (lf 2007219) (lf 810742499852582956))) (node (node (node (lf 1384581) (lf 17046683653) (lf 1384581) (lf 1384581)) (node (lf 130304812884133) (lf 16912449632) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 828753601639153702) (lf 134704738771093) (lf 134704738771093)) (lf 3178761)) (node (node (lf 11879456909) (lf 7600896314765679738910) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 124807187578918) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690001999) (lf 1153029268558086192) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 102815008776339) (lf 113261375242286) (lf 102815008776339) (lf 102815008776339)) (node (lf 2621488) (lf 103363489021964) (lf 2621488) (lf 2621488)) (lf 1958125) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 116560715481146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 936852086518841364) (lf 44535388872717) (lf 44535388872717)) (lf 16980549861) (lf 1144013270325116980)))) (node (node (node (node (lf 548875) (lf 1089612) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 1144030862041055308) (lf 3288670245) (lf 3288670245)) (node (lf 1071971074416656526) (lf 936836693490270230) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 15638143161)) (node (node (lf 11476885643) (lf 138546787041308) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 1022401787740766228) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748119) (lf 12617777246) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 46731190509587) (lf 6641611587432091074604) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813353) (lf 1022435875822960708) (lf 31339772813353) (lf 31339772813353)) (node (lf 843875) (lf 107764891746372) (lf 843875) (lf 843875)) (lf 3178833)) (node (node (lf 1288046537603203086) (lf 113261777895476) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 56630687899719) (lf 103364831592462) (lf 56630687899719) (lf 56630687899719)) (lf 16980484269) (lf 95666437472284))) (node (node (node (lf 7158066364012550996100) (lf 14228168788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9371909873022863589454) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 936831192174034966) (lf 14430150867) (lf 14430150867)) (lf 141304224719069)) (node (node (lf 43433863667727) (lf 1026938369496236060) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288702993) (lf 1022407285701640218) (lf 3288702993) (lf 3288702993)) (node (lf 14564384981) (lf 114359947477072) (lf 14564384981) (lf 14564384981)) (lf 3227941)) (node (node (lf 118207768879251) (lf 1144008871808434220) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648923) (lf 720654015100207116) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074083391570215076) (lf 17181409374) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 855771900802187414) (lf 9372080995515052818484) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5436416071) (lf 8117504219226196017166) (lf 5436416071) (lf 5436416071)) (lf 958563) (lf 126452763508764))) (node (node (node (lf 1630343) (lf 138547391594592) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 9372081013107238862932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762089264516544363790356) (lf 103364428546074) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358887615)) (node (node (lf 1187857) (lf 774706003769131038) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 124809335013468) (lf 12550824099) (lf 12550824099)) (node (lf 53332555767885) (lf 140750106181670) (lf 53332555767885) (lf 53332555767885)) (lf 3506485)) (node (node (lf 10805780631) (lf 126455380754476) (lf 10805780631) (lf 10805780631)) (node (lf 138551150149804) (lf 990879888347725836) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638257893) (lf 8117540284307098763344) (lf 15638257893) (lf 15638257893)) (lf 3539303)) (node (node (lf 12013887651) (lf 1144031961552699446) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 1044923084413141012) (lf 14564335817) (lf 14564335817)) (lf 134155586912434) (lf 11543085063))) (node (node (node (lf 1646737) (lf 10603446300) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 9371981942711529554020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 828759099197292592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293449)) (node (node (lf 14027202705) (lf 954849988058906654) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 1022424879364341808) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332689936415) (lf 936845485825196080) (lf 53332689936415) (lf 53332689936415)) (lf 3522875)) (node (node (lf 12550660251) (lf 11677728814) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 990896381022142476) (lf 13624713411) (lf 13624713411)) (lf 1958115) (lf 3375485)) (node (node (lf 1368103) (lf 1135009369001033786) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 972881983049498644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547829) (lf 8926265398)))) (node (node (node (node (lf 1204357) (lf 963883578881130574) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 139646433230924) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412365) (lf 140748227002390) (lf 53331750412365) (lf 53331750412365)) (lf 134155989614776)) (node (node (lf 42334217805837) (lf 6443073564) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 124807321649172) (lf 131404458746023) (lf 131404458746023)) (node (lf 118761685926038) (lf 108864403144774) (lf 118761685926038) (lf 118761685926038)) (lf 3162395)) (node (node (lf 83418980732527781374738436) (lf 7600869300864496861228) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511025036863824265240) (lf 140752723673156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 12752224350) (lf 1859747) (lf 1859747)) (lf 3424597)) (node (node (lf 88521357615255) (lf 9371900851529957670964) (lf 88521357615255) (lf 88521357615255)) (node (lf 118211393167559) (lf 972865489972428814) (lf 118211393167559) (lf 118211393167559)) (lf 7449927759) (lf 98965106622492))) (node (node (node (lf 565253) (lf 117656804655190) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 126457662455886) (lf 11745468587) (lf 11745468587)) (node (lf 1761491) (lf 103364831690778) (lf 1761491) (lf 1761491)) (lf 139104664395965)) (node (node (lf 96216999387275) (lf 125351037239324) (lf 96216999387275) (lf 96216999387275)) (node (lf 797232803100295312) (lf 1022424877887946778) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368537) (lf 140751985180760) (lf 14564368537) (lf 14564368537)) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 9371873825534146887724) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 1153002877862707212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 108203214782563847118798886) (lf 114361960742992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)) (node (node (lf 88521290481808) (lf 117653516156982) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286981) (lf 720658413683654676) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 139646903238684))) (node (node (node (lf 598057) (lf 15436128358) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 1144031961552781398) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237843) (lf 140750240301082) (lf 121510599237843) (lf 121510599237843)) (lf 17114710206)) (node (node (lf 3288473613) (lf 810734799445983262) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1022413883442593828) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555702301) (lf 891803991993270310) (lf 53332555702301) (lf 53332555702301)) (lf 3424567)) (node (node (lf 12416393365) (lf 7822230230848925761582) (lf 12416393365) (lf 12416393365)) (node (lf 140200551768223) (lf 6493992581253686394892) (lf 140200551768223) (lf 140200551768223)) (node (lf 1007725) (lf 140751447769168) (lf 1007725) (lf 1007725)) (lf 3457387)) (node (node (lf 88253503491431971867082756) (lf 15301640246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198019) (lf 846773496901402644) (lf 13893198019) (lf 13893198019)) (lf 8389566517) (lf 11678031918))) (node (node (node (lf 7379454317793767374980) (lf 11543085084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 972874287273410608) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260685)) (node (node (lf 1812127763) (lf 927828391100006430) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1022431476971077688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 1153040263674527792) (lf 69825364418591) (lf 69825364418591)) (lf 3522881)) (node (node (lf 15944730714125) (lf 139649654702126) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1153029266142167052) (lf 1613893) (lf 1613893)) (lf 1859755) (lf 3473789)) (node (node (lf 88858040197222780681601030) (lf 138550948364346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232238784527) (lf 8117450179329202356244) (lf 52232238784527) (lf 52232238784527)) (lf 8523800631) (lf 1105974)))) (node (node (node (node (lf 1335431) (lf 13825064965) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 16912449612) (lf 12416524455) (lf 12416524455)) (node (lf 14027440328) (lf 990895282181603350) (lf 14027440328) (lf 14027440328)) (lf 1007675)) (node (node (lf 81000834017453136398098436) (lf 13825064988) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 124805308399638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 12751994974) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 954862087049461892) (lf 8486313016404165951532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 1022435876628267088) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 140750777450566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424599)) (node (node (lf 105014166282391) (lf 9371909858729212428340) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023109831) (lf 1153018271159943182) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 113258623778844))) (node (node (node (lf 1613957) (lf 1144031962157006934) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 117661971955796) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 990879889287249946) (lf 1728659) (lf 1728659)) (lf 1153060609204125884)) (node (node (lf 113810124955787) (lf 15301640220) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 124806919094328) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832722075) (lf 17181179998) (lf 14832722075) (lf 14832722075)) (lf 3457325)) (node (node (lf 1253401) (lf 117659287601196) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 720660612170072076) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608413863) (lf 120959030509660) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 88521290481808) (lf 13825065014) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 828750302298963988) (lf 7047159881) (lf 7047159881)) (lf 679987) (lf 86870479077406))) (node (node (node (lf 1384583) (lf 16912449541) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 828752502127525924) (lf 121510599237829) (lf 121510599237829)) (lf 3416479)) (node (node (lf 10805715087) (lf 9371756724247253647390) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 1022424878559035428) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725718556701) (lf 972881984928546864) (lf 68725718556701) (lf 68725718556701)) (lf 3227961)) (node (node (lf 14564139161) (lf 11677384750) (lf 14564139161) (lf 14564139161)) (node (lf 1144019321196232862) (lf 1153018271025725452) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 909355) (lf 3391859)) (node (node (lf 125906229436579) (lf 1144052852273938486) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 7969822183543728963604) (lf 1663115) (lf 1663115)) (lf 2072821) (lf 98964972765236))) (node (node (node (lf 1812062219) (lf 1026919677798285340) (lf 1812062219) (lf 1812062219)) (node (lf 11142328842871013457958) (lf 124805308317708) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 65427317923927) (lf 103366442352696) (lf 65427317923927) (lf 65427317923927)) (lf 3260687)) (node (node (lf 14161191059) (lf 963857188119035934) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 124808529936464) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332690051153) (lf 104466222612536) (lf 53332690051153) (lf 53332690051153)) (lf 3227975)) (node (node (lf 1279072873654468628) (lf 102266661453876) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115943860034904068) (lf 720657313769357326) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8389501029) (lf 3383707)) (node (node (lf 1035920284480454790) (lf 963883575726948428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644899552838074382) (lf 140747421237268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17248985321) (lf 102263507648570))))) (node (node (node (node (node (lf 286727) (lf 12483354682) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 116554675683404) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 103364831658006) (lf 131405666967695) (lf 131405666967695)) (lf 17248887001)) (node (node (lf 10403045515) (lf 117653515976732) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 124805308334094) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511405016791359471638) (lf 114361827065936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277077)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 17181728958) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348688) (lf 7969876246530466807864) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 52228882915351) (lf 1135006070465986612) (lf 52228882915351) (lf 52228882915351)) (node (lf 1026937276495052932) (lf 720660612304289806) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315497005) (lf 3539327))) (node (node (node (lf 1335443) (lf 963886877416013908) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 963883576398102606) (lf 12416589993) (lf 12416589993)) (node (lf 14027391120) (lf 882787996645490710) (lf 14027391120) (lf 14027391120)) (lf 1711436586065690716)) (node (node (lf 1171471) (lf 1135023662652096540) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1022435872735952918) (lf 3288719401) (lf 3288719401)) (node (lf 12691760790363645214744) (lf 108862389338182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440927)) (node (node (lf 84022336846697872777953286) (lf 837764095133827116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 1044959922616074328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074085041039229124) (lf 140751985410136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145)) (node (node (lf 105014031999119) (lf 126455917625396) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489704943750) (lf 140750240202766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718383) (lf 6442680327))) (node (node (node (lf 1171591) (lf 1089632) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 126458065109076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 1153018271965249562) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884832141406)) (node (node (lf 7600842263877932630150) (lf 1144052852273938460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 124807858618438) (lf 12550840499) (lf 12550840499)) (node (lf 120960373571738) (lf 140750106165284) (lf 120960373571738) (lf 120960373571738)) (lf 3375413)) (node (node (lf 5972893717) (lf 1144008871808598060) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 882793497290637324) (lf 138551150198964) (lf 138551150198964)) (node (lf 1908841) (lf 1153035867104346182) (lf 1908841) (lf 1908841)) (lf 3424615)) (node (node (lf 12013838499) (lf 1035945568885194806) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 972865490375082004) (lf 14027399365) (lf 14027399365)) (lf 1859795) (lf 837764097616855084))) (node (node (node (lf 1646725) (lf 17046741118) (lf 1646725) (lf 1646725)) (node (lf 130304812884109) (lf 17046683744) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330671253) (lf 103365234393126) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 14026940557) (lf 102265185058846) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 124807321796646) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1153030368069730352) (lf 69825498701911) (lf 69825498701911)) (lf 3440955)) (node (node (lf 10671579283) (lf 116559910174766) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 140750105968652) (lf 1597507) (lf 1597507)) (lf 1941731) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 963872581281824826) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132727140365) (lf 103364025892884) (lf 51132727140365) (lf 51132727140365)) (lf 16980549845) (lf 102263507337270)))) (node (node (node (node (lf 286739) (lf 1105996) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 14362001484) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416623758) (lf 972865490509299734) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140753864818904)) (node (node (lf 13624369291) (lf 139646432886812) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 124805308383252) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 127555966599272) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 46731190542357) (lf 7895990184446622285868) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 1022438074846249028) (lf 3825655849) (lf 3825655849)) (node (lf 1876195) (lf 114361961513040) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 1288081172555055126) (lf 9298086853637220974644) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 56630687948871) (lf 104464343220238) (lf 56630687948871) (lf 56630687948871)) (lf 138554371768492) (lf 95666571690012))) (node (node (node (lf 106501) (lf 14227767303) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 13825212494) (lf 3154485291) (lf 3154485291)) (node (lf 1745107) (lf 990874387702579222) (lf 1745107) (lf 1745107)) (lf 141304224653533)) (node (node (lf 81604190059559036492267526) (lf 14362001436) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 1022408385213284378) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384969) (lf 140751448309840) (lf 14564384969) (lf 14564384969)) (lf 3260709)) (node (node (lf 118208171548823) (lf 7896134299634698403884) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276699) (lf 720657313635139596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 140753059151976) (lf 1892455) (lf 1892455)) (lf 3342687)) (node (node (lf 855771900802187406) (lf 102259682132022) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5973286983) (lf 1153035863346249742) (lf 5973286983) (lf 5973286983)) (lf 958547) (lf 1089564))) (node (node (node (lf 204817) (lf 139647037456480) (lf 204817) (lf 204817)) (node (lf 11068532859376786292748) (lf 1035945568885276758) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 140750106083354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17181958382)) (node (node (lf 1140973581) (lf 94568603549726) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 15235022942) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 990896382766972966) (lf 68725987057749) (lf 68725987057749)) (lf 3522869)) (node (node (lf 12416393367) (lf 9371981911925203976236) (lf 12416393367) (lf 12416393367)) (node (lf 105015911243935) (lf 87970326233100) (lf 105015911243935) (lf 105015911243935)) (node (lf 1049465172316979368) (lf 972891875030270032) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929)) (node (node (lf 8338730055520019054755) (lf 126450683084854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 140748226986004) (lf 15638077641) (lf 15638077641)) (lf 2007157) (lf 1144008872278605868))) (node (node (node (lf 1384601) (lf 810742494416699420) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 138553766936676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 103365905481776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217)) (node (node (lf 1204243) (lf 10603823134) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 124807187726392) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 1153035865627951152) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 12550627475) (lf 1135002771931267118) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 104463000649740) (lf 14161584323) (lf 14161584323)) (lf 1958091) (lf 3391869)) (node (node (lf 56628540153895) (lf 125356808634426) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 990896381559013396) (lf 1695823) (lf 1695823)) (lf 16443416757) (lf 9060483126)))) (node (node (node (node (lf 1335429) (lf 963883579015348302) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 15301640268) (lf 7046897705) (lf 7046897705)) (node (lf 101553310987325458780586000) (lf 855780696290361366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140753059381432)) (node (node (lf 80999653353768227677749252) (lf 126450682920988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1022424877485293588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972895731106496662) (lf 114361961283664) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244315)) (node (node (lf 83418980840614172431630340) (lf 7822230229749414133804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 1022431477910601798) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 127556101046376) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 88521357615247) (lf 963869282746941492) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393151171) (lf 990879888481943566) (lf 118211393151171) (lf 118211393151171)) (lf 7449927727) (lf 8925921308))) (node (node (node (lf 1155205) (lf 14362386518) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 138552290541646) (lf 11611234467) (lf 11611234467)) (node (lf 14430134467) (lf 104464343318554) (lf 14430134467) (lf 14430134467)) (lf 139104127525053)) (node (node (lf 113810124972175) (lf 786460) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318457409704) (lf 124805576917028) (lf 97318457409704) (lf 97318457409704)) (node (lf 977398781112287384) (lf 120957017243740) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 116559775957036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844155546) (lf 720658413146783756) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 108203214782563297027211302) (lf 140751448555600) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490145)) (node (node (lf 88521290481808) (lf 622646) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 675621314274443284) (lf 7047028805) (lf 7047028805)) (lf 974899) (lf 139647037456412))) (node (node (node (lf 79791760605869320014184452) (lf 15436144742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 8117504225823265783834) (lf 119311307530437) (lf 119311307530437)) (lf 17249067261)) (node (node (lf 5435957261) (lf 7600869293167915466782) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 1022418281489170468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 1153022671488221232) (lf 68725987057693) (lf 68725987057693)) (lf 3473719)) (node (node (lf 14563877013) (lf 810743596881182766) (lf 14563877013) (lf 14563877013)) (node (lf 105015844126878) (lf 846766899294666764) (lf 105015844126878) (lf 105015844126878)) (lf 892971) (lf 3285391)) (node (node (lf 88255274414894044227608580) (lf 15435874358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695947) (lf 1153018271562596372) (lf 1695947) (lf 1695947)) (lf 7852564565) (lf 11678048302))) (node (node (node (lf 1138699) (lf 1135001672419213340) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 9372081023002843512934) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 990888685782925360) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 10134659219) (lf 113260301500446) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 15235268796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364353055) (lf 990888681353740336) (lf 69825364353055) (lf 69825364353055)) (lf 3547567)) (node (node (lf 51129237069845) (lf 98962489393204) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412128323) (lf 8117504218126684389388) (lf 46734412128323) (lf 46734412128323)) (lf 1663147) (lf 3506557)) (node (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104501263) (lf 1153029266679037972) (lf 52232104501263) (lf 52232104501263)) (lf 7986798679) (lf 138547391594550)))) (node (node (node (node (lf 1597575) (lf 13825515598) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 17046683724) (lf 15637749927) (lf 15637749927)) (node (lf 114912791167120) (lf 103364160110614) (lf 114912791167120) (lf 114912791167120)) (lf 2072701)) (node (node (lf 774698310208405636) (lf 1144027563506122780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 124807187447830) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348821) (lf 17181425824) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 954862087250813060) (lf 98967589650476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1414197357163462698) (lf 990906273875329104) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 107598678076773038304280612) (lf 972891881338503248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473751)) (node (node (lf 105014166282383) (lf 12080382004) (lf 105014166282383) (lf 105014166282383)) (node (lf 7896134315035445444742) (lf 104466222268430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114718439) (lf 116557158711324))) (node (node (node (lf 122887) (lf 125353386082400) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 14227865684) (lf 12550791339) (lf 12550791339)) (node (lf 1744981) (lf 87971265757210) (lf 1744981) (lf 1744981)) (lf 1139544861982818492)) (node (node (lf 113811198697611) (lf 15435874332) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 12617777251) (lf 1466419) (lf 1466419)) (node (lf 14161633435) (lf 1153012775078117412) (lf 14161633435) (lf 14161633435)) (lf 3522861)) (node (node (lf 1677910037) (lf 9371909854331165917228) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021045) (lf 792721504743063564) (lf 139100906021045) (lf 139100906021045)) (node (lf 1071984270166999238) (lf 1044956072580546652) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424613)) (node (node (lf 10805772432) (lf 1144027563506122806) (lf 10805772432) (lf 10805772432)) (node (lf 13490512069) (lf 103364831641620) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 10604290078))) (node (node (node (lf 1646727) (lf 16912523388) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 9372081014206750490710) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237781) (lf 104464611803172) (lf 121510599237781) (lf 121510599237781)) (lf 3514795)) (node (node (lf 11879456911) (lf 837756396002263070) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1022438072698765348) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718491165) (lf 990896383438061616) (lf 68725718491165) (lf 68725718491165)) (lf 3277113)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 139650795946142) (lf 846777894411108364) (lf 139650795946142) (lf 139650795946142)) (lf 811051) (lf 3424627)) (node (node (lf 99517413531813) (lf 12482871354) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921869) (lf 8117396136133673811988) (lf 44535388921869) (lf 44535388921869)) (lf 2007269) (lf 1035926879268028468))) (node (node (node (lf 9597722763) (lf 1035926877187244060) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 1022418279878557708) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232775720983) (lf 104465953980472) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 127558584074344) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332690018385) (lf 936852088934760504) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 1279072873654468620) (lf 9371783757939645825076) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182403) (lf 720658413281001486) (lf 125908377182403) (lf 125908377182403)) (lf 7315693645) (lf 3408255)) (node (node (lf 1035923583082487942) (lf 113256140750924) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300615) (lf 720660612841160726) (lf 114912858300615) (lf 114912858300615)) (lf 17248985305) (lf 1026922978548154426))))) (node (node (node (node (node (lf 155659) (lf 117656670355532) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 14227767372) (lf 3825541159) (lf 3825541159)) (node (lf 1071971074416656582) (lf 104464343285782) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17248886969)) (node (node (lf 11476787339) (lf 125351036895260) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 124807321600014) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038389123694614) (lf 118759873577048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1022425980218163268) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 8117450199120411656248) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457359)) (node (node (lf 52228882915343) (lf 1144013269854945332) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404100) (lf 855768601125404686) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16980484325) (lf 86870344319004))) (node (node (node (lf 1597587) (lf 116557293027412) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 117661569302606) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 891795195900248086) (lf 1728595) (lf 1728595)) (lf 14020088513050675347548)) (node (node (lf 43433863553039) (lf 1144030862041055260) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 124804636852246) (lf 3288719377) (lf 3288719377)) (node (lf 12691792317210438467608) (lf 972891879459455056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490079)) (node (node (lf 84023517438318590189256710) (lf 102266124582956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559987) (lf 17181728862) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003074085041039229092) (lf 120958896291932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342681)) (node (node (lf 7010483411371519295630) (lf 138550545711156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 891790797853736974) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 9060483100))) (node (node (node (lf 1237127) (lf 786439) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 846777895350632474) (lf 51132995510293) (lf 51132995510293)) (lf 1720444884832075870)) (node (node (lf 7600842271574581174406) (lf 6641602572536254922782) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 124808529707088) (lf 12148170915) (lf 12148170915)) (node (lf 14094516378) (lf 140748494979108) (lf 14094516378) (lf 14094516378)) (lf 3391797)) (node (node (lf 5973155865) (lf 125355869110316) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198956) (lf 936836692819181580) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498697) (lf 972886377472131142) (lf 57731273498697) (lf 57731273498697)) (lf 3457383)) (node (node (lf 11476983971) (lf 14362001462) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 990879888884596756) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 94566926090284))) (node (node (node (lf 1253521) (lf 17046683655) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 1144052852273938528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134705007206549) (lf 104464746020902) (lf 134705007206549) (lf 134705007206549)) (lf 3227913)) (node (node (lf 11879587985) (lf 9371783745845017919518) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1022424878693253158) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001951) (lf 7969930285327948841008) (lf 53332690001951) (lf 53332690001951)) (lf 3473723)) (node (node (lf 102815008776331) (lf 963865984212058158) (lf 102815008776331) (lf 102815008776331)) (node (lf 4765294659) (lf 936853185493598220) (lf 4765294659) (lf 4765294659)) (lf 1941707) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132458639373) (lf 140750106034196) (lf 51132458639373) (lf 51132458639373)) (lf 16980549813) (lf 8926101558)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 786508) (lf 7046766629) (lf 7046766629)) (node (lf 1071970524325265550) (lf 990879889018814486) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140753864818872)) (node (node (lf 7453250302387237781643) (lf 12482723868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 792714904921833492) (lf 105015105904807) (lf 105015105904807)) (node (lf 118211661586583) (lf 17181409440) (lf 118211661586583) (lf 118211661586583)) (lf 3293463)) (node (node (lf 46732801187861) (lf 783720899605282860) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 124807723860036) (lf 3825655833) (lf 3825655833)) (node (lf 1892579) (lf 118760008024152) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 1288081172555055118) (lf 9371873829932193398836) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 98530627489893313900199942) (lf 882793497424855054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 98964972404764))) (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1144027563506270286) (lf 3959791659) (lf 3959791659)) (node (lf 14295916739) (lf 792721505682587674) (lf 14295916739) (lf 14295916739)) (lf 141304224653501)) (node (node (lf 81605370651179753903570950) (lf 1135024762163740700) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526761) (lf 1022418280818081818) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384921) (lf 990910676015480920) (lf 14564384921) (lf 14564384921)) (lf 3326245)) (node (node (lf 118208171532435) (lf 927836087681400876) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911211163) (lf 6051198665889813790732) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 990900782424096838) (lf 57731273252903) (lf 57731273252903)) (lf 3375457)) (node (node (lf 855771900802154638) (lf 12482723894) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7047028807) (lf 972855591146553358) (lf 7047028807) (lf 7047028807)) (lf 958515) (lf 1105948))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 14362083414) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 990896381961666586) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17181958334)) (node (node (lf 3288473615) (lf 95668115193886) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 127558583844968) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332555767837) (lf 104464745480230) (lf 53332555767837) (lf 53332555767837)) (lf 3359031)) (node (node (lf 14563877015) (lf 138550008840236) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 1044923083876270092) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 1153040265822011472) (lf 909421) (lf 909421)) (lf 3342697)) (node (node (lf 1351717) (lf 786486) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 6789140490831622602772) (lf 15638143177) (lf 15638143177)) (lf 8389566565) (lf 837765197128482862))) (node (node (node (lf 1646745) (lf 954857684640038940) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 139653278580836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 104465417109552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195149)) (node (node (lf 1543675923) (lf 1134993975838081054) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 124807321944120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364418639) (lf 8117540266714912718896) (lf 69825364418639) (lf 69825364418639)) (lf 3375425)) (node (node (lf 12550627467) (lf 126455514972206) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 140750240186380) (lf 14161600707) (lf 14161600707)) (lf 1958059) (lf 3416479)) (node (node (lf 30239724199971) (lf 9371972912422530613306) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232238784583) (lf 104463537520660) (lf 52232238784583) (lf 52232238784583)) (lf 8523800679) (lf 125353251864630)))) (node (node (node (node (lf 1138823) (lf 113258623926350) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 15435874380) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632502259728) (lf 1153018271696814102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1024123)) (node (node (lf 81000833945388945089052676) (lf 622620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1044959918052671508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761685827734) (lf 118760007794776) (lf 118761685827734) (lf 118761685827734)) (lf 3277083)) (node (node (lf 810731505810817156) (lf 7896017206044386557996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1022435875957178438) (lf 12416622745) (lf 12416622745)) (node (lf 64328477483045) (lf 17181425852) (lf 64328477483045) (lf 64328477483045)) (lf 3490133)) (node (node (lf 105014166282395) (lf 117659824472116) (lf 105014166282395) (lf 105014166282395)) (node (lf 127007486173379) (lf 87970460450830) (lf 127007486173379) (lf 127007486173379)) (lf 8523735119) (lf 102263507337244))) (node (node (node (lf 1220741) (lf 14362402902) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 139651802185806) (lf 12550774955) (lf 12550774955)) (node (lf 14430134419) (lf 882793498230161434) (lf 14430134419) (lf 14430134419)) (lf 1153060609204256988)) (node (node (lf 113811198713999) (lf 138546787385372) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457409680) (lf 124805711134758) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832787659) (lf 1044956070567280732) (lf 14832787659) (lf 14832787659)) (lf 3309863)) (node (node (lf 963857191877664902) (lf 9371900847131911159852) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 846779546229620890) (lf 846759202713157644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407277777095) (lf 118760007254104) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 10805821592) (lf 138546787221558) (lf 10805821592) (lf 10805821592)) (node (lf 5973352521) (lf 720660612706942996) (lf 5973352521) (lf 5973352521)) (lf 811091) (lf 954849991347306526))) (node (node (node (lf 1187975) (lf 1144040758115811430) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 126458199326806) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530389) (lf 140747823890458) (lf 119311307530389) (lf 119311307530389)) (lf 17249059068)) (node (node (lf 5436219409) (lf 7822230222052832739358) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 124807187562532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556749) (lf 104466222546992) (lf 68725718556749) (lf 68725718556749)) (lf 3522871)) (node (node (lf 12416458905) (lf 98967723868206) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 846767998806310924) (lf 139650796044462) (lf 139650796044462)) (lf 909411) (lf 3482023)) (node (node (lf 99517413499043) (lf 16912449590) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 846777894947979284) (lf 13893197963) (lf 13893197963)) (lf 7852564533) (lf 1144009971790233646))) (node (node (node (lf 1006739467) (lf 11677319196) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 139654889193596) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721043) (lf 96767761432624) (lf 52232775721043) (lf 52232775721043)) (lf 3211535)) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 124807724630084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913153249393488019486) (lf 1153042462697816112) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195205)) (node (node (lf 51129237069837) (lf 12080037940) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 1153035863212032012) (lf 46734412161093) (lf 46734412161093)) (lf 1071986468854513834) (lf 3539325)) (node (node (lf 783718705347707014) (lf 9372080998813587701818) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465414) (lf 8117504222524730900500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986798647) (lf 139647037456438)))) (node (node (node (node (lf 1204363) (lf 13825064967) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 1144052852273938508) (lf 11879653541) (lf 11879653541)) (node (lf 114912791167120) (lf 140750106050582) (lf 114912791167120) (lf 114912791167120)) (lf 14020088513050675347548)) (node (node (lf 79174300680324) (lf 963886874261880860) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959233624260750) (lf 124807321665558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 936856485370658884) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 1237015) (lf 9371756731943835041836) (lf 1237015) (lf 1237015)) (node (lf 1414197357163462682) (lf 124808529166416) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 107598678076771388835266596) (lf 990906279848018000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841)) (node (node (lf 87421577519247) (lf 1135006070466150452) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486430125394151096454) (lf 103363623239694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911055) (lf 117656670355484))) (node (node (node (lf 188423) (lf 126452763508832) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 1135023662652194900) (lf 11745452171) (lf 11745452171)) (node (lf 46734814781461) (lf 140748227035162) (lf 46734814781461) (lf 46734814781461)) (lf 2089087)) (node (node (lf 113811198828687) (lf 1144040757645852700) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691421747) (lf 15235252384) (lf 3691421747) (lf 3691421747)) (node (lf 14765670602) (lf 7231916400593078714404) (lf 14765670602) (lf 14765670602)) (lf 3457327)) (node (node (lf 3825410071) (lf 1035922479141093420) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021037) (lf 828750301762093068) (lf 139100906021037) (lf 139100906021037)) (node (lf 1071984270166999206) (lf 140752253861980) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457381)) (node (node (lf 2617548835) (lf 14227767350) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 104464343269396) (lf 14027399367) (lf 14027399367)) (lf 2007267) (lf 10604306462))) (node (node (node (lf 1187973) (lf 16912449543) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 15301640288) (lf 130304812916909) (lf 130304812916909)) (node (lf 134704738771141) (lf 990882088713158692) (lf 134704738771141) (lf 134704738771141)) (lf 3547567)) (node (node (lf 14026940559) (lf 86866519310366) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1044959919126413348) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353237) (lf 104465416568880) (lf 16980353237) (lf 16980353237)) (lf 3309881)) (node (node (lf 32437673631771) (lf 9371783754641110941742) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475295280) (lf 104466222252044) (lf 21475295280) (lf 21475295280)) (lf 614443) (lf 3506547)) (node (node (lf 125906229502117) (lf 113262180548666) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1153022669609173012) (lf 42336231399437) (lf 42336231399437)) (lf 2007253) (lf 12080685108))) (node (node (node (lf 10403029131) (lf 12080021532) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 124807187365900) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 990893083829436472) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)) (node (node (lf 12013723795) (lf 10603986974) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 17181728956) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555800657) (lf 1044938479991849016) (lf 53332555800657) (lf 53332555800657)) (lf 3342663)) (node (node (lf 1279072873654419468) (lf 954862082686812212) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 954873085387358340) (lf 855766402102116366) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315693613) (lf 3441023)) (node (node (lf 1035923583015338118) (lf 13825065036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858300559) (lf 855768601662275606) (lf 114912858300559) (lf 114912858300559)) (lf 17248985273) (lf 12482723845))))) (node (node (node (node (node (lf 286731) (lf 9060483148) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 1135023662652096588) (lf 7046766631) (lf 7046766631)) (node (lf 936862535504150670) (lf 882793497961725974) (lf 936862535504150670) (lf 936862535504150670)) (lf 17248755897)) (node (node (lf 13624270987) (lf 442396) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 1022424877082640398) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 120958896832604) (lf 119311441748167) (lf 119311441748167)) (lf 3211543)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1022431477776384068) (lf 3825655861) (lf 3825655861)) (node (lf 827491) (lf 8117540271112959230008) (lf 827491) (lf 827491)) (lf 3490127)) (node (node (lf 52228882882575) (lf 7896134304032744914996) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 792721504877281294) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 94566925828124))) (node (node (node (lf 1597603) (lf 14227767301) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 9298122896727891165262) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 8117504223624242528278) (lf 5839167571) (lf 5839167571)) (lf 1711436585663037532)) (node (node (lf 43433863536651) (lf 117654187327516) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288703017) (lf 124805308432410) (lf 3288703017) (lf 3288703017)) (node (lf 12691792317210304249880) (lf 990906277968969808) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 11543347244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559963) (lf 140753059471464) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003056068993060733092) (lf 140752253845596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277151)) (node (node (lf 720663361889681550) (lf 139650057355316) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4899528773) (lf 1153030365788028942) (lf 4899528773) (lf 4899528773)) (lf 974965) (lf 125353251864604))) (node (node (node (lf 1368199) (lf 1106016) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 936852086921494554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529118)) (node (node (lf 7600842271574514024582) (lf 7822194193255813709854) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 124809066578008) (lf 12148170899) (lf 12148170899)) (node (lf 1810525) (lf 104466222465062) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 10268893333) (lf 9371972904725949218860) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429913260) (lf 972865489838211084) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1621353596925313064) (lf 140750776680518) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3506535)) (node (node (lf 12013854883) (lf 1135024762163740726) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 87970863104020) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 11543814188))) (node (node (node (lf 1384593) (lf 17046757502) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 140748629737510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681)) (node (node (lf 14027071633) (lf 927828389892030494) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 124807321878576) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701903) (lf 8117504237917893689392) (lf 69825498701903) (lf 69825498701903)) (lf 3506491)) (node (node (lf 10671579275) (lf 117659421818926) (lf 10671579275) (lf 10671579275)) (node (lf 13356277955) (lf 972881982512627724) (lf 13356277955) (lf 13356277955)) (lf 1941675) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 12483035194) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100344827939109294114947140) (lf 936853186030469140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547861) (lf 116557158711350)))) (node (node (node (node (lf 1138821) (lf 139647037456460) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 138546787385420) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 87970997321750) (lf 1712209) (lf 1712209)) (lf 140753864687800)) (node (node (lf 1155085) (lf 116553870311452) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 103364025933844) (lf 105015105872015) (lf 105015105872015)) (node (lf 118761685926086) (lf 107764891516996) (lf 118761685926086) (lf 118761685926086)) (lf 3326231)) (node (node (lf 83417800140907063963435012) (lf 810742496027377708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 1044959921273897028) (lf 3825639449) (lf 3825639449)) (node (lf 1859779) (lf 120959031279708) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 1288081172555022350) (lf 116560312827956) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 98531217821735768226848774) (lf 936836692953399310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735143) (lf 98959536390151))) (node (node (node (lf 303109) (lf 117656670437462) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 125358150811726) (lf 3959808043) (lf 3959808043)) (node (lf 14295916691) (lf 828750302701617178) (lf 14295916691) (lf 14295916691)) (lf 141304224522429)) (node (node (lf 81605370723245044590043142) (lf 1144031961552699420) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 124807321698330) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564368585) (lf 118757993988184) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 711652314142883974) (lf 113261241024556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855787295844221098) (lf 846758103201513484) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 108203214782563847118798918) (lf 108864402604102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 855771350710796430) (lf 116553870311478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5436416069) (lf 140747018584078) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 138547391594524))) (node (node (node (lf 598041) (lf 1144039658134208519) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 1135024762163822678) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400518164) (lf 104463940173850) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754603065534)) (node (node (lf 5435957263) (lf 6862999530218191224862) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 17181728928) (lf 1482805) (lf 1482805)) (node (lf 68725987057741) (lf 140750240399398) (lf 68725987057741) (lf 68725987057741)) (lf 3408183)) (node (node (lf 10805780629) (lf 139649520484396) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866527) (lf 140748226920460) (lf 140200551866527) (lf 140200551866527)) (node (lf 893027) (lf 990906273539784784) (lf 893027) (lf 893027)) (lf 3359083)) (node (node (lf 55528894341157) (lf 138546787385398) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 846766899831537684) (lf 5302231115) (lf 5302231115)) (lf 8389566549) (lf 95666572099630))) (node (node (node (lf 1646761) (lf 963864884028997660) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 138553901154406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 936845490254381104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 1812111379) (lf 7896134291938117009438) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1022424879901212728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641437727) (lf 972874282844225584) (lf 52232641437727) (lf 52232641437727)) (lf 3408193)) (node (node (lf 837756402512576650) (lf 138550143057966) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 8117450174931155845132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859787) (lf 3441021)) (node (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 140750240251924) (lf 44535523106831) (lf 44535523106831)) (lf 8523800663) (lf 1089590)))) (node (node (node (node (lf 1204359) (lf 113258758144078) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1144040757645852748) (lf 11879653543) (lf 11879653543)) (node (lf 12396644407632368042000) (lf 104466222333974) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507)) (node (node (lf 81000834017446539126980612) (lf 113256140750876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1022401787874983958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211594469526) (lf 120959031050332) (lf 118211594469526) (lf 118211594469526)) (lf 3375389)) (node (node (lf 954846693886673028) (lf 810742497369554988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716906541208) (lf 124807858077766) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 140750643232836) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 88521357582479) (lf 9298122882434240004148) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023044291) (lf 140748226936846) (lf 127008023044291) (lf 127008023044291)) (lf 8523735087) (lf 8926101532))) (node (node (node (lf 1351813) (lf 1135024762768031830) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 9372081009808703979598) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 972865490777735194) (lf 1728707) (lf 1728707)) (lf 1153060609204256956)) (node (node (lf 96217938911371) (lf 139646433230876) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318457376912) (lf 124806382223408) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832787611) (lf 140752253616220) (lf 14832787611) (lf 14832787611)) (lf 3375405)) (node (node (lf 963857191810515078) (lf 963864884700430380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855786745484361882) (lf 675616916227932172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407277777063) (lf 140751985426520) (lf 131407277777063) (lf 131407277777063)) (lf 3539297)) (node (node (lf 10805821584) (lf 963883575726948406) (lf 10805821584) (lf 10805821584)) (node (lf 7047094345) (lf 792721505279934484) (lf 7047094345) (lf 7047094345)) (lf 811059) (lf 86870344859678))) (node (node (node (lf 1253511) (lf 1144040758250029158) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 792723705108496420) (lf 121510330785941) (lf 121510330785941)) (lf 3195139)) (node (node (lf 9731956877) (lf 98966650126366) (lf 9731956877) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 124807321780260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51132995575837) (lf 140750106263600) (lf 51132995575837) (lf 51132995575837)) (lf 3178809)) (node (node (lf 14563942553) (lf 95663954509870) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044446) (lf 846773496364531724) (lf 139650796044446) (lf 139650796044446)) (lf 909387) (lf 3359091)) (node (node (lf 125905692565667) (lf 17046683702) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 7231952420594004721684) (lf 1663171) (lf 1663171)) (lf 7852433461) (lf 1144009971924451374))) (node (node (node (lf 1812045835) (lf 98959670804508) (lf 1812045835) (lf 1812045835)) (node (lf 61026184060967) (lf 124807724097604) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232775721031) (lf 140749300826160) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 12013707411) (lf 9298113863140357341214) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 114361826566224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690051161) (lf 140749300285488) (lf 53332690051161) (lf 53332690051161)) (lf 3162439)) (node (node (lf 51129237020685) (lf 1144013269854765108) (lf 51129237020685) (lf 51129237020685)) (node (lf 55531042086981) (lf 140746884366348) (lf 55531042086981) (lf 55531042086981)) (lf 1941613) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 954876376337989708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 1153035863748902932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986667575) (lf 102263507484730)))) (node (node (node (node (lf 1335435) (lf 13825531982) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 116562057658446) (lf 12416524453) (lf 12416524453)) (node (lf 14027440272) (lf 104463671738390) (lf 14027440272) (lf 14027440272)) (lf 1711436586065756268)) (node (node (lf 94567463469188) (lf 116554675683356) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 1022424877619511318) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 990899680899203140) (lf 53332287348761) (lf 53332287348761)) (lf 3359007)) (node (node (lf 47832447000599) (lf 94564442882092) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357163397146) (lf 1044959922079203408) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 130307766132933) (lf 114361826525264) (lf 130307766132933) (lf 130307766132933)) (lf 3211609)) (node (node (lf 105014032031895) (lf 1144013269855109172) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466154191170060422) (lf 140750105985038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 117656804573212))) (node (node (node (lf 319495) (lf 126452897726560) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1144030862041153620) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076869) (lf 846766900234190874) (lf 51133264076869) (lf 51133264076869)) (lf 14093884496544902529118)) (node (node (lf 6420178585566483398790) (lf 16912449564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959857203) (lf 15235268768) (lf 3959857203) (lf 3959857203)) (node (lf 14765670554) (lf 7231952429390097743908) (lf 14765670554) (lf 14765670554)) (lf 3522863)) (node (node (lf 5972893719) (lf 11543511084) (lf 5972893719) (lf 5972893719)) (node (lf 139100905971885) (lf 103364831576076) (lf 139100905971885) (lf 139100905971885)) (node (lf 1044962122311188646) (lf 17181425758) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506533)) (node (node (lf 11208532131) (lf 1144030862041055286) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 882793497827508244) (lf 14564270279) (lf 14564270279)) (lf 2007251) (lf 783720902088310828))) (node (node (node (lf 1253509) (lf 16912539772) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 15435874400) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 90170691665956) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 10805715085) (lf 10603642910) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 140752723410980) (lf 103915996995749) (lf 103915996995749)) (node (lf 16913244372) (lf 140750240481328) (lf 16913244372) (lf 16913244372)) (lf 3359035)) (node (node (lf 10404098780955983101962) (lf 11677564974) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 2621496) (lf 936852085981970444) (lf 2621496) (lf 2621496)) (lf 109412288176133264657432618) (lf 3539315)) (node (node (lf 6641602578041397330052) (lf 9371873833230728282170) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 104466222317588) (lf 51132727140421) (lf 51132727140421)) (lf 2007221) (lf 1135006071070359604))) (node (node (node (lf 11476770955) (lf 5100716060) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 1022424876948422668) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 140749837697080) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 14161207443) (lf 1144001175227203614) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 124807724646468) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12986944728738600517712) (lf 140750106329144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 1302559) (lf 963869282075770932) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 8117243010447808053262) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389501005) (lf 3473791)) (node (node (lf 1384489) (lf 1144027563506122828) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 792721505414152214) (lf 131405666967751) (lf 131405666967751)) (lf 16443580633) (lf 12483338298))))))
set_option maxRecDepth 524288 in
private def p26374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a6f4c38b0a65379e3aa87509bcb0b0418d4323845e0b041914d578856355a31fc6170c7d378e2f186349bc31de43b446bd8eaa1af26efc1f50b3e07e26eec0530db6199e3a986668a6f0d9c1ce4285808e14dc14281f685ef00dc10a81bf03c50bb617685c105ed376e07281ba813700cc12d809a9bb310c425f4dd781f203dc2e44dd585860cba6e9c0350bba177c08d4dd18b8e123a6e7c03502a201c26e6c53907821bda6e5c1bf03c137262ef82f09b8f142c287837e9b8b085c10a82668def011c37b4c578422083462b4dc381ea04526e0c3530b460d5a630c0f502a2045262cc06900ce015437bc1f9004e0e7a104cc6118d21bdc1048c589b7f14342e44dbb8bbe0bd26d5c0df0361367e019809a8d4f1d9c3534c69842a31a26c1c155037131a602381bf03f11bde63d8c6918c20a04023821703f51b863b286f68d431b843b686a09aeb02a40c64d718b0a178431b4d618c2e17c43234b35879601c2518c54f0c4a28563b4865f0dbe1d5c18d855b0b75153e2a785530b760c6c3ad87630dc525b60798118883f01942594229917635d44818a710c2e274c2f8822914aa138c321877b0cb21b8420f861709c6190c3bb865f0ed22cd45378d830e5a36ac26e8a430d2f126c280441f82b605a44f782c1063908a65388d75120622ec4e985f10c2e214c42884311b7608a46db815b02c6059c0b4841f13de12f416084c7063a1b7c370865f0cb21a5c37687691ac21dec0bc835f166a190c0838305060e29bc27389a31aae28c45218a15072625b401482c505e108a645d8a710862274c2f886170452190c3bb865f0e5a123c24c8d830a0108a65388d75120608a445d84e71ae2367c51883550342107c6dec5a5081936ee2188dbb0956123a6ddc391077a28c453884e700da01a40dd8ca9082228526dcc16302ce00a26dbc4311ade13146d9c3d7073936863bc86de9b17185c16085f10646361c320441f87a612e450a8a3109a2139c2088d4f08331064034841e9b07134450a4d7988220f3c1f44d618c2e1da459a85d914dd2cd62698d789607171c2624949847e09040dbc1b7098908a66ba890314e208a4376865f0dbe1ddc4a48d9f1ac1252630b815b02d227bc6d0831d0ab216cc32042299aea240c538885310a2362c4a4816302ce08a427384e3146229542188b350caa2c0c68a8c9b068606442ef85c9092e0b146bec39300512cd61148a7109ce28c41e98b35098e138c52a84311aea240c45d8d8b13de25240ad861710a2355c5218a1512da32040c88491092e055c255839303760df406f80e71af734245ae83e11a1525b66be86df0cbe1a5c0bc817b021a02446bd422994e235d44818d8b13de25240ad8361053e185c6c18db314de25b41148d111afa1b8432c877b0c8a32642c681930531252653889491b6d368e20885029293368c4a48d9f1a2218bc69c4db794e219544a4cd9f1a7d08a65388d751206362c11882290caa0d1468a42298462252411e85730ae215b445d88510452285404f809116d9362e0b48d8b066e08ec4b68db51b16252411a83369b6b0a841b04db38c2e165c11786451b0e0c7a6c5c2c31b1536c6183835e9b5f0b0c17a4dad83520a1c0d34dab898212fc1e9842b086228545188a4314aa10446d4c49b09fd148e28585229b4f159c31d4da58d121d8433b4da3898e12fc2158a150992290a6d0c61706360c7c2d9815b0c86367e27384e3146235bc52a4d9d8c2e05746cdc22d063d36663c183610de319743784d979aca1cb26baca711aea13ac0bf81b519113656090818a9b27188c2a9831a9b1f10c46c6c3d3097936261e984c49af3188c2bf8a149aeb29c430b8d7913de362432f86ed0ed236345378d751b1d364621584c29b1f188431185d10b02268c19c89489b1b0cec6c5c9a306be0c1c4e94d898eee29c42758d618c2e35826bccd7914de362445d4d838c2e360c32f87691ae61b8432c877b0c8619142d3854d0c3d35ce18e85ad1ae53626275861702ba134c6c1865f0ed218842d385ad0c860c746c3c77b1b0b1db43704d838c2e1b7c3bb831d0b66190a6bcc6171af21b7c370865f0cb21cb4350877b09d6185c32186450bde165452a8a31117605740c5811d08620f4c24884bd1b03126426385009aff0afc18d4d799af235f618f831d045a0afc6bdc949067e268a6bcc15d117535de20884fe9aeb134c45d4d73863e154c30f47098ce61d943844d7189ce138c5188a5502d235be1e98d6d886213126b5c2c903f135a61b383bb0bb617741c04d678dda35963bc87769ac7178c31d4d6193a6357e2f886429abb196c3c0422990a208a44f7823b0aea1624315862d142a2524533816d02d206d445d809f1ab7024459f4a678986171c19a428d812205ea114c61714be0a3432c822914290a3630b8a5f0dde1dec1468b350c8617bc5334b55886212f259ac4e314cf12f42188a54851b2144317862b0aea22ec50a8231047a252404f835f01222cfc5ae81b5051a06645aa89d305fa2cd2114c6e114ce18ac2ba822906360b044e94a678e1e1b8442988511ab616142c48a67129208b418f831b02b616b42dc84c3085610c45218a5509360ddc26484469ab715d41148239047a0c7c0ad8d59898606de21b8439005106d60da8065036d355e26e84bc9aab13841e7838b07e9354e032806b0571) (q (ReplayFast.packedGroup 6 0x1a6a395c7550ea11b1e3b186c68e231d8c38846eb8dd61caa3a5c6eb0e991c9637587248dfb1bac37e47298e521d2a360c7290d811ad639486b4801b1d9c00646f58ece1bd2357c7650d5d16ee3af85ba8cd71d742dd46698eae16ea029c66b00a5198e33480528cc3198c02946578cc2014a006c6570019385e30b8e168637186418d431d8c320c72190c6190641189630a86248c471854311451b8a0e146a28ec5070a3936ce0248db287f701241fd4e63808a398a71dc0431c7511c602484709bdb011c6f64285842e0a126efc0471bbd026e070809a9c07142c7014537809214da6fbc2351bed120602284809be716546f94dcb842a372a630c03518c1373610d8dcc9b8700d46e141f5808e07d20fbc04703ed07e602381f883fb011c0fe439f80920e7a1d1c04907450e76024839c873701241cd43a180920e820fdc04703f5078601b81e09ad7011c6b5409f8066027a04ec0330139072e28881ca86df143c1b74119806a046208bc035022d045601a81148187010c06140c78086031a2a0c50d0a8125b601a896c826301140984133808a04ca09bc045026d04d60228134818b010c06240bf808602fa060c0430181028601980a0825f0114097411b806a046a292c50b0a49149e28585268a7f143429f453d8a1a14f229dc50d0a75077e01b81de83cf00dc0f341e3806e078a0f2c03703c90dfe01c837e86fb00e41be438380720e0a1c0c03907010e1601c83848a53142c29440878086021a02cc03700b11d3e023874e9b8f00e46e34d69807235a275fc5610c9535764b782a112990db61cf850f06da1722383cb33176205c45fd46478b9204143234433886610d401446478ae215bc0468df487ef185c2ca83f70c8e3574383408781ba0ff404343fb87f636ca75ec5bd0c15021e04380c09d77010c02382969d7315f40e782489d5b3ab402484949d6f14442b881e304d13ad62488eb38b7e183a758c5dd0952183a757cc9f0a2e3172730c02107aa3982756c49509220db41ce4eab87aa02e40464ea982ae06ea753c14d0296183a752c5c11a63182c3068159062d34be2ee842b0b91016602c801903c530d65a08bbd02ee325a603cba11a620fbc6974b8d971a301c0c08c349c7b30e46068181172514c628485930bea14c23b5ce3d0ed514c60f785309d4716fc244860e9d4317342bc861f8c2a187a74fc6150af2173430f8e9d8ed61db4377835e8d731d5435c4e9b99862f941688cfe9d332a2c53c8e9782e22a9a74ac38b162d3a4e182835e9d2300d401b85df1b5d3a3e6168bb702e22cea746cd6706bd3a2e1178de48c4318543104d7f845e35fa6f0cbcb169e05c461e46df9bc21b7a382c7550e093a2659f817118613a1e01a803300722efc5a1817118693a1630a8e070c3d3a0e24385c89d03017c73fc05d037539f616685c89cf71864117831a9cf308b46f24e71854239c273bc2bd060e0bfa73ac6bd0dc9399e28b8b268133014c73380989ce736843764da9899236a2738c22b04f139be26f8d8e9ca312a4247473d8eaa1cf2332c7610cca014a20ac4151ca2014a72bc0531cae074239dc73b0ec61dba736ce5f1cba183a735c71d0d0b1d943424e5d82aa39723acc76d0eb216ea734c71f0cff1d9c33f4e678cda198a732c0ed0249398e0a6812e9cc30e7c20646d18ec61b423adc7630eb616ea362c76d0d891c863b087208ce71d94339466d8ece19b272fc1571cbb03940384e5b8792182a72cc0e700e1395e35386629cab36143674667894e014c33387229ca339443324e538e4239463b0870a8d531d843544e4f9ace0d72726c15900e111c6218836d073511a623485bf08e1392e2d086509c9315ac3284e478b02188a71bc6191abd379e2fb8e369bc713746f1477781ca06e238cc7630e311ba637986e88e8b1d543a2455f8abe379c37246df8eee1b7c320c6170c8216cc18d4e459b421da26f2c6191bc9390e074842300de0ae2720cdf50ae938fe0da8ace8dff1bfc71ec76d0e5d37a62848de89c77036c0604e398ade170c2614e3782420c0a297c38b0a5d38d62688583012235e2719c3c700e137fe6ac833514ce0b246ff46918eca1a42718c66700a535662b9823f0482356236cc7610db11b7639486dc8ea31d442af4e2f824202a40c74e2d8c2a17bc3214df98b8e0b241658df9098938ae19b8e298b8e0b241658dfd9bfa1312713c42b0979196632c876a9c4b08ec2ba4e23817a1022710c34d1c1d387e37683609c3b32cc3178cb8960705b41ec8b031c35191630b86449c3709040b683349c3301a403681b29c2f16543224e15836a32e2709c6150b020a8431183611c231dac3b686ee8e67048460f465b8cb61cca707c5a30ca138360da8cb2890303ec09b442f89361202216c42d085e00a215ac34f0ca10ace15a8067056518762bf861c9c17165c704c6170be219021e8c3d507a200a230ec6170c3a381e35f8e058c2e17b42c786408a67142429946278b9e189a701c21b042a14923a7c50d0a2207da32fc65f0e9e157a700c55f0ed21de43a74dff859637f61ec8df89bf7022c0b58df987ae00a26fbc33d0b12099a140c281056d1d0e3a1877c9beb143c28880289be717bc276863e8e031d543804df18c2e19026f7c50b0bc216142924ded838e07f26f5c1691ad91afe6f087768cbb197435f47438ec6) (ReplayFast.packedGroup 6 0x174430f4fe78b12179431d445d896617742e4445388a611742e44fe3827603b40c381111fc602b228fc51f06fd3f9622d845509793f8e34086769fc314841bf4fdf820217227eec40108413f6e07681109fb3070c0f14215842a07d27ebc10f000a024a7eac5db0a493f4e033854a9fa303d408b441d81ba10727e7c0ef02e204427e6c07d01393f2e03a80ad012a19b433a4fc9821e3e4c0924fc788b6045a7e2c0f102be049434486929f8701ec06b80c08c8318647e0872b0dca1dfc3204fc18b5e16dc7dfcdf11b0e0c6a7dec0e301393eee10e81e29f730af418382d29f6f173c26586209c6700e47194fb586aa02f41ab45b38b660c6a7d9c07901593ec622081108e53198c39485469f5f10c42484fad8b02173c30f4fab88661242082c105005128c61dd8a309f5306f40e84fa784ae07826bac22f1aea1a8418f4fa58c8a365c2814fa185863c5619a8f1506613dc611a8fa11ee13e8e0a9811a9f43170419a4f9f812205f27cec2cb06691afe35f86209f37126c086844b884e112a7ccc0df01413e5e0a481349f2b043c7c9c67f0d0d3e462ce85749f1f035c0504f8d8b2e18fa7c5c18117153e262eb8f87860e0af47c2c10d05a93e0e2088a0a9f0338446d84f7f8b961882768c5cf1da114762bd851c9efb019415b4f7b84760cda7bcc59712d13dde5238e03134d3dd609085f71ed93dce39885009ee3162419e86369edf03ec0984f6d860e0af41804f6b93ba10444ed4f698bca3d9e2c486368bd717ac2e44f6580ca045a7b1c10d11813d862d9863e9ebf165c3224f5d8b9e18827adc5e50c6d3d6611885749e8715fc7a1451d86ee14727abc981082226227aac3290b913d4e64d832718793d4631286bf0c853bde2ed8ef69e9f15fc5064f4d8ba2173c4c74f4b8ba2189279cc2c11e713d262fa85f714a93d1e0a3812e9e8b07742924f438b02249a7a0c5090bea1d6a79fc2fb0eb53cf62e886208cd319a43b44f3b8cca19da217c1210bee109c2174f39857a25e279bc57304d53cd6160831c9e63053409a4e5d8d9616ea6fcc21903f5237e033806b03651a7e46f8e5d0d3e37e44e684eb0ca6275a720c16d02d60cb47204df9910e37e434f89b309ba27340da84d1196537e64de869f1cba1fc43f789cd1366132479889d70bb23c7c4e28431036a2b2c6598c990b9218bc1ab8b03065637e2798c69f0ca63972795c5dd08d53ca6150835c9c1b10a4235469f9c1a275446f89cd0d3e10ac25e8f2b07a626e420c89b30822133c6a7469f9cba19544ea8e0d136615fc46f89cd110e10ac26381b50c461da434f8da11e62139427489c5137212a46b78f29086a12441e985a1014603ec204812f1e6701942114f319596322464c8d2f05760c944d6815d06393cbe2798e1684c309842ba4f2d829204ba706c4df13aa26f446f89cd1e56132c7064f2b89ca13a44e28d8f13713ca62188d6f0922056c08e81889e4f0774792c5870a513c8e2d285749e43109c2234f1f8bde126c78ec6431b2e140278dc32706ad3c6616185c89e2f173c24d86210ed71dac2804f1584760d6a789c5790b9a1892788c2351ba93c3e0aa80709e1b1a6c0bd4e5d91be273472e8e149e17355c2b28de29e130dac1be4f078b36192a782c5810c3d3c0e0da8c9a9def152429f4e03821a05e229fc53b0a7e15842cf8e031dee07d2780c42b08cd3bfe35f861e9dfb167c29d4efb8386077a77cc7150ee53bde0df85249deb0d9c1cd4ef39c8a0c72389c57b0936174c21384c906ee111c1f387010e253bc60ae8e46816308f405882989ddf086c0fa443580da12ac1c884349ddb126c6a54ecd8b0a3b32775c083017d3ba62ec8d93079a183a773c0fb1dcb052c0974ee3844e152a770c223062d1ad633186b503e13b7e14c829b047207e276ec15102293b6e11d832e9db30afc18e4ed7859a007c0b74ed58106031a769cdd7022914662bd85189da316043124ecf8d0a195a766c5e10a453b2e04180c09d93159431a4ec781f605ba762c3d31aad3b0e2678ec18afe188a75bc5a30c9539962678e618afe18923aec4110eb9391e1178e469cbb13ac27489d70ef226e2723c6251b6f391418f4d9b81ce06ca6c9c5d90c1935fe112854a9ae712446afc0fb025d10d624a848f086a04ba28cc3770a310c8611783209aab036c06244078ad6101a518c367073d1de62d0864a813300ac04c476d8c2a28c23b3c6151b251d962858eb68aa30054730454f8aa2153a3b1c6151ae514be2f9852e8ec3134c643475f809236da3aec5911aa91d5e30c8d7e8eab00f47324753844639723a8c6191b351d3630a8e468e73052c18b47358c2e357a18fc619063d14662838518821f00b408741d1805e074204bc02b012d024e0158092812b00ac04a4127807a049a092c03d0249048e01e8122822700b408940ab807602aa056c03b015902be01d80ae83e300fc0f8437980620de20e9c02f03a504460168110871b01041c6438f80820e3a321c6170c851a663b686988e1f1db438746fb8eda1ce2334c7790cd11b363bc86cc8d3f1de434f46b38ea61aca355c7530d5519c63a986708cf31d4c33c46f98ea61bea358c7610d611a263b086888d031d8434046f38ec21be236ac6f30da91b2e37986ca8d771bcc35d469d8de61a7238ac7350e291c0e39a87028d4b1cd4352469b8e6a))) (q (q (ReplayFast.packedGroup 6 0x1c288cc07922313f2e1f18fcaa29f18046eb512b81b244aa8a6ce310e46129220dc3c90835452e0c0815e84df0f1c1be426584ca159c1374fe1878e3f828a4c1572219451e29c81f8a12b0f041cf41df83be42540f1514581be02728a1c36707760df204ac0d307c202528a0c3a9071944fe1138070a27b055c89dc0d90371441636e868ca1f704ec88290fa9edf06447b7513980ea032c0565137a05604c289ac3bf073544ce07d8132a26311fc1c6512f9b4a4452327c5a10c9d44b607a8fc69fdf01047f7512b8022005c038512983860b326e9cdd3022d449e6eb811685cf0b9c16d85c89faf19b47eb512580ca019c16c8316a24704546e9cdd31bad448622c837ca23f354c1188f7ca23b167429e511b85ca318203fc07f010215d288cc3ef0159445e0c08275015544560c08fb2a1f300b487c511383423baa04bc07507c2025a888c5e30c71443e0a68f6ea21b00cc06f807087fb0ff420185749fcf0f242114e4f8be20c1c7278df086d70cfc7f3428b86d60e0a13fc27f051615d2885c0ef05a2043a884c027072a07da734c1111cd212827e3c1531f8d107e034841ea20f10a425485dd08d944167c98110966b03a459a51038786118c1be510184ce09b4070809ca1df15c428585111cfe027403380e103c6099a871c0831be942a686e90a89cff15c4881478d8b1216f43c685710b8a440473f90e321de0bc273fc57121ee39fa881c26d1f7609aa880c78d157943fe2969036a1fb04ec87dc0ed024543961e49014963f439458783af163d43e67188683022143de01b803304d943d603b80929f77142c2888fbaa01301b480450f3878a0dfa878c14701e6045a877d0e9029e376c13550ed829e06ea875c3510ca143a60a780df0375439e018802f15b143961db83b3160d395e0de8e569faf19fc7eb50e382aa06ec07280df04d543862318382a1bf036c14382b6a1bb005402a809ca1b72b1c56584fb158943663458124a1af052486ac1990361434e0a7811a82f30c740bc869b0dcd434607a8118a127051c84950cf8a16144485b4af19b421b0a53dcaf115de0f8453d4aa9803a0272544caad15520b4454450cd88020e72865c517158143262e18490a18b143428881f8a1772b248628ac69d03142c288822103c51e36851862f067e1624740878ca143142c287845907013a0602e90a1159d1e362c4833f214618bc3c68ace8f2309d4155478d9d0242ea3c5c78d0f2201c23c4c7890f1601c2863c3c306fd431627e8ac4a15700d485550c382a2046a860c3c3217942fe3bd8d85063939fe73f85bd214242fc0dd90a7a14e184285fd0a11d5142ce5648a7902ea05dc5539085151539fe85981551cfd42f60718422a17716f48598ea90c1d396e2de83cb1cb542e627688f0a16b059c85a4e9589e6288a41fc5690ade170c28680450086012441f8497081a20c474a8816a16f087c0f150b582c637d2590cab915660b445454aa5962e2c8423e8aa4a167428480650b182b642be2b785c3098942b61138316a15703d4854c07d1be9429e285850d214b01b4035854aa14715bc2e184bca143019c07280df0ec9427e03381baa13b116c7d14e9589da3a5284dc5e10c7539ce73c8e7306c13d162f48f44a133128c37c8722a12f071c16650958b0e148a849c0f3022942461e98408a11f12342e4508d843207e2845c0f3028e04ca844c5390c15421e0708d9e865f0b2411f832e9ddf053c08a4c3f8a823bbc29d4bcf987e2d4c0b88bcea10b054c6e150838bfa1722840c0d91dd506be0228043035d41fe0b48e2920f541f64a48334a0f705a419b89498ae6252283cc0e51d511a5633c86948bd710a42f550778bb218da297c5090a5d41d60da8c0ea0e7168415a50718932123a837cd2f09bd41b62728121181d41ae0a58134a0d306d465450678b4235bc19586509dff3bfc6f8506583aa410a831c399091d41862c3826aa0bf0f3c1fa505d9bd605a42b98336a0b713746b150598dd21e0c6f8505782d2362282acdf10ab20c6a7dccfb9057a3972829cf0906fa0d9c247473f8e061cfa828c3c706fd413e2a48610a09b194c3bc504b885612fa824c22d0635411e1eb837ea0870b0c82150458d4a062a821cdaf05de054408b50419aca37c281fc4cf0c4540f62698622a0770f4c7135039886217227a2c5871e89189e2658626a06f08a452f50358a6207bc3a486d5060540ce20c842301ba103207fc0fd01fe17fe2ff85c89f9705d40c08fca8253008c00e81291f5540c66eb9018a05f0b440e8502d826640ae07f80fd0b9140a603d80d70139409e1c690258dfa19ea811c23903e6167c14a502188b64062719ce330cad407e221901d81da044a80dc2c5062d40660a78116a02f161c2924e338d0a1abc09181f102fe09c405f46f582aa036471945138796108a1bcc66d0dea025c1bc82450a26079a205c5e90a51101e203840a8d83166c32842ab8cc61b04155501581d2108a809c0e308413df60358f7ca023048c00581f0a01f1774306500d82aa06ea805c1950c99402603481baa00f168c1a8864ea00b039c210806d0375400e6d090018dda0d7a7ffc431091d3ff6037806708413fee65c8cab09f232da7fcc0fb1cc53fde07282b71feb01ac0dd4ff381be3aa27f8cfa3022e177c6eb4fef875a19927f6c0e908423fae03782b69fd3) (ReplayFast.packedGroup 6 0x38962d18e24a49f05b40b58df4a49b0b0c8e84feb80d23faa925c15d063d49266948b9f030e3072914d229066d47461a7816923a1491e11791871bc91d669118758a48b05746184f9581da04ec7ca4ecf9d9e0492921c3511c95469e19d91a6a48346fc61f4e5d857a39747c3523f82ae06e291ec59b0a753d662c4878d1eb1346e68d862f1a9148ee1e28384a47314141b086f10e6d471601c80370a5109be8e2826ea34f0d348d352378b4643aa91ac0a9171148ce3658774a46308ac150824aa45f01fc04f4a15881e0fa22a7c615058217dc2a78a150c3d48b66fe922b8ade1722905c2c10b9e482a914c235069137f61628dfca44f45a42e4522582ba3cd2911c55b0b6e0c6a905c427241538ee0e6829f04d111e623c875a866708ec19b833305920b2c8d9856b07b20f5c71d8047005148861ab8c96a43f16fc308521da432325a90dc171169148661938c869833048460c52178b4a102290ac23b06960cca909c2c3235548462e08610a41f3914782520d879e1caa6eecddd0621482e2fb876ca413011c0248540a40f15cc13446b383e21acc345520591960a84466520392aa0a8448d52019dca12422f4c5e91e313e567ca8122a3ff375c08c51fd87a6130273ec025004e39f28fdc3d31c4547e6117831ea3ef110c65651f59e6a275a335c4470e2a19aa292c22f0a4947ce2d283d30ae91c366d0870ca3e306540d851cb83ba472c0109100a3df047424b51ed8a863d128c9c2c52325340e2cd853c97b70f141be4bd79a062f5c5ed51938466464a801d0031e6947ae01b803304c914960ae91eb06c109be205826f0a4947ae3778d85063d47a6010802502dd472e793826f1e89092e0488583049537ee8e581d51bf639028f3cbbd02e22d02616cc75185a060c5ff51e584460ac25c8cc0b030e2e428f1cb891806061c64451e182ee321a681cbdb0882111468142d58bae043416a4bd9972630340c38cb297af2f5c21f8bd8a3bf2ec45e3818716f12cce5a58b29030e2cca8eec1511fa1476e11a82c306720cd2788c3391e21476663a8bff030e2e1a8ebc23b0665473e4a491cea3ab12fc26085c723a715cc19a51d1866e15b43284f7b869a3dea8e7ce290669473603f809ca397440403e826ca393038405046c58d8a0d721c0c3c50701471e2a4853ca38b0764014436986d20df28e1c34b234d3bde2ed85491dee47068a1852685ab0b541af86c58d8a1bba682cd05129d46fe0248397005146f62e391bb8ca215ac26251b981c6367a8dbc295052616947654d07844a0ae2682c2a112e12f6e6838bdb088634128dac045008606b27b1cf63134d46ce2e38329098538ee14a8e3b053946c66e891af9cc6125a715c9491c5546b63a285329c47169471151ab84760d2c19b51a980fa027a35ec6bd0da5469e11d8dd4a34b02cc203507d82d241f2042ced5018e021419a51a381e604c2835d06b026a051c17851a18be235946d0919f9be215646f2451b8af2173428d4dfd8b8e0b1c6fe519d87a639028cdc2c31c3605ac2188df51e31466625f84c10872465e1ec8028a32b10dc1eb84bca32707540e55191845e3a847228de4a31f187c3b48da10be237942ac8efea30b1da42ac9184a31b0f041cd5117803e08cc88046bb8d761dd2824c2bf20911176286845ca20b04f48824f1789963c5a78fc4e31e3d0db6024836c9c5f13bc71750598be24162790c5cf1e413f2e0678fcaa1df01e488b50358ac643ba094c05f02513d1e0798f469f8317d481a45558aaa3f023b2c5630ec9129e1dc84a69cb3011472c510b8282442a88cc0cf2231025e0678096a2af0f5c8ab50a9806642a237ac2270de9407e09f901ea05f082c817518b89d61cd28bbc22122ed147e1e5851e87ff0f041ff4da78676369a8a3c21b228d44861e291209f5308047d44e7f8ac639fa297c5910a5d3dc619e8f709da313647684fa7843a3e9a3aac13b0ea90c8e30c8322a313053c7e850a1878a4282793c5e91e4d3bd61dd8ef487f70ef41fd4537877614da6e5c0371b95416682c8de4a2d30b1c8b44e69828639a28c3c6e90eea18828c2cda106353d6e19f8f5aa24f15342a98fbe9c9b088c72646cf8eb21b3c17f42e982a2046c1749126a307038c05051818bce149a8bfc5a51dd545f601e813f0cc945ee0378069057145e62b28408a2ef14840f14fb181de050c0b98fb0894f051425351758e12104a8b9c0e7037545c60718fcca2df15842b68266a2db039c7544b35844a2cd28b5c08b011215d229ac0e708450ffe29a83ff073945a61628028842b06fc10a4af1857e1d5c57882d4a2cf06dc0b580289cb3052472c516585820c0c72a831aa2c70b1416383d09e4313547905161879e0f9a751c4951d46123a14dc14f03610a4e14d856d0525426e2c2909a9b4f37542f28da6a2bf1dec6c28f34a2b313c48ac515d8a1e142c1c0515b81b23b2a8acc7351b2a1a943c051578042009421b816f0985455606f8d9f80fa367a83dcb6b02ee2fb26c5c5c720f5352e11b808c9407280c44f84d51121280e26d84d9140535161178d8a975b2eb46a583ef1a891a460af86910cf943ee07690faa2630654260511d875e0d941f691309fb704ec7ed5105862244140914fdf873644741cf410382063f7a84fc06b213d45061b2914089eb13e427a515380620ebc7185151877e)) (q (ReplayFast.packedGroup 6 0x196c299838707da3ffc24c8504a3a346f42188e4b13ca277427089e6a37b05a48de91d0a69327cc483886710c641fa9a3c13f1f89454602491509e1b07bc2c887411b0a3a2a3a8c5890c751af60488f0d0ea113262e984c90cd509ee6f386bd04f539267248d6c9ff310c47ff8497033e3fe294dc43107a63c8494d53458832104483446cf857a175c18386ce84f3164c13c53438b4210329a0c3bd073d4cfe15f85d1255116462f98590a67b391497a52278bbe15bc1ec9226a45748ac262522d8bbe10c4916533b884e17bc2ad42ff8bea0bfa700c3d5017210322dbc5070af2380475045b58ed2188a2d7c5b50b5216bc2db876ca673038c289473b9cc21cec28e50558b9a463a73ac7810dce0b042f8905484f33a2c0f78e7504f1410611081e0866f0b2411f83369c2301fc04d45a78b2e36d470886ed0b4e41026f4c37b08dd16462c88de8a66f0f5c1b74f9d823243447ce4f4b89b615fc7a55335821a2eea959c07d005137ee19c8dfaa30b449c95991850c3d4a563b4861e987f177c01b803505e50bd62ce850d0bbe17241629169072a4b9461f42e98bbe0bbc17482f49bf7177c16191a31bf547062cd923d238214f24a4c4cd0d2d0cb619689489bf737ec8ed4e119e0a38446da43c187820e7239fc57b0a32132439f4f118c324a526fdcdfb1e214cce2078504a57f04ac248515b8326456a790c59d07324afc0ce840c9df30ddc7308ef91e414cc62638f12a65f1da46b28734a5d713ac7af473f8e7e4baa225c49b089516ce0708fcc8ab3191432185590b651c3e387872ea3df196c3734f618992109c24d84468e57185c2ca83cf0e561b943bf8f61063546be2df91af091d1c6e181838723dd121638d8484a65b137c6c6532b872a30fa92ec5f124b93ca67948f04a65305a48ed4dfb865a37ea993c393092d3c762758f1c8ed71dac7db471388220f3c3895325883232aa763c0831d8d4c8e2029321877e0e7a34bc4e50d2d368e2748da2a63f139478b531d810605ba986d30d0e5d4c6e32c8e64a633039415c53178afe4c4a89fc3cb227d4c561e992e49b5310442708da8a627136c3115311878640ca987c23923e54a3605e85a501ce0394946530d8cb2188a985c6530c994c262149011895212426dec0bd07a636e41c98dbc9caf1c141fc42018402395a358c6890d624042983c07501554c1625b85c8a607176431a5301878a00e402180db1c994bfe6788bd308863382979c33d25e54bf60a78dc2a5f7038415c4241813e46a412083349e4708ec791451b8a361cec78952f989ba0daa97bc19b052d43e607690f8a41f483c73c527f8b8a49fa97ac5cf24b143be06690ee8253015c09445e98a1617a228ec5d30a394a062f692809cc3173c73045198ba6146237ac0430de938ce01f8e32a5e716246b152a7a54e3cd2978ccb3178e05dc5a542ff85820bfc745455f845e157c74551c1842a4702977c58523891bfe37f84fea5db024449852eb86ee4582974c7710e024582973d1a9013e0f646b652e5817a36f28b0c41122c14b8e7228e8aa5c3172424b8dd125bf053496ed02b025d3f260768fc8a5b7355c2b28d62a5b30d9c1bf52d7a3fa362421584dea5ab139c6d1505f8822417a969d029081148362bf920c8c73141c2bd8638a5a30dfc23746398c32165c117872a8bcb179431c52cf83aa445a966c4d10a054b2e26484cd11294b262738e16a58f0dc42374f5b8b123d6a961c5a525854b1629b846ca58702f414b52c189ba412a6bbc4e71aed4afe1cc8496a57b16544c44ec9897e13042df8ec8a57710c46b783992573067c24b525d8582497295bc231052d3c3678686e6a56b167c29e4259a3d20e72126c24d04b215d2335c50706ee19aa6a2c5971a89418611a9060a54310c495792a1091d3bc626c8ef0a4eb49d432552b3a24e3bfa958c5a51eb14abe2869038a55b136445952ab81fa04da954c31b254f3914312504385860bd407a90428cd3141c3348f12a54b0e4c1b752a38b2a28aa29fc523228614fa950c2c51bfa0e5c6dc529f845a416217fc1ef0dc61b4417f529d804605ba94dc43120c635ba8d6d02b026d1c6e8d6871aa533137c6ec529789b2482a94ac22f25113eb61168fad1c8a0c6a8f6d1ed0a61418e1cc90631ff2125a82ec1691c524172949c07d22894a464b48fbf8b2e08bc7df528fa2d605ba946ce230ae60a62945c6510ad62d52944c599079e197a943c4d91e794a162b6826aa32f46548cb84bca50735946d09054a503163c2994db79b6e188293fc5bd0a16372c1774e6189aa398293ed00724dd49ee2cd8a5ea4f30f3c2cc8e00a4ef1934325832724eb15ac6b65273813e46a404084c2a4e305a46ec526f8c9a3704325526d91220ddc45846418b061902137d1c504dd49ae16f85c8a4d3125c1df8db2a3a705a48e98dea941f283c26b88b4a45b48b46b65267a30642428d1c037006a0bd2320c595079e1902794ce111e51051e0a391a2a4cb24fc931c2a112d149860b491aaa4bf07bc299455b8c2e156a92ed127231d496e0ae90028eb318646c28758a173165c6f84e959d2a13c485c4e959d2a23e292cc4d90c4116ee0868bca8ab715542dd875b0dd21df482a45558ab6155292bc1ad0352020c0615187a30e1d5a35fc5970d7e37c292acd231a2e110c5f252538b023bfa928c3c10929) (ReplayFast.packedGroup 6 0x15fc7a18339130107b60ec8431085607b42e78a1f09da28e20f6c43103b2163c2f68eff0afe27f42768a0a83b305a48fe8d89098e10ac702877b0cb2042631086231e9a173c2c091db1265029e00689f3014e27c44f384e309d6139c4f288e313ba363c26381090217188c2bf89da821310c41e98d6f1e42381c4f740a7801a27cc4f384e309d6139c47180a713ca10c44ee83d31ade3c844f787ff100642d42ec85c90576042c4ad81091359042e6b78dbd017a169411c81c7053904262f681ef1c161dfc3be87450da21c6c94040a7801a27cc4f384e313ca13ac471843109ce27741e98d6f1e4227bc4ed888d02b6363c26389f31c0a1dec34c828d124a4ac41aa400d8b1a0b541a781d913ba279c27082d313e2276c20c8411001a15ac052c6530c9500361a789e513b62234218880310021ffc3fe835112b626b40bf8b551ada355c85a819502c6059c0d0819f1ff227845c784911812450c05280a7225a32745e0837706e60dd4086810902161d544f589790d0e1a2c2f08585081609bc0068e310b920b6c1cb81ed06160822169c58d05aa0d3c4f381d913ba13844f2835112b626b430d843113ce276c1698b551ada067c80884de85a715fc26788030ffe15942b983d7244e25e479c83070ba23ca431289250ee21dbc3ba87010d8e1bc46bc82d306ba023c71d41d98b1a0b541a7832d13ca0f4c2d088030ffe0d444ad89ad05ea10142068e01034202cc0db8d890b7e109421589e103b227bc289853a83b3279c24d85a107a6103405984050bee14240f7904d13e21854367897903b227ac17dcef913b507660ec90330a260f0c29342f5870e163416a834f13ce0cb44f283d310061ffc4d68351072210d436a876f0eea1c64378904d13e20bec2158d8902ce0bd46d8897885f7185426389ad0bee278424d84270b9e120c2e589eb0cd20bec74f45cb8bb6172a36ac4c70b1a0b541a785a106a241344f8874d1e2624944f5865da38e161c2a482151fa9172e2a491c0886b0d3c4f3832d13ca16848fe8d8d034210ac446909113c21334207849b0a0a1cbc82686591f6e27c21c8c387069e26b419689e50bee16841a8895b13de28c42c981ef0a661d043a486590cba1b547388e77124a25e479389eb072247f48ca81a1073e0ef48484391898e3c4c82689f0865b0f4c2d0834f06a2256c4d68431257635b46c7832d13de06840cf84c7070e17d42c981ef21221244299840f09321d1c4f3865b0a090b562c682d511c6279c27284e913ca277419683910b420d4c21a85cb1b1e413425484de8b9710c46b7849101f6108c98e9090886b16846b7843100ca02d4848840f13b635cc6c784c713ce1264282872f0cb241344f88e6109522782196cff91add0b562c682d50b4210d43de87bb0b960cb447e45cb87a6158c2e1919d09890cb63de87bb065a0f4c2d085750b9610ac262832b1a5d172e3de87bb14aa0f4c82688fb11ea109c2bb89050b9e189c3b787750de2172c30a869f11f617dc1938481036a2aec6018f3f06bd29561e985a10ef2363c6b7906702d605b47208df50c5641ba21ac3d30d3e0d3460c84e518ca10ac262832b036a34bc288850d03fa2ad452a84350952371c2488f47220d29564b381ef14a931968268c65036a0c9c7378a571156137c3b04c6587a6172a60cd04d07a6210c4238c1908561314195816b02da37d46974c1994c20f4c51d85cb116606d426c84df2439172e26f84c085ab163416a85cb183213a42778843149a10c46328dd91d3b2984423863098cb05b40b5832b1ff231942ec8a6098cb012421885c9255e143c6fa80630739306616a87bd0f76241447e81b510d24d2c21888eb083213442088ca70c620c9c6414631a39e38a4318922a8b97163416a869f18321ef43dd8c651c524d342188dd9245a48ac26388eb11ae172c2bf83071d3a1892632c2d518ca4d32707cdf50bbe172421b842b20ca00a2632c7bd02da1eec0b58df506561a7c81c85df11ae0c1c2ed8e9f120130662c682d509d230646328d6d0ade186c42188471c5234bc94c4c6585aa13bc2748a4c98330d341938ed512d206d491a42d591321a7c16a8a33183226246d886ef0cb23d2c4fe4c198d3e0b54519834d12c230648ed89fd125e136c7094c198586177c40d881f064e05ac0b68df50b92306421584d9143d306640d816d103e05ac6fa82c30bbe23cc34f919b0b92120451284b718310b5640d881f11e628ac0da84e5144a27f426882d50bbe0cec8cd922c85ab1394512843113120c1c15e82d5243a12fa16ac98909ba0b5450f458d8b1a4744326928b1c964d4463284e91c1e28cc3178fed836a3202707ce4b083247449a8928b0c36137c25481b5192a324627d8c9298cb47447248e0f18c917a67898f3d120217a446b4c659c9623344798ed50d824d3c1f983f1036a324464983bd1ffa3fb41ce8c6d004e09d40fb8c64a6a323f48e88e491c96383c76a8a2b12d202a49a7c1b5171547468e8934b269e13bc526534fa3a24d3647e934b89d2138447d51d1a3a2392c47984e5144947467258a2a8b1b46f44f391d11c9619444ee856b09c213144f2858d13c210644ed84a9082212440c88c928b1b46f44d691bd13ce4744328856b097a131c72589dd09c227942c6864d246e256c36089ef0bea07bc32989f10b9e18843b887730e8a)))) (q (q (ReplayFast.packedGroup 6 0x14564ae8a5515d615c42e2850b0ac6143428885bd05fa2b840fc8c69043637141778ad515f624744d089a912f61454907495d94aa0c1c575494b808a011c4f748bd95562a5c17e8aac90ab066455e47d79e8e27ba17cc50d0a2209c40fe87d706aa2b8c0f78a5515da257417c8e7b0dca1ae442a8a730f1a252c45e9231142d2156286851104e207f43eb835515c6142c0f78a69232225723ebd0af0a1a144413881fd0fae2b8c1938ae08faf2a141388a550a1a1f5c0f788551cba0d6c57682fd157e2a740a48776950b09c42868b230fae07bc42a90af1cba0d6c55f8ae7210209d45424b238a1a144413881fd15c62b84588c327215d27be54d82fd15c125764f781ef12b929c6036806f062d295652a8a710776371a538ca5514e2371a57ec155062e019c8064a71947e37ac2868069201a29c4296c52d15852b76285850f21e52b46285850f218d2a560aa8dda8a5b2ad42968acc89070ecc1dc8b0882a305442414a3f8a1a1444846485790ae229446184cb116d215e42b8a3f09b2299242bc4d3099a29223face5d23551f5e3fa885703de1f5a52ac5110a16295410f81e10f1a433c171865515f929f6317865494ab2c446f5850b0caa1e343038a7d14aa291c56e8b0f16462a342218313062a2a542418afa94ab37ac588865514c6181c53e850b14da291c5688a55099a2302568cdeb0a1629b45938b110caa18bc58886550f1a253c2858a6d201a039406f8ad518322b4253ec78d129e142c53685c30b7a119c236862f143623040488a7d21d22c9e5d78acc962337ac2858b2716222b7c28b8a6c9cbb05840b28df4951b29b454689a69c8f06849154e3b8336360a703c0e7201937ae3028acf1afa01a48064d7d8a1614347714abb8a16144455d4c198a2e30626bcca79156e091c559418f84ea063a6b9ce971515351e030805d0561350e2e68e468dc31b841c64ad786e211b2548cad715da0b445484ad195a2145c5744cc58a1a143c245839e9617117c5854c65829206c260cc24714fd2ebe8658ab29757170c2e285bd033206543234b778a161434590c0691fa50f06286850f07812c2e1e2915c95b7142c2888255157708740f04a8d839e253a52acadb0a2e2c2a401c5c30a16143c2de83c508d60e0a400c60f079a35fa3fec0fb21c51d262858a6d0b8a16f455985171582457422f82f31642269a3a3c3cd0a951d067b18a468e3730f40ba8b4e8d8b1b145e546d581ca4792367ccc519ee091c5bb46c582ee2d3a34cc0df04d10cc691483308cd315848bc46258b0e15247ea461d85421f422f4cc970c5e32022c6c4a90c15120e1728316886b2eac1f98d42881735446a383ef175d0e5e218839086e70f4c9a1432d8b364822169cca107de329a15ec3bf07921012137ce2326824b92084d1951b724662053c5f11ced003600680a702120af413782d314ae138c53042d5a38e162a169c2d5065a05a4169432d865a138c4198835239d0cb64218847239d0b5630b833d06760b4c0b492c105aa17bc27184ed1086211c459893f133628ec5158e290bae04342138d8924c216fc2e182b324c627348ff8a8d1cb90b560b48833106a24e44ca8e2924c2259c4e285970542393a137c2bd14ea296416a826f120d0b564338863118205a483f92c1239e0d2c523833d0676275c4b8894f134e0a842eb83070d8a3e1a15ec431057a219c4318a7505aa05a4318927085ab1764483886310ce10c453184e9146a35bc0b5816d1bea0cb42e442bd88620af41e98d6f1bd605ac0b6837309d624141e98deb1ade05ac3dd816d0f7a37d421882d486e7210c4238a611bea0b562ec83730b910af621882bd02d249c416a84e710863a7216ac16924e210c440d8a33103e18c215ec2bd11fa139c47942bd89d613cc5154109814e003408482bd05a90e460228049092d0bd641485cf05e90dd640f881b00510dce8d8804906590bd6404861d10a10af621882bd05ea23f427388f31ade0dcc831890286e70af417a88fd09ce23cc6c784c70862381c2f4432d859235f48d842f5857a13ac2798a2b1ade211c0b6884302d637d417a8431141a15fc196906314bd0cb64cd85d11d090bd621882db8bbe3c6216ac00d014e042415e82d385a623ec2758a4c85a7138c27888fc857b241c1378a590c36298c32a84e9146a35bc0ad81b51ea63232137c4e514c507b60488a1a83b310c49154109814e00340bf810926920d2c4eb886702d2218c71481d914b207b44d382bd060e23041378a470856362451a84e114c509be2e88f85246649620f6c16912e2476c4a78d05118207b426384d92096291a0f6c22b0e9a1dc435c824b143507666f59271086215bc2638a1b0afe188c3ba86f10b92177c6d889a68213029c0b48109035e41fc0ec88331ade09ba0ecc169035e41fc27188428213029c006834b03b205a481b82d30ef619640848843108e07b2084c16909ce042440f881b03db38a40f642d385a6138c27382d51c16259c6b7896085ab27146b789b885a725a4146ce0b139907b60b481ed021228ac2768a4d24e24abc2638f7e821305a48fe8d89098e10ac08441ed9d42138c2738fb703da289451c8209885636220f6cd6f255e28bc2f38a1e83b305a40ec81ed097e131c1468209103e139c423428d83b209be40d84e7108508268e78e050ef6196431086230ba2) (q (ReplayFast.packedGroup 6 0x120e0f88ab101de1ad4577814100b2043c3418671020e142c288854703ca2ba412282f114fe097c57a42f180ee0344049405983e22ac435a8aef123a0504083802d0b861714285850d0a22143c2de82d115b22bd401b854703c63a0402c81e505ee097c574806f161e09145728a7f01a200fc87a866f0cca3fbc2418b05219a191a0f8c6b515de142c2888ac101ce07c416782d115b23fd40f141f18d6a041c2e285bd03e20bcc8b88aef05e2012c43b42f195b229fc2b8856315d209a4123886a83e32b048b88a7f128e1ad4577891d028200b4285850d0a2207c474081e505ee2c3c1228ae51fae00fc330887b0a8a21e20f8cac103e2065457f41f192ba2a1c35a85c5020e16f4178854715822bbc4d08a9f03e23e5445e8afe9343039c632495d8d6a171408385bd05e2151c01b8ac115de0504021808303261ff46fa8b0d153e03ac103810f0cfa1a1457f88bd024d251e35a8aef01a2032c5748a87009a064c572828321012476285850d03fe084c58783cb0a9522f619380370ad215c42868c6915ca0bf454f80450ffa0a5c1a946b59582381c35a484f80be06740974749850e444a35acac115fe041c35a805d00aa037c06c8bab03691ad60aa8a3f15ca1d2457482030dae00fc35a802d23e206c4558819903362a7c543813b1e7643ba400c15523e11fd68be86768e932a5456046d7960e035406780d30e922ba234cc3a50b8a14342de8b090756432434c46b5960e0ed458f86091611081e239850d0a1e11ec23f8b0926422c120f8c1871619013e01f82070cc1012e54982f915ca171428685bd060a012c2a381ef15b20bcc168887a809b013418285bd20f21842026c0e5009609c411282b68097012c0a28ac120f22c22025c04b009e0134102803f0a1614440f88fa71f7629fc167802b1bb907c601f8ad921ce06f435a404f83e20bf454f80f30fea2b02026c2050a1614341d286d7153e0bf46bf86d7153e013c02683a5161e2c7c1d680e9160a10841f58401161a2a1c0c380af0d6219da0f8c1f115811b5e285850d074a120c6bf8b0e89070e9424183ad0d5f331458241f1860a151c0f88aff05fa2a7c356c0e521ad151e2e285bd15b60bc47dd41f1952605041028ad9037a0b440f886af0dae0c42025c0c90d5a2b640de87e115d2012c56086af0a8e2a7c0a490d515fd1f860668ac1150e1d2e4ae8afe80971b5c3568ad900960814560874b150e032c53f87e1210e00743fa8311059e0b447778a928feb0bf454f8aff0292066409747e184b62bd23a5cac101922bfc2e1819b050e35547758d888d5b1ab457480cd01a22a1c53f8af504be3e3a3a4caf5150e29fc03d809a8d5b2b6c57a469986da2c122a3c20505fa07c228acd991c0904160218047053902d64eb8105016a2954285850d0b7a200430642f98a1a1444154c21703f104163a48654816b15a42e185710b8a16f417c80b5128e04141ab82a91c8e0a5a154c50d0a2207e43eb806700d606ec56641058a2a0be405a8b11128d02d62e28a55016a1f842b8856905f23aec28a8105055242bc193891c855317143fa41058a2a1d2417c80b50b8a29543f08343016e04142a382a9027215c42b1830d15720d1434c81ba8a8f150c52a85bd0766439a154c5c514aa1f841a18105016e0aa21d9cb0b0c210aa62a18a550ae2158c2de861116160aa41a290e904d10aa62a1850b18ae2c9c55b8ab31582213c1d9854703a60aa439445478d5a1d2c2a347e1987e1f82082ca550b8a16f417980b78ae215a475d85c30b8a1434288850f18d20bac14b829506ae02dc0d181a1020902d685882cf0ae215a417c8ebb0e92145452a850d016a22f414a8299155e31a43b28a90917b0d2c1a140b5859e15c42b482f91d7629542868511016a424c45e829703f201ac6e18307155922f63b28aaf051e22f23b2c0350a22143c04180f5005102d616782f90e92145428585110eca02d403581e313d91d961678a550ad215c42868299052e31a44d040b58ae215a417c8ebb0e92145452a89ef016a1d924f7c50d025e27bc01b8c691bea020c45e49ef95222a24193931c8ecb3f0c16785690ae2142c286851100220074060806703f2078c3b2829515120c9c1a340b5859e0be43a485150ad215c428680b513da31a414a834303620c9c55349ed859e1d2428a8a5515222686544894b864e0d0a4a3c5690ae20a543eb8b0090ab08b495442f985f225c23a4c5150f1a215419d874906aa34141598ae68e93145442a833b14aa143428885bd128e23044a581f918d21f5c03780670c223aa43a48acc92971e342b48571052a0a5c1ab819b159e18bc4d0494786761e3452a85c50b7a2b6c179894b053e1e3452a850b0b7a1844585907913da39cc593894693db142c59389ec934329542b48571052a0a5c1ab8f8f0342068c0cd8a79117a05d4564495d833606d242ac8550a161e3452a851103ca2a34569494b96ee341a48ec1b5157d215618389a68faf1434288821b03f1145657985150fae25742de878d14aa15a42b885c506ae0d544d382ef24fe2aec97b8abc8faf2954575894b0ae2171419a87d7060e1f8472e81b51579145652a8aeb0a2a0c1c52a87d70b8a15c419a8aeb129615a42b785630fc239023ebc5c50ae20cd4575894b0a1a16f461f82ef05e2397463487d68a2b145454d885506ad) (ReplayFast.packedGroup 6 0xf2c17b41f786ca0e32091c6b3024507c63018ace83a70eb471841bd9b4a43f201fc50b0a1a152a005c3b50826394c25040018002002c285850f06fd002e000854703a62a0c285850f20a22b4456682a9156608340178043007214342888ac5076e07dc5858ac7007e2adc32380d5037a1aa48be8a9901e637d403d8d79211a2ad40058fa8837b035438581f1037a2b220f8c50b0a1e43820decb0b158e13f420b83e3205229e201fc1f7161616f430881f70086143c2888039158a00fc0698a7900f600a40798a9916162b1c28590e1159213f40f880db0b8614341118dcf07762b0c296849308fa292a01fc2a9156607c455a81bd01b607dc5858ac7009a2b3456283b7041a00bc02180390a22143c01f8a7900f600a407580f3153204fc71982fd157e2ae41438223056d00fe55a803f16162b1c5668ac5076e2acc106802f0a16143c17c8e310e46080455c83830876118c25384fd15910be65858ac7028a2ae4100c2231b9e0eec2968aa70a161434287838308c62b241f18175112507de5668ac5076e2a2c8148a7901a607dc100814102862ae49808ac684030aa455981f1156a00fc566820d005e142c28786610cfe080455384771f9d080606d8749157d07de562902914f2034c5458acd076e0aa4559820d005e010c01c85710ac6143428885bd156e35e413487c907661ff454c813b055609c417c817715922af4850862f0c220d241678313040207dc55a42f98a16143c23b82f8876729e46b98870855319941d982a88c8f16f424c86108767191c2de83b28ccb191c2de90a10c21191e86782e3157916de1758e808a8f000456e80011b8e0f1c75e437fa0120dfa2a2c13b1f91120e2b4856f081111de21d838287b716f430842f9827643e217bc50b0a1a35fa178c46323110aa62e1850b0a1e16f41c1837f078a11aa141c0df053509de06f923e83f3015c0dd41d3a15e074c0fc80010a16143c13b880306fd09de05180010ad215bc2868ad1081214dc13b810f821e2c741f78b1684ef0004850850d0a6e170c2478207144a09ce552827308ee11ec5504273962a11fc551420782923dba0fcc0a3000215a42b785c30a1a2b2c5688409158a14dc1f88ac32146428456390db091e11dc5114093808a03ec04941e595162b240bb8a7883a7000407a81d308c6428a0e9d15d00da045a0e8c1910365043e1f883f31625026634a815e80b3170c02280490925002e1679092800315bc2e184bd00022a4c0058ac1009f053c8b9404d80861d92025c50d0a1e4d02005cac100962c1c5868001152615a42b785c30a1a143c0a781b5037605fc03480d921622a1c2048ab107e20e740058b05092e2a7c23f8a2280972c1c58680011526170c2e285bd09f62c24896922a80172c1c5868001152600d42b4856f008a1ff40c88a8708120fc44784003832e44ea000cac115fe000453f80df00162ba435a8aef0282143428881b502fe06540cc819b15622a7c5438b0d01de081c092868b037619e403581f921de2b92000c003000205c45588ac115fe06540da400b8d6a2bbc2868511158201341548ae480071ad45778107041e082c574854715b1000600186b515de05040008a9f01da012c53f804f021e1b5c005404f8d6a2bbc2858511059e0b4456c8af504be0792025c001153e03b401e8003160e1ad45778141020e00b453b850b0a22034c005810f059e0b4456c854705ee3a040f28ae915ca2c7c122878d05fa02644e882ab13aa0f6c13b82730b6d002e076803d160e1ad45778141005a1434287867d0d061a1471883a5163e0ea4582839f08e6049c17e87d715c900060018b070d6a2bbc0a08107005a011402c81d30db61a0c1418001150e00ec33086a7009e2b64168910b021e2ac4075800b03a2024c53f824715d2012c18840938a22143c01992b2809f000c5838283005a016435a8aef02820004543803b0cc219b40e98683008a041c2b485710a16144428780370a8e2ba402782cf021e03ac00280ef00522ac403e8a7f012609146e58ae5052e09d443a404f8d6a041c2a38ae900762bbc0a0802d0a16144417b81e515ca09143c8400180062c1c14181d30d06016402286b515de0504016850b0a220be4574800115b200dc3fe8ab101de043c16782f71d02079457a8ae5161e091412f804f14fe19b4178400183a61a0c17c8ae900062c1c1418059008a1ad45778141005a0b44885810f1562000400587fd0cc200cc3538a7f048e074217cc0450d6a2bbc0a081070a8e2b64168910b021e2ac4075884f0ff90a0e35a8aef0192035406780d315d22a1c53f8ac1009a01ec0cb8ae5050602fa0e9c0030dae074a0f8c21705061d3a0e9c02d00062c1c02c86b515de0504718803f15ca1ad4577850b03a60bdc56c82d10f1d074e08385c50a1a16f463482f280b30e941da83a90d5e2c22001c6b515de0504083802d0b8a16f448e81f1156203bc00182cf05e6043c2a3868315d20164543803b019a38c456080e70376055c0a4869880b31d2c560400395821ad45778003009a0be4572400389062b640f88ab101de1ad4577814100b2043c341867115d2000c53f824705e1000e8c18ae909062b640f88ab101de1ad4577814100b2043c34186ab0cfe2474286824503a63ea48178ae5000621ec2a287d7161d151635a8aef028200b42a287e10cc1))) (q (q (ReplayFast.packedGroup 6 0xcfc6a3833b00661f343e1879505422cec04887f680270b5c783801306ca0184031854a80270ecc05285df05ae004c30683050fde1f4417f885080270294009806103ea340a1eec6350b120d0213cc22f04f10ece1d985d905ae194c1b2806100c6152c69843bb806a00cc74743b385ae0be63298f0685af073c431422b8b920b6475241cf814a017403082b705f20d9421e85970c2e00cc01b8039109a0b5c3ff85e11bee1f743e3822b0afa073c30e8b51197a0eec1ee880885af0be41b2884d0bb210f401a8039089a1f742ea8757057e1b9437184770e7a1c4436385b10bde20cc3d591071052124c7c282d7060a0ecc28c8808889b0be421e8597089a141c3e342f985f2216a253c1711885121e1688b5a88ef0afc7df444d814a0174030833f056e47aa21ec0a50fa10ece2a185170c22126422642f985f21f742e88809108639943b48d65014a1f4470587ee85f3177c05287d105f220a4404857f006a00e43f786a91c150be63f780a50fa2173c705877b0cb249643d542f59b4235942758558814b0be442d82f5087a11dc2ef83b3014a173c35a87ff231e1fba17cc43d05ea0cfc17c443d876610f42e985cf0a4d10f621e84870f8e10f417a80a5094e141e94f87ee890f0bd424384a785861ffa243c0a50b2a0aec1d9933b094e121c41944a7814a163c42844878b8e206c1e9929b098910f605287c7087a0bd42ef91a3094e0ecc24387af0bc21e5494f82c10b1e4cec3d492af0f39121e3e3843d10b602941d982f5187e0c142ef91a3087a129c28383650bc21fec24387f68a0f468480044a78766129c3f987930fca121e019803906ee024426b86db16e110f617a8f050eea1bc421e84871d2630fa243c2f507660aec1618fad0fc510f678287691aca02942f8920f0e0d0bd61d982f5087a121c3e0805f00ba00d401c87c50f0e06ec1bb810d177d121e283848700be018418b83b3006a1f7442d87ef060e0be43d5862f021a2f72283c487098e0ecc17a85d30af23c4c3b480a50fde17c48d0800d1ea1121e404848705ea0ecc01a803906ee13545f884938fba04343d54487887a0bd41d9805f00ba00dc01c806100c6121c3e087df0b121e2c98187d9037613347578cb50c0619c2243c85b0766017c02e80350072121c24985892606180c30281bb17ae0c1c3c987e9021a197a249c43d0f8d121e2ec85070b3e143421e83b30876017c008801300c2018c29d83170c2212cc24385c909260b32283c3b300be017401a85070fb61ea408686651079141e21e80a5006600dc28387c10fbe08c42c48269053e1452283c85b014a163c21e8033006e1f1c3f782310b121cfc134443d8fba0bd40e783b30ba6141c052861700be00d401b803900c20c5c3f785f1060e3ee45e6843d197d11be6b286c285eb0bd442685db08dd0bd617a8527909a0d9442d42f5806e00e442685db0a520ecc17a84d510110bd630d8245076610ec05280370072162c2ed85270a920bd2323c0370072191a1d9c8290fde1adc41485dd076611bc42d884d014a17c42ee8039006a00dc28591810a9221442c79253253e17443ff87dd058610ac2ff846c8d531dec32c87490c4511be01b8039109a14a42c387c687671c2c01a80391052177435483b3098e3c4c35b87f287670ecc23784c71e261adc424446f807200d42ee86a88767029401c8035220e0ecc39187810cb611ba3a5c4d10a0111be2ee8035007211ba3a4c4c70d511c8e0528039006a441c39183b389c60ecc21586b71b1a4cc441b473f853e393a391c735014911be215846f1b0211b2385c7ef0ed236846b280a50be2467c05285f10ed23594383c00d0c851b6e3178b6e8927124c3e346d78532377c1494699a53635ba052c0a50d32218a35bc0350072178c21584dd08dd1ad62bb8579238a213234cc699246e1eea359c1850302303a357cb9503062dea355c0350072177c61f85c708dd1aa6215846e8d33388475b8653007200d488385dd085611bc23684c70932181c34c46a798663e2c6024699801e00440bf816f00be01740dc8131006a00cc00980370072131491585650ae60f4c16680c105da0d14134829f0d3248e45c68b3307c2201483687e48d33017c02e817f03720044098803500661e843f486a9105d029643192370022003c34c80a500be01743cd87b5036200d401980111d6e194c353882302621f9c354c1210e0d19c601a80390ce1151e5e2921b187102962d1805f00c60294259864b0ca61a9a052c0a50f42151c32983650bb21de43d3860b0f2e1e642a1873e8a8f1e8491b878500be01740d986a70f3a126c2728cae814b017c03180a50d4e12cc2a346a7a46e004400792990d3338840b74547814a48dc71085468ce3327c8fb8bc48a8f017c02e81b3006a00cc008800f02de19c42668e870a8e1a6426f8bc48d3305c42218b468ce300d43fc87b702ba151c74340a58b460292337c15d0d7919960dd865f899a2f12323c5db1e49178619d8e908a8f30dc2218bb4894f1fb41b287f289270cf417c447786723a4220bc58110a90eee283865f0d6e3ae21d9c3b31022138c40a43b389ce13b4417437f873a125a1b2c5e125dd0be6118858921ed0a7602380430ae615ac14e42a981ba0aa217bc3bb25b105860b082cb23550aa61de8fdc850f115423085c884470f9421f8a008403) (ReplayFast.packedGroup 6 0x2252428c7ad0be238dc8c590b91c0a138c273886910ea22ec45581e311311bee37d851d20b62282427c6531eb51fee2e285c705ce0b7c42788c10ca635c43fd484f9eb6194c460484d836a21261ab8c9a908709c41a9427b83de13bc1c5827a907b06d4602483785862232419c3c3084520be99b8028905332dc0b98bca85af055407382d6904708c4410c50b0b0e15d2391d2690e45206e2ef926a8da7167c7ac427b815216646f3827b0da6157472b428581e20ed43e140898106022414c424d837e0a141e385211b96411c126481582ae12ca283c2bf0ba2141a121c2430ae9203600f880c9023247c09089368fc732741f28b4486db0db43f1839e901f104449747db89ba1f6c6f1466f89a219ba121c1c90486203600e82cc901305742748d74900b13ac17a872d0a01200e34c90368fff441c17b826c8ffb104444c47fb858a41046c947f99ed6279a3fbc4e71aa11fce928860a820b159c2b081048e57139c39547ef89d2139451447ed9d2a13ac27384e311dd1fa622c923a8fcf31ec62d82d117791f9625880708fc7009401382cc8fc301bc03584b2875b0eb439447df8f02196c96a46ef8dde36c2062c0c7018a007c03381f48fbb358c3edc5651b211f6615f831a8f570f5c3d547d7899e16d23ead30d0a05119e2e4846706e200023e8c065062d1f362c9925e8f971c447b945b58be20b048d091270b691f262eb82bf26751f1e0368f328443088411382f28f8b038c8e647c3827e1294735805e8f833a3439a46b18aca15ac03f9144840703c48a541238542257a055c50b0bb61722003cd671b69001610186b10cee02ac002800702451efe1e9917125a51eee0d48fb5034d1ee62a485db0c191ede17b828b2476123a3dac09f014200747b247b382b608223b3c07d02dd184e10f83168b5b37c43bd8d850cb218842d687668a5f184c29741fb871613bc5d240618296066403040b783f607f403780270739003e00780b68f63003c91647af801e383a3d5c00f244d1ea600791508f4f003c7154631801e18c2084c00f02111e860078dbc8f3b003c920479b801e4a823ccc00f239d1e5e0078db88f2b003c8cb4793801e4172199c00f06651e4600791be8f1f003c83f478b801e37f23c4c00f20f91e1e007919a8f0b003c72c4765801e458a3a9c00f22d11d3e00791668e93003c6c54743801e42d239fc00f1c511c8e0078faa8867003c219470b801e3902384c00f1cd91c1e0078e5e8db7003c3a946b7801e356235ac00f1bfd0f4600783d0885b003c21646ab801e37d20dbc00f036d00a6007802880e3003c03846a996c6091c66146718b864b1c00045918b22184e3a18df2843707ec6fc821b0c2519ae2e185bf23590e8e21b8431074519962ca85ef09c218fc6cb8da888270fc427c818708261c2489c4013876a004a32fc1531fe1191e2e391b08c3f173c7784493899a124a01fc3cb007d18762bc905483a305240e843a781b238ea0fbc3a703ed01761ea805c8bc3032c98342ef8bbe0bba2eac193210116ae2e9866a8b1b161c8e5458b8bbe41aa2bec6152419154e2ef90428a7717448c3452783223d1a28bc187027603b423f800921b1004e27d80128a2b19646c282bf1fd2154c18d45078bde4612249c5d71f35115632a8cb8889f003c9278e388373010c0248407037111362ec863a887b10a42548f2a837310f44078821109610440dc84d10f6506e602181b888932d2465382d387c2327a0dccba900ae015402481b905a510f6224881f09ce10f2224c8170f7213cc21ec3b307310eee61283ef18510ece02b805503710e66024804319522e541f78ca2871b13f465442f38bbe0bca1aec5df08ca25b216bc00f227d0a1e0a982871fe1002633c86f9015a00241c6426d88523942112c00f0c163acc1138f0e83c7003c2d283990a824b9470081f307a210cc0968496839f054c22a8ff0817f020c2a840bb8bba1632052c00f0b8e0e44952802880c7052c030c7390bbe4b7202fc13f0249017611e80bb011900e622785ab089100de2c4826504d607040f14035801e01c472682250c1900ce00780e9166a39343064013828611ec0c384a51cd61d52008c5610ada09b2007c0a50fa2004c16b8039001e00cc00887ef1e4e46444264033802608bc16b85df0d6a00cc311861f098e16b42e78e7b1b421bb41ae83050d5620a2019c2d70ed21dd46d086f106360d7415d8305187d003e3ff801305ae177c01a80371b5e0ce40e7800f0f9616043d880a50faa203426d92310d721dc43114011814a18743e3400f85ae177c01a80371b5e0ce400780a5002218743df4011801e0b5c2ef8035006e36bc19c82a10f8d003e02f8011076604bc16b805d0bbe00d401b8daf0362003c05280bf0672351c009803300c2018c1dd87850f0e1e8459d8bb7170e2ffc03a80cb0f12384c2658c7501523f8a1ddc2d700ba017c2ef8035006e36bc0d880a50672351c0198b3b176e2adc1dd81771e3212dc63943b3a49a0b5a009c01310b50d961a791bc85af004c42d80a505ae1f7430e87c70c8e213475087750de236c43f742d78026216c3ee85d110860b5c3ee83070fdd0b5e1ae86ef26362022009c0a500ba018415b80a506ca187416b801319ad0d960098033006e09943e342d78ca60b5a009c2d706ca194c009436580be01741d981bb014a)) (q (ReplayFast.packedGroup 6 0xd12584c88f06850a2629e837e84fb09f41448574806712b40194b07830a2e2a579c12d15e92ad655a8af2960b0b24162834096032fbc5b6817118a1129e2538bd295ff1e449574afb81ba3f9a57ac81b22512bce076910495df18bc26f4aed82fe06d2575cfcd013a02046b64ae99ade1062573cecb15811e863d08d6e83fb37e40fe4281842e0a023f7c4eb0fdd1efe3df8d6e95cb04ec80e4aa981be2aa237ac13b0de90df61e1837c8f630e5c3d84033879200ca3c3c5df0f0d1e6e2ef879a95c7252c64d4ae19b1e106214ac34b05292b767849143092d23de20384831d0505de594817716f1001663b8b97019a0012101c079040523b67e68a9891d323a447684d711ed1126287850d0ade15a499143df87be112256dd029055d1f8e2b0856705290f7e1ef87e2855f32cc61d817516950ab615782ad00e12a965dd8aa5190d2b666598c3b02e62f1a16fc2ed05be37220fec21503fa0b1417741b980aa3f9c0dc4ad5a2520b340e4826695a70cac1ab42d385a62d222a3c54715a62ce40bb8bb495a705d40b98b2a94d329a45e04ad1987230340c18cb2959b0374775471b8e3632da554caa920312b267138fd092db137c41bc42b098910d64b68cb2881720dc21a840a958b0d141a1825f05e52b0e06780d5173127b665a89ed17912b066088cb9030e2e5a55dc36506852ade1ee85e306850f761ee8342956b082c1028cba9567068476a47e9878a3c243f48bdb0bb6035a3bbc1570eed2ac65ec8b3302ee477a474c4db09b223a24b6cca107e62e4a222c32b1dad0f7e1f183df168510b60a9844483af19c42f3810312da075c2164381969e32dc1f18caa815702ac1c04a778ada15841348a772251001663b8b97154e30440028c66955f0b240144aad80ce3f32555c067062d2a9e63f8c1105fa319a552c173186120a64148c3c954705c45b14aa1846609a2230c46114e52a7e2ef82e50c192a7612d91c89537172430682d91a61036e06d803495331b1465b4a9797ea2dcc0b88c5287ab3e3c2d0840907aa027a543c13d150d2a4e288856f003a06da548c65306520d12120c2c304812a3619383449517116c25f4a89928e06b202bc05b00ae12ca543c2fd0009270e2868acb15722b0c54c8ab50a5a11fc17e89c2950b054c7e84369878a0da253fc2c505e529e62b4894b0ca129de2b0856d0ad2206c1344329865217142b4922b064e1942194c5c9111e0ca48dd4a73850e0b845144a69968a05dc65349ef98e627bc5db4a55885646549684445888a448a51fc5651e6d26be2b09284885b10b44d743a1967e47845dd4261877e0e82128c25104c128a60a98ed2942f44cc0d649ef82ee2cea4f6c177169926be2f38de9005125b62f3901692bb15949034947829a44ca12acfbb043a095477d85c8928b0954159487b83be3f6443d487990f22ec409e8bb890c7218c06a80d1168900be016802f00562cb248ec32b0b9123c668190971b7d22f65938d79128919c62de867090ab21545c740d78a1e39f2061c0d700f6030c7e148938d82168c76f488f864a172243dc5110b9100ee01d8b7e90f3050409d8c0090ef392c32a486b85fa0c42431cb3b01a631ba42dc85b01a6033c594485b968a032c5c748559812061c6544851878e0d9c17b854907391e4616282c70ea61e441b7445d879a088422e80ab0a951fee2cf92088d67011c35946f581da049a061d23701851ace3a98029037e36ea357c1430276302a0e9c04103a518de06e88328b63067c2404545a17a43041e4846c8a47161c2ed85228a4316248a282688a2f1d547c98fda888f03640dd444585c20a1a21fc3ef223240940fb41a383463d1a1f2ce891775001613a8004874f0e9c35986ae874f2e0c5fd8187187508ae1d483ed0a2d088e22283e502ee223a10dc3e5087e088c4748121135d023632985d90df616c40aa87fb0ca61764046864b0ac215ac2b4859b0c6e111c0dd8b2100d2019c305854508a208aa046c1b50b620e9c2d8815503760154329864b0ad6037c2ec860b0dea1fec2b6808d200e3c1c10d83c71dc614842b08637224a072c0db483788160fc41f68ba6874f194c3bc900702aa1fec2ec83c508b220543268ea90c963c1c1d3819900ce015406f85610ada15ac29b83171bf218dc046849705b20b8c0e584328b6316c43fdc653201606d22d8c6530bb216c437dcebf0c691aa63548cd68b63194c2ec860f1dd2192c2b584dd0a8b35b440a44a7894e2d62223c4470a4514661798340888f055429482e321590c06180844725f22282223c83706023d6c459888706d6131c32988c110a21dfc3c087050cb6146444c859509ce22546bb866520be126422388aa8a3320dc1808f5b110e194c46085f10f5a0b1416382bb07a24ac47df8874888f0e1c7ff430191661bec16f8837059e0aec2e087fb110e21c443488951cf2160c37286e30e7a1c043a287110da23c2c45092cb0a32150c3068def0c160c1445c84990ba60ddc01c84471ec215142d883008a3322849658895110e146445c85850a523bdc1b89143117645842988899262a21d23fdc6fb106e0b0c0bf888710e239e43748783231649bc46046fb906e194c44388711166230473c8d8710a10b7e41b87fb05be221c4388e790dd21e0c42888b285bf221c41b81cd05be1fec0ee8589116622e4428877b0df6) (ReplayFast.packedGroup 6 0xce01985c3072200e2127c82510760ddc4034039806615bc2e184bd006600e4125862f1c7d092e2b787431ad900e65878032806b0b044e64033806a176481c84310066211c01c8f550e7d00e601a8033108e12a451d85d920720aec01c84ad0956279c125833f055a22cc4cd8969021a175c57883071399092e4f3893f045a0a7c18d86e50d7222cc1258a0c806b00d421880330952126451d824f06320b6c00687150caa197c2dd424f806a00cc47e884700720a7c25684ab13ce0d1415689690a4a22ca01ac033007212b425484ab072e10c414f8a3b14c200d44f38b13068a097412782ad12d20b4c1a187ab139a15d413c927a85a708bc53185970dbe3d72144c0430092101a12ac3d1081100ce0198039095a12a425582890bb2197c19d833d056641e4218903904aa3d547708325059635bc2918e63066618bc06d86a70fce235a144c033063200e4254800d006a1ddc38a8454806b137c9384033806600e425586cf0ca641342ec803525be10c493a84971e0e096201ac4ad0956176432984a9246e00d478389450df6097419f8ee11b2614a46bf417d92c629048c889bc806b48dc159403380720a7c254803305ea00e40198777109212a43b585d9006640e401a84990c5e05f201ac2bb13e6241c3378a1a806712a43b5865f007200cc317803516aa2b8483c88a1153a28141b48a6909a20b4a01ac76b006618bc2ec8039095a12ac01a9039072e04241568b04806b1dac019862f0c06176425584312072363c5aa9195072e0424965856b038e0a241aa853d1996122c69690ff1a7500ce3b585d9007212a401a8a4713c220b4019855507ba0acc499822d23f628143958a1e87bb12a43b5803513c2291c32f833f131e0afc1ee4035807212b4255876b0bb200d42189039072e41e41568341160a1eac084863304fa326a01ac03500721dac2ec84a90cbe0acc19f903905760f7201ac4a90ed6197c2ec8039095a12ac43389f3006a03943c882ad20724b2c50d88c10e460d023c8c2b3067e1d041aa8bbc8ed700e414f84a90ed61e4417aca4713c20bd447a479180720a7c3b587910952126426585cf10ae2c5492e869e8f2329d44f8890505eb0bd470f476b89522c8a05bcf350d3d00e605b80390e2b10c493b85fb06510dfe18282fe816f12a401c86cf0cbe17648268653095610c493a8f07016e4b7c8f4837e816f194c326904d24fa49d42ec81031e0e40e4218808d02fe067c57a8497073a02dc06b82cf05b22a9a367c4a908620e5c59046cd89a63cf2364c57f099e10443ea46c393d225ac6a289ce83730c4c0384039807217ec32a862f0d8649c481c91b305920b2c1ec83d7037200a2361c4a9007219542fd862f09321b0c81c8d8f05761b24367817d1166279c47e86cd14551b3e47a88a113c2287c366c15d217e3cba0bec1b502fa1334910417da59605f2364ca63148e23044f98a35120e1334274815d063a47bc28046c38072195431786030bf612ac21890391b1e2d546ec8ae10ae615ac1ec83d7072e04240ad8753160a071c0e182890a7a148408e819f206e324c64c87f9163e17d479a86e30dd21b443c18f6d1c0a269a01cc76b0bb240e401c83251e06148e1cb8792807300e4426417d90d2201444640398ed6176481c82bb02fa12a41cb86cf1166279c51d8a0d09ae00e44cd8f5b0f16148c49f4039895228ec26b810d0072056c0bc4039895228ec08684d7086212ac24c8d6d1ade15ac1eb89cd0be23e2436186c90d9a1c540538f6d007207a408e83770512125c52e86090f721d7a367c3970ed6176481c82bb086205f4254865f07ba3d6c3d5881b0f16056c0b391a90d9e0c7437487831c0a40dc77b923b0f211b3e00686cf12490f762ec84a909320d041ee84c70fee20344f0898f140a1f040ad8ed90dce1ba432d87831aee38144018a1e8f8335bc4de8a1f060e139c3e0480d898e2034536810d13022ba434c83d3256240dc4aa85ed1f7d2ba64c492bd09ce10447d24a6d898e12a4255817917f22fbc5e5815b09ce06648b68ff31ade2b745fb8b3113fa0f845f9480d92f200340868bf88fef131c446887d112a1fdc0ad8ed90dce1ba432d87831aee381440188988fef22546b78ae911321ff43fb47e9860e1f020bec4a90ed6197c2ec8a6302fa06d4483903914360aec33789f306760c943a08bbc8cdf291c46084cd0cde057418e894f0dce0cfc34d8f7682fb219c3b585d9207205f4192879282fb1dac50d85d92072298c2548a47118213344f9872306821d041ee858902f91c8e4338f5b0f16253c291c15b0d7905f62548a47134e175c4f982bb143610c4433849913ae1fa44068f89060e1b0c3648af11b421a6c38a8971063a05f401c823123e6056c047837704d235b45368af303861c8c2a485229653174c7a0476b89522c8c0da88490632003465c45bb836a1dac45985bb13351dae5e58b2909961daa594c8bf021a2692591c431072e4a640b48b2186861eac55a4857895212645318a75148e215c46092f50ed21dcc6d0865b0a02003494c815b23e92c7e4eb89cd09ce26e2395c5830e552c7600f929c962f49744e64b1593c2279c7db87730cb600342804b1389964ab2588c8eb082223ca587c4a90ade2ad626f8b54954f2f2c63f8c11154e2ad2294c7e90a51036e02180da961b0e4c0144b0b82d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2426384991036109421b8bdb106218247668a4d14c628ec5068a5d0bde185c2d58035001a279c1998f71014120c677484b3029a069c417d0291bc1206e0d4841f08ba148402b87e1070a077c262883b1bc1077e2ec87430cbe077c3f1c547107613020efc5d90c5618bc0ef47438b86247a0efc6030c0e197c1f280a1013a20ec8e68021003e13148b78bdb0b8e37240ef445d916619541c281a90a42137c4148acf039e12fa1c2c8b30a420e1465c838508ba06a4542841f0a423f34361d2f10c5e32221c2c45d0bb206a420f85210d8646547e68fe717b60e12361c261083e4c147f382bb149a298c44b800d0bde47ec948445d916619540d48a85083e1484129c4df11d906a612992c1035111462c49302835319542908c8d04a6082432a85210832114441b856f0856177425881a90f562c22228c0431191094e12988b284bf0d540d6425384be3c2c12f8521191a2c2c0b4852104be32341a18253225a20c2129c34304be14841298a990856389c86e87aa84a7097c290825308a2131c1a1815b0bba12c40b1826104c6117440d82bb14ee1b0c1188ebb04d2220c3f181a1256d0a461aa8c9a84c718341898a9a84c302d441f874284a70d0c1298263128e01f422c845102c612e486e90a9205215d40d6835523e60a442cf919304c220ba12fc1690caa23fc25785dd0c06097c32a862f06821184418c2e1121d1186338842b14aa206c6f7425f8caa14843c688ff0c5e118412f92f103af059c81d81d7102e20c4276884a84bf097c6f78a5483af075c52a4a0f81c20202487ce270ade34ba361c90f0d85280e7a78d428d871b0c532490f9e9e188c3b48da1063a279a431ca3b09b221220d5ca17035506a68da842b123e40b40d440819f9a027404088368a431484182860710c6192c80389690b36297c487834f13ce0bfc4e64863a2da3aa420f80d9121e0654431490f8a4218243038ea9083e015403386010856243c48fc5c50e8648aa487ca9b1a291486290891f1d52107c8b6834f121d247e754841f00aa14840ca891f06a2023445989e7139a25a45308e8b0dd21dd44a2c42b106e28343d589259e96266a48fc5211d52107c8b6890f832a066c4314893a3420c1c8004863841220dc96083d70caa44d42058a2a8a4345b4290472b819a2a1a2ffc56900961032290c5ff1d52036429091a5251a107c064806720f20824103817f21221674990910910c517fe7548521083e3b1443b45219d52036403390790a421b04449808d116628ac52f8a6112d214247a78a0d09b63b043b483651e22279a290cea901b241e4290872b040e107c06480550bfd02c66ef80b08bff403c21587430bfe05fc4318883885637340e388828e571484754841f1fe634fc395904b08b62c02290cea900aa1e3c754865520f2107c02a890f123e18bc0b181670e8610ac69784bd02122bd42b985211609247e754865511fe107a487cea9083e4b0432a48ff89ba4b6a464c0490816205a45bc5df0c19229e8168a930265225e5318a4d09da28aa441c16702c6042422c882e90c7337c6108ba31a022a1c66747dd89ba1f7242bcb5b17aa05c46224849949a29844f389cd241628ea41dc5650ad64732416cc310306300a3bbc7771865209663984f718e920363578bc2900b3d7447a47fd8b7a170c56b800085a30b4466a44678b7a17142e1846685a32d7467c8d7b17be0b4466047f7841e084467e47c194e21f1c5558422890f2cbc2438b528f231e4465847b99742313c0c08c1e8f6b10148bf84068f2734cc27e8d3c8a27113432a40e981d2144a3c8ccb909f632aa3bbc18318091a562fe814b226d080e101869522291cae39588b68ed71e2c6e44759a09616ea395c8a709da225a391c7ed14a223fc2778a2c8d9f4a8c31f46b5967e05d461845bb940616ea353c42b24e517e62f785f11105154e1e98418882b169441143df8bf21722153c42b1e550a5e2b38296851740d403e8e7e843717bc2f889c08273148c353821b0d6a1c3c0b6816b25b61b3c8d48139074222ca09cc44d2352159c2b0815b2136434408b8da70aa6019409c87c71aa6372c1ad8c83052e03041f582a70516250a153c86318d6321415383b51082211420a428b926e23248ac891e8437148c353909b25b61b3c22685650436130c21c828b11662a943da81170f8e0e161ef8a0c85df4a7c4e6421b8e461a9c84d852325b61b3c22685650ac222cc8d483a101ea43c48ee811700da1f1c6a9838518d6086c0b39195097a1d4c90f82ef214a372c2a0839b23f6499210dc3571a1a305c5ae8d0f04363422391c6a70a464b6c367844d0aca22cc39184c3154a10e408c4723a1a246a41d04529871a14a238ac2f726211c3e0b486b48df73034650847d19591bbe15f87588dbf1cd44d646cf8bb21d4227fc70f09fd1a9e32a8c8c8a2b145465b466f8bba3c022ddca0f147906e618a81b88a5332b465984fb194d0e36294838c8a47148c6434597846600a22aac2111c61148e2918c88871b0e3465745158a2a32e2294c4f709f23292292c1d505d1148e27b8c848a2b13dc65844ad8bbe10c457f445586961e4a1eecf8f24cd0f469788d9f15b10e465f58c4d02e22da21b4c7fd11290cce5e38b4b02e230ea18dca1b082228d2168c2d1048e243a17ac2cd15ea2a82169cc7301a22d2201cc5150ddd) (q (ReplayFast.packedGroup 6 0xd047628557037a286c2ae8493021a1c5c34e8f9f129d15767628a46837b05fc27187e919123e648698b6117c605c46248193040e2e7460d81bd2271155e26884cd1409071e0e3855d0aae26222aec34111fe0d1a2abc9a70a5f37cc3c0865b25aa26020e3c34111fe071c51a852f1e3e287a297c4d1099a27da0e3c4e10a5e0c6c0e38a468a5f37cc3be87810e22196c249852f25aa2812297c4d11409148668d8d4c8a0f13442668a0089ff3e0c51242a789323c041538ef52126350423e8c2689b705a43ee44d7812211ba0e3c4cd0936071a258c4110dfe38d21b6c4111431071e27f84928097177492190730b421944826820903420dcc848804b077a071c1b6428ba0e641341a185a10ca24b5c0b1828b034206541b99091077a45c43e39015224609941d0912920dd11be5ba862f16e50d1e26684d112f9090e269824285ab13342688a088487131c26684d12076281a0e3c59d24124b5c8d4834707a606840ca9091081a1f1c1ca91230f2e0e8426f8d2f0486071c16a4461a0f634e222ecc7d185e05d459e41238246249a1fcc2a112710dfe2a3832718690cd60b491fc86070d241598d0519ad0be67c489d8852b05a439f878884ff425420342618f2e06da0a5c14b205908c61608f351caa0c0a0f9cec102b63bca0efcda124463c420eec59f03e6150208fc1dd0c49029e4598035814e0d94118811f014e00d40ef89e31496270432985d9246e183c1bf896483bf029c0ef811e8463047c17c80a6834b28c4236411f814e0d9408f886314c1047e53089e7014e047c7a7842b0bbe48dc11881a50dd21dd431184c709b6389c40387aa84630aec16087eb08b906962ef8e7b063a1f3c0ad878b08b9047e053811f034a27a44ce89cf147a04342eb923712d60c1c57841a593ce29344e692971475047e01a80a7023e0d0c91b85dd0856131c3ac8e27121e11ac0b185651b86053c7be8c6b15aa499208fc99b246e25a44f3853b14c1029e4598a63023e0c640d280a7149a00342f7833b23863de431f877f0d720cec8e1896902d2476c5069231127d07ae06791751f65029e52685ef034a047c18c800d133607ac49f80a7147627347c4846f0e69029e42381691d8a13746c892a30d9e1adc506856b0efe1df435c86d1139a48c40538e4f12d207a414f829483d7266c0b485ef0c2e0cf411a87dd242a0cd47ce8a3b1ef20aec6f8842703d61df20d7c34b035d086e1ec83d7053a00a20f5c5d7021a2a3c3ad41a5834a047c9948230834b06945308a3b13364a1c3b786c703d5069608f81a5043608c6161926112d229842d3893e8437069408f816904360d24118921512d106be0b481af0f1d096e6918c1d08f634a20d2c11f006a05a48ed8655043608c44b49215069605462ee860f0c16089c0a890ad1d4e055441781a4846342e43bd865904b6298208fc9e714c629341fc811f046228ec506893f139a098426b8583012239d42ab92a30e0628548fd42318bde0fe430c811f08c21e342c4823123e64a8c13f833f0b1a37c43be84af1476273481b8a5d084e0b0459444af86d61b4c3fd84b50f5509fe2c4878d046247cc95185ef1be21dec4cd8a3b084e09fa1fccf7907f22594117905913810fe64b485ef1ef237c43bd8d851d1627320f5cf891399047e4f38a6308c2047c76292f92546098208fc461095e09c410d85e3006a3b1426e92a30cde0a9c6f883711dea1dfc3be877b00021c143688d85096221144208a4d133640dc44b8a2b139a41243ec838b0b2214bc7278f6d0aba0fe41fa81eb023e03341db82aa8963167c6978dd7212e1502257c21b1ef237c43bd87831b0a1bc425789571b62254a257ce8b0eae25ca230ca6313ce29842578461206e38143bd8d850cb24bd43b187b3147511865268035139a141c30e8460895f29342f792a3112e18fc3bd8f4f141a19649894461933629742ef85490caa182a22ec7431a5d0e163cb8d888667137c25f431f8bb6413a15cc8770c9d09fe2eb86ee84c30bbc49f425f8a8e18bc1f2425b924a2832129d0bf0c89075e7c68d87064100d601a8a4d1166077c0eb82531166298451d84d906ca2122129ca4d03be298430a923712d2211c1b289450412412c4f38769141a3d3c51584c7045e16bc94441d7806a22cc52681df246e25a40ad81d714c228ec2e784d906ca279c1178db683af077c0eb8a6083bf48dc4b48653209a19347838a2b069e297c4e68f0d13cd075e2ee815b246e25a442383650e86059c4f38d2f141a3d3c117831f09b64cfc50186e51336297435c875324620dec793893e8353479c61940db8e72069a04dc27d06a900d645980350a42026c06d8057083e1f8415b82b91b5a43c40d481d709be17647b3825b1bc1075e0a685fb114d036e04d80350a424b048258a0f0caa116c6f0409b806a1484130809b01b6107c3f082b70572075c2c481df2605075e20f8a8504a5036e01a84af202a026c2908cb9112e47ec01a85dd095e12c40b4852103ae036c12f41d7896244ca04dc26102ce00d429086550bf6075c20f87e1150a0adc15c8589046247cc0ef87510136225c36141df897209f413f8a8883af17ec301826102ce05a401a8521095e23fc26e809b14e61b0c0eb8461068106a671c87e2806b06a402b845d0bb21d0c45981a90cbe11741c285210352015c20f87e103be) (ReplayFast.packedGroup 6 0x37c57540e1a052012c1cb824b07be17ec0199039052a14dc6b681a70aca20ec973812d01c114de025839707be00cc12585fb2072030c0b18295059a44a432a862b222e4b9a1efc04b072e092c21880c30922123c09685371ada15942b9856b07ae0f6441d92e714fa44040148069052a44a40df875f07be14f229bc04b018619540b48431092204b41cb824b0c5e18ac31492e71f9a40e4070c0e115a914860148433264d141e1448b0d080d14162df849089ff0fc47d9431782560c5a26dc6b5190d135e61981731779130e2c491a8893b1abc406813f1761121e1aa8c8088f32e6c60b872b198d05c66238be102e22d7a235c487048e2f3a1a7d0c302363e8c85391fe86371e3423541bd8636298a061c04b018606b63298e4b1ade067c21893092659030e32980c28253046c08c8fa30251030e02581bd056a030c0cf928b037a137a0a8c4fb1905030e0de8151056a4344025847901860d3c2188b5502c63ebc24b83bf0bf6180c4788db2818748dc36081ad24ae030c03483a100663ab223cc4b706ca058c7d78497077e17ec30180d711e20e7215ad299009506f60258429261209b42ee812d212606f4883859b056a214447844759eae266a0a8c65302a206640ca804b26124a620a8c653009605440c88e4882a3054402541bda20e14dc1364151a612137c945404b809605441b290071e0e06f44bc8955132a25d44d18f0d0ef22622235c2350b1226bc51f8574848710ac235404b82a2194c0a88abb006a06f40a8847508f21274121804a893b10647ab8c8288f306542978e4b1eae342a23ac1bd006a4b5c20c8f5715f2320c623847717c205cc0b88d1d16be137c3588836871b019c3e84337829240b2187cbd116ae05c4620415982b212ca0dec035037a05441b2830f0a4217643bc808d083232345678cb905161e4453984e11796043450f430f82a2194c0de430386060e3417c4303881e14a43178c8909f6321217ccca70c5e320a145c41909fe32aa10dc3bd0a6906f60538151037a0d941a1828b09a6086a145ca5708320a2c68f84e114650a2e1b68a32843705441b28343037a029c20c8f3d0ede1da43b98da10cb6086c27f8c8315fa33ec18389c484370a2c26f85d10c2a0d9420c923705f21fe410d875709c21b244af42f995f22bdc2828d2f0576347c23a84788437086c3fc428b86ca10646928d1d09c21fe491b821b8eae25820dec0a702a20ae41a7834325ae090c0ca804b990e0a2c02584de82a306f40538151043626a44cc898505f206f40538151043626a426989851d821da46d0830312f64b5c0ad8f3512ed0c0e0de80a702a2086c4cc89a9130a05a496b82f9931a0a9e27086c8843705440de80a70436296c2698f3d0eea1bc46d889c88437054405382a709a63cf43b787750e221bc4249821b09c20be40b48db1137e08244dd42f9837a029c10d84e1054e134c79e87730d3605441a182f925ae056c0bd808f061e19541818c8d1fee064c10389af04b645b4848430fa3f64c541de86550a6a323217ccf3d0eea1bc46d889ba8437029c15384d31e7a1dbc388849302a2086c0b482f90412291a10dc1bd04350be62698f3d0ee6196c18d8502854f05440de80a7054e138451b82f902a206f4104815b0856415c4fa834713b10be60a881bd014e292424987170d960be2153c151037a029c50e84d1061e2924215821b20ae28dc20885030e6e1bc46d889d884370d0c32a8d2882a305440de80a7054e05a496b821b09ce138c4c3421b837a029c153816925ae054410d899712fe1b244c3421b82d24b5c10d84d30939086e4c184d7131505862d68e2d0a9a1dec32c903c82a30a9c18c800d037a029c32a82a702d24b5c3f4816102a234a20b0c9b1136e1b244e341518fd2136c2f7850702a227542e886bf12b105460b481610696498419b85c70436130c26384df0a0212640a845078e5e196436689d489b7134c26889b489af13440e342a7837a0d0c32a8c8d054e4b5c258c1951a290a9e0de8343014e195420c8d2109fe138c69441bd837a00d20fcc05503f1071e3ef8df2837b071c52c81c7037a0c644ca800d0fd227120e3c1bd038e269c18c800d061e291c50d8ec50bc6137420c92f309a20c6c51a894f054e12c223bc14f2245071e23b84e30fd20c3c0e38ec51379071e0e38419137a136c26e92f30d4e26cc4dc89210822135a0dec1bd14b206f44ca81bd13ca06f4283855d1d8a157415f8a390bae04340bc815b1b1210942ad85f11389157627f8a250aaf139c2ca8fa48a5f1f1c8b94507837a13442838ec513f2139c3f489b08a43137455b9110837b06f44d3847788ee1574762849d8a5e262223bc4d113010d1e1839002861f13342ab41bd861e27cc18781bd057e0d1c23b849d07a64ac4523897109261c3473d449d946a291c270855688ef3b1420c831b09ba10ac762878d0bb20a9c2908ca720f23fcc5148ea9097a34bc4ae8a9700aa0f5c0e18796868f134450d430f837a138c3f4830f068e155c4f08ec509ba10643fc8d4e868f13444d5430f89c61fa42f78245057e11dc94187c90dda1cb41b0835f041e0c3c1a385030a02035424e85831056209c155458381aa3b144d9841110322074155434789c61fa40e3c4d1136506f60de81c71d8a0d1c4d3855d9e3e263a2abc49309361f2a0dec1c707d6))) (q (q (ReplayFast.packedGroup 6 0x254303800f0a1622e40008e6715bd00c655e824f215e0e741ed800f0062119c7e8806b007e024a018c569073a0f6c0188201215e093c2b885bd0c1e4ce42b185b704d218bc32a8a8d0ca100c62de839d0c1e18bc263824f215e013407a83db0a8602d4007800106e2142c087885b09be436c21d8153112201cc01841539162146c45a4073841629ea018c00f0f461e9401880730d55043e85590db0f49024e85d8092812b00041b885c30a1616f410f82e310f5024e000850b24da227a018c093001e000401886610cce19b458c8095150102fe139879e816b089c563409380020ebc1d88b1880f700dc0da400f801e043c2de8ea9036a01543a1400f957a0004087800f012601ec18b82eb06e2158c2b8850b159e180c87282691179003e55e800f03ca170c05a878d24e502d60878093079200cc007867102b217140f28057089e2b12007c10f0066024c1e4856900f63a64565800f0c5e192c05a85630b7a378c02b8742816b02d43c685690ade171428585630a1a144428787ed1bc602fc02b87e102b21d3c0f08518801f043c01980930ade16f40078743008601542ff841a801f043c00786030c0e01ec5658e990a1a143c01993210126170c2e285bd221e054c179816d03b22a420b6c50d0a1e043c01993210ad215bc05a87ed081a010c06e816d021e0f241a284df03b61f920a9c50d0a1e043c01993210ad215bc53c80b50fda1034021816d0685003e03d8acb1d32024c2b4864b016a043c019856f0b7a003c01a874309c6139c02185ff1025003e2b4864b016a1434287810f00664c841e4856f0b8a16f43f6840d00862b3406e816d068606e430682f30402003a03dc50d021e00cc04983c90ad23ef4809807b0aa1024e55e810f0126079c18b856f02a6170c54f82210979079e04985c30b8a16f40f3922a8443116c5774093821e0f040498153021e143428785bd264208843038743008a011c4e142219596043c2248093006a15a432580b509c60a2a049c10f0782054c08785690b8a143428793210892024c55e81e51d322b2c88787ed016a192c32886070c5e252c54682f303b3076c1104093821e1434287932102a6076430390af01262ab4110d0c51385076608785690c960cc405a4153821e15bc30483cd0c0608840a981d91fca12ca0ecc5c30b8a16f475881d92455088608785c50a161434110810f0c0615a432580b506620f060198abc866311243f68b24862f42748594221806e08843a3410f821e16f418b410f866242bc026839d07b6043c01f83cb00ce108a087c5c321b6120c1e0848f006a051c1398a23021e2a0a1cec331215e446c55e43318b7a093c18bc1b503f21d0a13ac7430369093e2b785c3097a2af4127862f04e90ad627184e71025093e12785bd0c16183c72d8d7c84eb1ff426f424f957a42bc3fe80010ad2142c2de90db09be093c317816d0e86192c1ab8abe844f051455c416d8ade1444287816d0e9d0856171826883cf437485541d98b7a2a148ee860e80b7016c02a8422833b130c31d4177842a29fc0fa4171962223f20b1cf9315c9036e0bb8b9281771e4c69b404b8a1a0f4c7c8403783b22bf405d803707be012a05dc04b006e076405d815103ce036c1138275033a05c454c40bba612058c05d40db8096076401b80db044f17643058227062e3eba06dc0db02d20ad2168d10710a209b20f3c1d903ce0e347e641e7a052036a0b1c12b2159036e02581d902c600dc06d82270c1602ec2ec839c83b30cc40ec8037009611ac84f900903f21764758815105ea1c2430785650b0a3fcc8b68033247635b40f3819505a111ae0ec80370096176430783df80663232198c04b006e07642c482f58bb241dc019860e856b00dc1a18c8c82e7312c5f281731a4d076601b804b05ea0ad4019834303b2183c0c8819906610ad617a803700963ac425882b485eb012c0a880371d620bd4571839d89be20a2198c5c106610c3e06f808085eb00dc64642cd99f2305c17e8cc684eb137c2a3425f88520ef4247424b8b8210a49628dd08393072467541d980663ad20e4cce31732338421f8c4282e312dc248416380960546849930902510386125930f0f41002e1f0800a81af33e423c8cd48187331c66a82751735026e6428151191100de061804b086200dc5aa8dd90aca15ac2b7809b0a2638440198491212606440cf8c348137012c01b8dd902c62d542b785651b1e106493884310186195428985d9068200cc81c849105ea44a48498191033e20ec1c68c930fce11d201bc04b0862030c07080370136195426e8629069e097c0729079257e06ea04dc04b006e35b42b78d6f08320384061809b0caa427c317862908ee28fc0ec8efb15fa05c4187885708ea11ac1838920813700dc07080c30caa1374314834f04bd00de02584310136064401b9079092100de04d819125fa0654070804b0862030c32a909f2012137431786290a6a2b7424886070c063b3401b887b05a1026e0b484b9009610c406183df01ae14dc3158629072e247c04d8c8081af012c21880c30a6e18a42a683970956180c48f90390ab610c40cf849702d2058c84b80d7059a0d540e492c3256a0e722adc3df1901153629b862907be05a40b1804b0862030c1cb891f2072124484b819d033e0a4c2434537818619521efc0c314f9038602580e1034f) (ReplayFast.packedGroup 6 0x132c7db822f0be614ec3b6876f0eea25d415d87110de2112c08383d31d26372417981cd04a2092449041ad93ca27844f3800d1e2d06962d090eb03e629840f989d512de0d944f88e8b0dce196c50c88bf05720d944f889d50582217c26887790b4208240d681a1034a424424c933283e70d942d081f3001a40ec10485970572276c26381a10afe424420787d483e707cc15c85ab23223a2c37487750b4240ec10484c7033e06841128ec10e9a0dcc01b8a13124e4c2432e8a311e4d16ae0f9903b041226cc263815b1d8239148fc41f392b221d44b482c109a608240f9895e870b1f646f28310834b00dc2ee85a10ca248dc12f8209207610ac162815b0342131c1c2817906e64cac08381a48b4f177c3a982548513016c144459f835a192a2cbc779035a029a11fc23f0395164616085f103ad162e21484908a4b0d5c640407f86f6149202ec07f00b9161e04191e28b0b057491286a11b29160e2ec864d079a49d41958562828f2b6c0a343ef874e3d1c1f745799f8e12422a4c2751e590f1e7938f45078e180c829424985420922253cd5d01590f8e1da81450cc50f26019841e815b31dc05681b4840701dc7e241c9a04e3eca056c0ad18ed057e349815e815b02b467b413d806e2302056c0ad1732066c66f40ad8b06310c1f18cf102ae02b460a8549027a11cc23f8ce300920efc3d49149102a032407380a719d613e42708cf50406116c253413d8146160c1f18cf102fe04f41e483c5077e072209ec0ad182a160c62180f107c633c40ab854902fe15e4038914922da03245ac8ceb07e23ecc7e5867719ea1a240928755027a2f4c6698293204115e62c180ad182a310c078817f0092015467183f30b0a1a2c2bc900d19a5161633c86f9227244640fb8b5919d6430467043e387c6160c62143e3815a305423d817f050a33ac0568c1501e2017c343867f01ce056c24c9009009e0f8c5e98fdb10664bfa142c47b09f60a122c1c19519bd11c68fe84708af302b460a813d02fe049423f8cf68a93427c63b43e3a17a129a0f5c2cf006d04563078d691d4502b60a481b5037604545e98191188603bc67b80df01ce129c0568cea800705240014115822a152466b41158a4e310c0798149022a33d4810901908c633c47a38ce102fe065c67b83b1173206ec02780df19d62d641f883e109f607aa08ac527188603cc0a481150bbe3cb484581bb009e05fc0cb827f19ee037c6758b9919c6102c5ac84f907c60ea40f5411581e6052408a40ad82fe065c5cc8ac300f20fc404cc0990159074e10981d28aeb03ec0c88f2c82eb05d403b934689ff2b0c27f43bb87762e022b8d2191c7911c623884be8adf09d4731444f9d4e113a0b1c1630ea909262c08f050d760922127c275049e3b94908456984ea04da2b1c65324dd101620686370809157e161833b23a515760ad87b0890b00cc242455b8c32157a003c00725d515462f48c9a8a9b177421482548a930b84849453f9fd6405229bd2650246104449782a112c1115e16e845708d514d6269874c828f05fc0a38ad88a5b1df439a4525846e165a1f7cbc716f206145da4009819e0fbc004451ba122101c2ce9320843308648db45198afe15e450945138b9e173452045118bb615242c3853e8a1f10cc16d444988923782286c2bf021a05e2285c3db06b5141653b89ae896747a41004147828e0e9a242c5df0c1e0b641e6400180023a0a19bc001066d052e000814a84c70004131448380021a5223cc001261d11de0008524885b0004216446b8002420a233c001251d114e0008f54889f000489b4449800248ba217c0012059094600082508837000451444138002223a126c00104990ff600087c487bf0004358406180020182031c00100c50f6e0008f22839f00040e7428780020a1a1ebc0010cbd0f36000903885d3000417443c180024b721cec00125c10dde000916a8663000471242db80020b6a03fc00100fd0c5e00083fc8207000408142e780020b9a149c001229d0a2e0008dd284ff0004847427d800217aa13ac001205509ce000903081ff000407f42698002114a12fc0011a5d09760008dd684b300042ba425580021722127cf4705a109062c78a6e844f15fc44a42259d822252110c5a104a9087e000891c8403008401383d7036d02562dc8094814346a4050413187721fd2050d029013e02841d3801d00ca04c208dd0f1023604648688065003a10e46c480c1074d07c65c88cae816302848e480670161079e1e9921683cb342c1f88b9a83c31ddc64c41db8002097413e41d98d8239247258258816340a404f80a10526007c058404b87a636242048669086e15b402541b999322c1c619416da3b60902052c3d316060b240524159800212dc7aa404b809609fa0a9c4eb193101ce1f18072821f4aac2c540d38792097a026c13d009900fe255803e817f139421740b585861eba04ac5f30909024e2df822480e7034c20940598c6212fa026c20510d500fe28287f2801f065c7a34001801e00fc02a8ea90001003e01f80590092011400780be807f00042de827480032af400090a280630ddc4804001809a143428780310b7a00fc3068033264218bc00785c3000242bc03988bb152229e40ed90c50a590006026800f00020dc42858b27117101ce2de803f009a29f4306404d83e200c201fc0310c12)) (q (ReplayFast.packedGroup 6 0x3f45f28d150d5a02b406a80991a2e07dc37e802d01fe18043fb8cff0282014a04cc269015501de0a481331e62081c625821316c601dc0798be5154603ac694817f032e2e7c06588b31156138404c421381be05240dd420b8aea312a030c06100ce360a102ccff0416330c67f8205041e084c6648cd7049a34aa0ecc3bf102a122c60e847302ae34a40db87a916c6039c06c8d21173e49241f891390cee1a243aa83d717c907261d583b11a320d9c68b4057843a015a0e2c36707fe147c8a38539038a0fec12c41b9842e015a0d4d177004e3f820c3c3f30391061647e8187030a06d40dc418591fa061445990290352237c70c814922563cb20c3c1b503c106167a381e1053603643dc8187030a060c5be4187970a061c5fe4189885211947a3825d0af103ee0ec80fb1b1e0624833801883130a8c0ec80fb1c96210c0c441d985460bea07dc2a3049e13cc21881b501f60c6416d812903b20c9c0068c8883b310c41278a3b190200cc1948fff1ad2323c5de8443192903ee151818904e210c407d8491092e12ac1a981d881f70a8c12784f3163a10c407d84df056906264b482ff054623f44598e21139a279c912925b02ba00e437386e9060a266c35287750bbe4bd47508a3b14ba15342549309063e0b1c162811d1e8e0f0412581890f8e028c11042ff92d23adc3298a60854748dc4b4836513ce22cc01b89cd1d161b943a284ef0b060a8c1528841108a27344278a610a9e297c17f85f5232214c43e6830d0759153e4278a61139a047c2a74583939a09e452f8f070ca6047c530854fa3222972277c9cd1d1636843768db5127d0e2e16d8356812b09ec09084ef0716025229dc169010114ce0c881991c9114862ef87b103221522289c439005113261168640872f0cfc7ad858909920e5a05ace1b01690e26214858b21260e22166c6550599142628485131d6d022e2f1808a8a27194c4f8450993ce003428487f9083248dc834450f899e15fc3ea45098b46069426785090afe26b476087d50ee61dd4207865b0de227942808db1093225e43d88faf1d8e4242284c57f08e6279c267800d0faa3c5c3fc89e1034a238c0da825f255641b44d6408b89ba022a01fc03f1d5913ce21892750ca60cca1f7cadb15b2041c1f744d789ae325a276c1030ecd13262b686491ba9010e1618042896710c41d98ab4895b1b44351449f8ca6401a045d1952096389c215825501160052247c29d04bd0bee3298582802b005417d407f802a01fa23ec0150b4d11a600a850e88ab00542594201802a0802219c0150ed5088600a822085af005416b40e1802a0382213c0150a41098600a8260852b005414a440b802a1c3a202c01508a90eee00a84ac8273005409c42ad802a0ab2049c0150125078e00a81e2816b005405a43b3802a1eaa1ccc0150f4d016600a8058821300540844397802a37ea1bac0150f410d4600a879a866300543cc432d802a1e5a15ac0150f290a7600a878a851300543c341fb802a1d920fcc0150ea506de00a910c820b00543a44081802a1cfa038c0150865016e00a870a80af00543834055802a1b6a024c0150d6d011e00a81b6805300540144045802a01c2021c5df0799006e24f85008033097c26f40178bbe137c12f842b05c211b200ac0430092016c2038017002a006400d8375072e04143d68035008a0154270804680ab0e5c41a4045820a0e5c02280430092016c2038839056a0e5c021804900b6101c40981f90731011602280430092016c203801b0032005400b8374808b219c0fd839700b604143d680550092010c27685951be61dfc3828035008a2eb402b88ff09ba020421681f925e101160218049008a016c1dd847d20be202a0fdc0430092016c2038397106a207c205828909c21954023c0430092016c203881f020a1ef41cb8047065a07ec42987f119a207bc60383510fa50a2608287bd072e029a0fdc835080a207a082c28902fe011402183b3074e0e5c00b801502de0a74196810510a620d43e981fb103d0a760228043074e0a741988866850f0a1c6e442b58f5a0ad401a433189d613cc40b429d802e00540bf816f19120c9c64c4035806a23f2082c34d020907ee0548049008607ea082c29d020a0cc2202c38b10a509d613a8ee487f315fc9748626849f12a42ee825f049e4c221c4ce0d08d2123c2f382f6861717d43e642fb82022abc0b742cd8566341405641fd83fa0b32179c2a110e10ae61fc8966844b339c1128ce884a313ec27e8cf284932094638422589ee33920f9ca310809069682681a4835b00dc443407f80fe3c9a0bec17d13c106962d0859f034a0d9415c8351035a172c0f989f113aa295c5228a6114d6186416085f7084e126c2648a1883e7069415c8351035a172c1b281f313ca27844f389eb09360bea0f9c1a505720d440d685cb02fa07cc4b389c52322294a0f9c1a505720d440d685cb03e627344e8849b1df226ca0f9c4270a26153a0d6c2b906a206941b281ad12de27c442e885913aa295c5378a451e92109c0f785930a120b0430c8e8b05fe09e437286e306160c3415287450eb614c429985d307121ca20d6c2b906a206941b281ad044a07cc5268967138a4b8c7db41f38b4207ca112c9bd1486258c8c88e8b05fe09e452086e5060e0a843a2898f23da24ca0f9c5cf084e153c4e6895913a6) (ReplayFast.packedGroup 6 0x2c5f2825b2492460c12b8a9501563a6c0b14041a052003c0048c1d00162f9409d8b6304b606d40bf819318962a8c101402d801e348c027802d00823482016c02d001e348c0048c1d00162f94076813b04b6492402f8c8d0d1e039c0558725009a128a016c04f001e348c69484fb1a4200b41d283ab01fe1072016c00f1a46013c69484fb1a420374646800904b630740058be5027600b401e8053087649541e1837d00a210748a183630cae0fac3708d1880a7003c691804f1a5213ec6908053010e3234004825b00ae0fac20084031a321254030838f03ee14ac0f98d1680c3003c004825b1a4630740058be50276426202bc00b17ca002460e915b1f86312c55181830a2d014e0078d23009e34a427d8d2101ba3234004825b183a002c5f280ed027600b401e817f00be1a1c345867f009a38c40288d1724aa407c0f5811080a30f0c0ff820502aa0112027c00f0012096c027804d001e348c0048c1d00162f9407687c3191a002460e8d292492060c06c8c4b10023452027c04d001e348c0048c1d00162f9409d802d007a453467f800f1a46002460e800b17ca04ec1028d1724aa128438e871f0d0a19fc37a8309203d01360078d23001230740058be501da04ec02883b507620ee41d581c91a42345c6958d19191a0b5c67f804d024e1a3436e8fe11d360c42026c009183a0bf40e28cc8801f002460e800b17ca03b409d804d00ae312c0398c8d001e044413b8aa2801f003c6908d290012307402b8c4b030601cc47e8c8d00c2002c5f2867d0d061a143aa847f09c2138c68c83bf00a6013c469877911b101ce0048c1d1a52015c6258183009a003c690800b17ca03b409d8c8d00c200dc088851721f619f4341847f0ce634641df805319fe0bf468a8cc9033606e427f8b9e80c3002460e8d2900ae312c0c1804d001e34840058be5059e2b940b1867d0d0611cc23f86851a3243f41df805319fe22dc17e807280af015c2588c8c80af323489e8d29009a003c6908009183a002c5f280ed02762e7c92480cf04560fc447e8d1909f2323469381571b5648fc5b188df01ca01d489c81d90cee19d422c86810cda345c0898097075e0f8416783790d5101366468aed001e002460e800b17ca01341e283bf1a32015c3aa847f1a51015e68b8d210012307434586f9223a34a2026c43b001e34840048c1d00162f94076813b005a00f4646881508e60494346868b0dba014c67f804f009a33240dc80ad01aa083c71883a91a32427c0ec4053801230740058be5027600b401e80550c1202b469580d5076e1552027c2cf001230740058be5027600b401e8cff1d36015c05680d5041e38c48a983b71a2e06a4695400fa2da3232005cc8d00c23234007800b1896032406c8b9f009e014a039cdcd1991014e6918009183a06040788d2904b60fc4897805e809f323400780df16c603645cf800b1896002460e8d2907e23f2c693845b07ad003e8768c8c8017003c6938c8d0016053c0048d2909f2013c029825b11f206cc06c924880a73234027805316c634a40078d272312002460e845f1a2e0ebc039913d173d014e1879188809f003c6938d2909f2002c053400f81ea323400590211a46003c053804189f634a2007cc8d01ea4084004825b191a46242318d1705062d8c1f08a0b001732340da8c8d009e0104007918925262d8c21d8009183a348c09f8d1708e6064c6948b9f00c2032c27d83f10015013e0208d17001e348c1d88009183a04fc2398c4b01e234a40c1805f0d1e1c94252800f1a4634a464684fb00c1003e64680531896003c5cf80d9032648fa007c3d708b6349c0208d1700a6312c0278d21075e323497e8d290852002460e807316c601f4007404f809e3232029c3d702b6014a030c04f1a41014e2148a8a8083010422f83d6808332340048c1d1a4634a424a83670082440c1788d211896060c1424041801234a46918473191a307469390e916c60104625858b231101060c18174801f465423e4009991a34a403b8d21008200241f8800f173d00260208f470082149c62580f30012348c03b8d21076a34a427d805308e605fc0cb8b9f019e3ecc33b867b0de61c8437584f51a4e40641ae8eef08c610ec68b84a12282051468c8cff05ba09fa020c05317ca010403081911896069c551406180822f940a481b101be2a8c10540418012014c2398d2300ee34841da8d2909f62f942ba8c4b01de39a492a80411a2a018408a407780a6002469180e700ee312c04c80d3134205fc0cb812d173e406403c8be50156050c07780eb154600dc26f8f692305034e03b8dd900a502660278053087601dc62580091a462f94069814301de03f40888681013103fe2008d18813301dc62581491b3605fc0cb8099173d03f685e8aa280ef039c0e840539f2e081c62580091a4634a40bf8197173e01e48458be500a601dc69080e7015603f4551803723060f7c2ef8f6712d903f65f280ef1a46050c03c817f01d71a4408840ab9066495204cc07902bd01de27d80a680a7312c5f280ef1a4e05cc3488fb08013052403b800900a604b46cd4053829204bc020c1991a2900262ba8c4b00ee122c68c84731a5234841d483ed008205fc0cb8b9f019e10fc0c380091a2e0d8c39384f52242349a020cd2900ee122c68c8d2107da0ea4020848908e6398c2b78f47004a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a84071836a4134039804f260601c443e4073a09a176403981b5059e054c03a8907038a0c64006817914b20724960815b02e63dd42568d948393298c52384930e221cc44a441c580e601d4483815313e6071426384dd0266291a0e2c07302a601d448389f302ba3b6437386a514c6363c52c84e51b2a1a7a03ac15300e606d416783d30392355c0e690d10396071425e834108724ac43b38074839701cc0da84c7039507361e98d5700e607240a985d9036a0b3c26084c70aa20d3c1ac92b10b4a0d041ee83e483970d5c2a841c980e60c6400687e90d3d05e62188d6f08a632220a9c5d900e606d443488b3118204dc0bc88ab1ade0f34195815282f322cc460886909d617bc321877d0da205e209bc88d1126221a039c2cf1d8a00dc09b8875114204ec03981a5111a0afc7df87c90bda200c455413b834a230209bc2cf07a64ac40d781a5006e3b1409b813b1156230444687c9114101ce1e9829502d20cf4260862f00e5071e1ac8c80838b17646c7844d0272106c1d084c3154901c61e98d8f00e218b409c8049210a130c1d041b9899e132c50241b78dce0484272815d208906ce2bf8a1a836318bc6a841ad8aa614a20d4c2c9059610c415a41a7821a28ea0bccf75110d04de1a08008803b008c00e8103008d04d66168ab323b104ae76a8b8b064e2e22035c135026e01ac012802303ea01e2073c5df0a0e0b1447b40458796039c02240038bbe000c3c28337080e0e4c2ef848d025609fc0c8847d036e07ec0bc41a396d62d9427d8b6683332fa45f384fb17d9061e7ff81078726041a00bc0170c5e121200bc03309be005c136810706f60bda0bcc4090ada3aaa083c4311ade059c23e40ef89ba131c31e85df030e18bc1e682bb063a05e437286e70dd23684083873d0cb61e0c3768e0506be40dc182869905da07340d192d50332287c1e380ee834726cc4fe84e71c6d066635e92d5125d061e24280088307131c053818702b6060c7ad819909c632e40ca8d3e8333282c35e8938830712e40ad862f0c56065c27184e7138a28940c18d452562259a0cbcd11032a32220c3c0a709ba131c0c384e30bde3c7c3218a050f021e0c0e3865b0de2287c281874b06be36242078499060a014c759862f0099061e05384c71416061c3158201138a0b042f88e751f7e196c4b392d5144a0f4c0a1826e830f1ec45058f5b001224e431984c9144a27140c1c9390c7a4a7c739858f0572050c81b4181918221c4264889882eb37e40e54173835a1a7a0b1c3a110d20acc03b91d882bf15b42b0821504d5055e29488fc82ab177c16c8254829312dc16d41458c0e0a1a0a1c59d07a611e498a8057072a09820a0cf992306320a09fd0d3023504ee6c7862b01c104c61b488b281a3045c6dd402b842200ac06881310bc104ce0ae850c825f478c47e412d868a0022093d1d7047646da092d0b722dd002e0aa800a822b0b6c22a847c822700dc43e411189fa110451d40ffa5da27fa07ec59d212103e62b08296801700dc00540f380ce0862078c1550c25034e18d80d30caa0022077c51d145d03ae10d840d0831034e4d7826520c228fc18d865101ba097c06940dd86560cc2069c1cd066205ac581829509be465425e80290b7e07541a780d3036a0e82069c43101a6227445688a90e76282a069c8b3052a21a4272843109be46541c188690cd6034c0908c2b166e2ecc1118c2281a7221444488810e7621fa067cc97193213e464940cd992a324464c40bb920e23f427188fa80ab0cbc8ca8028807b45ec02a403b807a00ea058c54d05c210f2055d29f110d02661598c74812f0e1c18540878b120cf4226407d8c3619541a1800880f70acc25340798a82463429e407188a201c203ac359186901c60278037036a3b24027807121a2444455b8327193501c676491a90d8a32dc03d804f80e2177c31a836b009e01d403e856500f101f603885e5067601f203ac0710bca0cec03a80a700fb49bc1ab4079a2623fec2b287c723062a64564871a809f22cc027808d060232dc965825f1141013e1b58073116601c42f2833b06ae221c44a88c1111a21c473c84c9253e1ba444c858f0f0608a471b81e3009d01ce1598077015901c62f2836b00e2354c7218a9d1bb60e040398a0c80e301e41b580ad00e2499469e84d1024501c603c85df0c6a159c2b285610bca0cec1b580b1053201c4043807d0369021e38d8a99011203d40b7807d96aa029a038c0710a2a2bec7fd407980e622ca03bc2f310e901d624285e480e7326c038c5df0c6a15945aa85df0c6a40242978565097a10ac40a80ba80df10dc1b740618582105a02fc4d507f1012e6b7804a80bb0dfc1d0405786ee0172024c04914cd014e181879080a331e460182fd18c5013e27188aa809b177c1398432808307e423e827d08ee01c2007d029001e010461c400f801e013402084db0346013c17280371dba03e407b829308d6145456888fc809f010422e804f195a0514007804d0346303407882af15a2014423d8125194e1a2c5a4802b0552328402b806f0796437c029405781ba108a029ccb505a6074a028cc0d055e2b44142404f8082003c21684da80830104007404d801e325c020c14f088d003e2a381b50a8e066c1c8400b871a06c2004cc8d005a01045cf80cd19ae032c5b180cf1a4203240078009183a) (ReplayFast.packedGroup 6 0x3ec56940538bb20f34218803300a618bc31982f500ae040490040578bb20f3402b83250309015e07d83570309014e2ec83cd01f622cc0da801300a64b041a784d703520d5a029c5d9079a10c4009810108a63b5a027c0251951004e0098003036a158c2ef800106760b0c8d3839706620f341598085090210648ec853710a9004e2ef801305860f340008013067606d40018015804a3222009c00306ae11540da800119320094009829d058e005404587670c8e020c5a08b8b0832450c6498c8f037a0fc41f084eb13f5011649f880f124d00963f78722802f12d41d94005803a0964233823d0472011a001c003000205c420c808d0ca632aa001c005036a000420c8002800f13447d2400591fa241c003833b10d2000400284d111ce234427387e911b9001619e833b036a00042a883272582001400b843102523764262862f0ad61122009c5d90799001e47189070026001a00bc7ed1c39004e19f800111e6232c26488ea800f000400388d7120e224c34f400791fa233c47288e109ce1fa446d40058aca18cc260400382e2320a000c3d3000e413400180010c6600143178f02800b142c1ab4001800e13740008003036a413400290d1023203dc78a8524800b001c26e800121e2000c1e980131f5e00147e880f500da01943e387b5002e47a40b7839f010603f200bc00702920016001904d1f420d5c00240138002001c26e83d68003176400b8007000606d4826800107ca12dc12a8ad3190100062ec8003002615bc00384dd20520094581833102d63ef404f809d098616cc2038235083e099c00081c3084d009600380032052176426e83d3003a11543b38d6f083e3f9c28d401780e621f416f8003002606d43038c9b00064134003838b002e0d5a009c0070006413426e84c700e6004c43e886905be0c4c0318faf116622ac46088a10bf2126c78e40138026001c3e385d9000606d482683d3004a0f040228c8907ca12dc248804f00a623f402b84f11416356c49b40579286356c5084053800606d482680bb09d613945058d5b1275013e958835b190101160da917102da1492012c02500260114003862b07a6460c8b890c11f7a4ce485e83fd25623624766801f243e3fac09240458026000c0da904d07a6011495881c70a7e0c6a022c007000606d4012862b00e6004c82683d31c8631ac90183db06ae3fb2012c003036a3232009c013000e000c0da904d09ba0f4c2ec83cd003a3ffc8a180a50a49004e00181b5209a01cc00980451912009447e804f133e13c44c9404f800e000c0da902907ca020c25b8114808b17640098007000606d4826807307a621f4434810f003a0114041814902dd0116198835703c1009600181b500a5004e0f38012802f12dc1984013800641341ad80059fda000e826800709ba01cc1e98113009e001400b8187014e011403480670166015c71191a508120d542ce80cd073e000c0128201203206640cb8b9b182e34340098d0a80af0114059806500d201cc0038113002e061c002804f0bbe413426e83d30a5e40540d58355262a1694038862b00de11e402b8fd1008d01c683b80f921123162037c007209a013c0228065016601cc0898017030e001429781ab06aa4c542d283d304e201a480a80e30192019c0bf83eb0c5611e402b8143008e1bdc899849d00de31e4635820f171202bc33b86d900a20c42037c60518d62cfc6458c851806012e0158b88808b001c0398113002e061c002804f209a13741e980450a5e108c3e38833077a4c540378355193606ac3158317017207e4130802303820342022c0730226005c0c380a7000a013c82683d31c460d540669009213e000c0dd8ff7029e0334806909f02fe05dc219819301ad005e002804f209a0f4c00b8ea91fce388c243401780e6001c0898005002e051414e816709ba0b1c315804f209a02cc20f80e701c214bc2434017800a01cc003811309ba0f4c83b8561057a005c7f39033020e107a00bc3d3000a41dc027904d1c4619a41aa80b31d523202002c0070c5e01cc0898017009e177c82680050c1e182c189831502aa052c25b87bb2012024c02280d90095001600380730226005c317804f0bbe05fc82684dd07923aa41eb80710f7612dc131815510f201d48fd9315017a03a46e6800480eb3aa41484071829a10ba027c0730226012619d8294800f01cc1e9904d000e01248ab8d57098212f458e843900521d9c041804f256216940f38e4306ae0222027c1b506b23264027836b056631b4902926509d63412027c87d21a230d2024cd8d087201cc089836b232a363c053810923fa3b1482683d30092081c8989009213e40648aa88152632013c811826e809f013c230807119b613dc66c404f915601dc66c8c1308f63372024d04d00e6044c0278d8d0b8e0dac6c780a702123b1400380490c5a11e403a82b300ee09241e483551fce033a024c049009d01d66c780a700e6044c1b5810923fa3634762904d089a11e41598075049214a468282b92372138c5a58cb325e213341758c5f048e24ca03ac1cf0792367c1e889ef00e3341427182b8800f0cd404383d31aae06d48268d8f00e601c403a800710f901d619d82c30093051409c400780e641340da80710bb20124003899a80930f4c11d83db0c5a01240ce8f9d0741001e159920318e613344c8891311aa)) (q (ReplayFast.packedGroup 6 0x4a62060c0011ab902ee00083448173000451340b380022982058c00110e502be0008888815b000445640ab8002228a052c001117d027e00089a4813b0004461409380022412046c00114ad022e00089d4811300045354087800228ca042c00112dd01ee0008a7480eb00044f84073800229ba038c00109bd01be0008a1880d300044a0404f80022532022c0011489002e2fe806d009e0114192825f04ea002c0da8001064e0e9c26f84c123fa0f641c680c0808b00040368399071a01147758e210ca90116027806d071a360c1cc85fd14e2114c218848302b2446c3038243001601140f891df00d20152036c0010686013a034ce4b08420444649405380020d0a005c001009e0d0c2fe8275009e17f4303805322360564193845310d2090c0058055000210c44348e211c961b044748ed507461bec21a88ee80a723f402785fd0c0e019c1cc800108260e345388d830842014c294406780024b5a032c109097e11c426085c7247a15cc0ba4063954a13b41d0404f80aa013c3e08afd00b3181c04d85fd01f622cc1518483006a015c4168c8880af040c2c3816e80ab000432a4053896a25b2027c3310002014c2fe91d502062c0c02a840b23aa3b9c02780f114e20e342fe860702062c0c30280dd08d60f3421b8029037e3f7c02b840b23aa3bac1ad8373084214a4097405780020d3432a404f8bfa0e3402b91d50206016403180dd0502013c23540639606015202cc05723aa3184205838d1b063b9c2fe81031606181402c823b1f9a0e844348063065e3b6c09380f3005235ac36b8efd072a3b2a031c0dd08d6013c14791e280b3102c6c191d51dce3bac7e680d302c5015e198800100a70e3432a83651b0617f425b821f1901013e2e38439086e386c11f8028809300041a440458ae2325a020c001008229942728a5a8083000427584f1149d009e000812c802b000432a807a8027476c0b28468800f009c00f804080070b1423b40018006015c01b80150aba012402b80010006004c01b8007002a013c26880ef0d7a0dac49780450aad013e4fe89b309ce1654160855d04a5005600980570092013c0008a2509ce385c3c0865b00a6282a003c00d0092015c00180370026000400a89dd13b61fe42ca800680af013c001800100ae0c640b4800d1156376420c813103620a5202bc04f111a015c02c85e309ba22ac438836b0ea200cc1c44059809e0124009805909ce165470b877f0f021c1432d88ab0862225482f838711424b2c8388d7680b3000444c4057802618f4000824503022252027c01300ae1654027805900c621c4055888c80c7016402780570092004c6f987810cb61dec6c2805313b6249c73c89b280b3004c02b800300b200dc6f987810cb60dac02784730092060c02989da80b3015c024801300b221f497c88a10cca225202cc013026e013e009804909c6013c44380150fd221f202bc0030002226401b8057002a277202bc049002600040018899006e17bc27184730306190c1b5877b125e361473c89b880a7134496a404f8006005401b4049809e279c029893f0092004c00092a3000622cc01b80a708620ecc2ef83cd05761ec40b3815b1eb60f1c3db83bb063a1ba43c18e051c12272a029c01300024a8c17740498006029c459803709ba02c447f40138006004c1518048809f000c45980a70abe00da024ca630027004c460804900021062024c0030092127c43a4049811a000c1b280010ca63c1c32587911176221c2b08899111a3c3483b80331155009602482248027004c04680248093094467684f919dd00960018037109e00940018001093e194c15985370159009600086532649004e0008025083206f46418003006e009400081bd0832004c0278589259e014c0248003006e037c5549293201a10ca029d09f2012000c01b8ff7055a41e454a911f095e053c2c6854b24223722024c58900021064001826b147e08dc0248046809f00dc0a08b5f1a3e03fc27081ed12761ec4024c1951a1500960128013000206f416a841905f232aa012c0010026000c01b833f200a0094804881500a63e6402482010736015c4ff8a051416013c270849b03362eb202bc2d5012206f42374053926a24c4029892880933e640ca804f009224d44988053927610442708eec809f27fc5028a0b09c2126c69a40498122068a012c4310f6200cc2ba8490802b01240014013800600dc26e842b076612f2001c015036a004c0018001004a17641e681510116013c27484eb05f6226c4c68a21099a4cd40868133177a0c944ef404f804a004c2ec83cd086206d464c804f00b2158c1ab404f82021112012c015036a000c000805319120004001801500a606d400980252582046c70a862f08322b640988ca8804b06d40008003004a3c6c329804e80a713942748a24804b4c2c0128c98809f3c2c00a81b50006000420c87911e620f245734015916606d4009800300021064029801500ae013c01292c108ea046c0d38bc680af005402985d9116606d400980030ca6113c3ed834f105e0e9a00ac0530002000c009801500ae1764329844f083222cc0da8eb71e163b548688a3b23be2154086847480af06d40128f1b193100560298001036a000c00a86531d7e41da029c0010832176445981b50026014c640805725820d3c51d8c83266a11d202bc5d9079a) (ReplayFast.packedGroup 6 0x167c08f3c80030004002400b89ca1cca002c8cb1242007400580bb036a00b43b08c811b820d4c01385df002e00142bb903d0ed236849128010804f246c011cf810d99002e0da8023059e01240048921060e002c63c4023804621a446282db1c4210ac46392f50eea1bc49028360804700740da8023004e012402c8910804f007416d842b004e139478b8932804f0b6c2158e210586177c1e681b51256242c054812b001e0cc2011c01d036a16841e98e4b1c4200ec0b5832700b60cac644857709ca008c0a482890ec221ba011c92110fa242448a903d0862095434c8771235e24643a28096803b008c00e80bb06a63fb200ec02301f623f40da8811004e392c01d8327003900ee1048331001e0122013c8fd121a03ec49b8811036a24844968e2f007602a4351893d02561b442cd806b030a3dd46018325122e097c007402391fa06d449080fb1c4224dc09088b3124602ec6409245003b16c4601400185460d94009801d06ca009c1b280bb1242069491b80010566008c0208c8918d60ae4270892e80830654247804c8047177c3608c81066e07f200ec92106ca10c491b80230bbe1ec41d983cd003a059c01380bb058a000402086c1190214840fe4041a46e19240ca819f0f3a37b4028402386ca00dc0114013806e00b2003c0070025003e0bf81b523b6010c06480631476010426c800e8083018c02180c923b605fc0da82c30bbe0184020805c80c301a40bf8f7b24c60182031c063008603240bf81b523b6134c007c17f00e202840074063808603240bf81b500e20fbc8fe84e909ca02e2030c2b30ad230b202ec071028d010e16191db0bbe22cc021805d09d601844368921265e3eda030c4eb0b020f342fc86430ef619647db903f1409017645980ab25963c7c1e680ac808722cc0bf81b50586476c2ef8043013a02c405587b11ef602b443a849b054202bc2b4812118162ffc1e487e10561010e45982c300ba3dec44588a51f6e1dbc38c80bf008622ba02ec8b302fe06d48ed887500ba132c3d8886d113a0a84272809880bb22cc8ed8e1310da1ec498f886e80b313a4644402d814a008e4598887111a008c46087d71129008e446802d10d2069444c9237004621d41138895026210642cc84cf079e2c6c2ad402d911a00b421d84cb1f6e1da43b98da10cb61a5c45580c902b63cd4443402d91422234016825f044e225415d84cf0c461da43b98da10cb60c746d1815b1b122262016c42b1141008e01688c1110e131c05280550b6a008c00687350ef619643a6887126523cf443e402d910e131c0528365034a48dc446889910ea08bc2cc8de50b5e1b942be8894804722344438059118204ec8038f07113221d445d822f0bea07bc13c8f0d22ca0a94455811d005a00cc0114059911a221c26385b50149015e09084e5031e379a025c4eb1f4900fe34f809311ea482c47d403d811a1a7c0498085010e00ec03940078672001a01dc1ef0b260252012c6110002182a007c00f004a151a017ca2b14be25a413d8a4c804b05fc7a38e3c80470694783803e803f01d4160808a802314244ed40038d3e23d404988e31196173c0304001801600f402a86050c0e17f400f8001002e0074001802305ce015c0258f4500e211b402c854500221c52011c5c70031000e2fe800b0c0a181c00f803d00aa038c000c31500460a2c001815505c60ce4218814b000213040d6805c800310e42188001163a0a8c0d284190a5100068ca8109004a1d9c041800111662ac401a4001805e12740318869000227b46568c0d25e2036c01d8b49077211ec5e28c5d019603b41068ece80c72f6455881f123be22ac220906d1101000e1459195000604240128b0300c5017645980cf15a200d202bc2c30169012e005831508ae045a01ec0550c0e17f4005803d08560ecc41b91a904be0b7423682db02aa007c18a860500b218dc20c8e43034a392c63583c100ae0d4c6458c85180609c40258b3e807b01c401e40478176026a01ec01f00160c4c18a85fd0c0e015401e83c10516011c01e80651c42017415988b300ee0922032c0bb00c7148c03188b2808f015497d8f8f008e040c8dc87670a520f5471088fd24ca04d4636404789820e9c2a98156807b0c4c18a83650212406c1e680a70176148a015c17d00890096289847c8047097c16e8242803f06d400f80230ada15cc11b823300aa19440ca80468047007c2b9856d00460154328819501b1008e00f800b0ae612f489881050856171c05d82e90382042200fc17f00160c4c18a85fd0c0e181403691950212007c011901b04be0f340a58025098244c40b48193231201948aa80bb0d6600f4015406580da0094260800b062a44c494980551bb6057c32840258bfa002c18a831300da042480d83cd0296465400f847d0c0e18141e984bb00aa48dc2a9802503aa402403240258daa029c01282b90246030429b84cf184e352423d8d4e80db181400580e30626005c072817f0c0e01b423584c5058a40340c98191032a1b5c06f81f50057030c60b8b9b16ba3434689802b19a903960728055246e0ada036c00b002e01b2071c01702aa01b625b80d8801701b4005836500a9000600088e88033000400c40e1800212ca06ec00105990366000896c81af000412040d380020db2068c0010665033e00085ba819b000454640c98002))) (q (q (ReplayFast.packedGroup 6 0x540018a3b0036263c0dc80048037000c00a84310f620ecc16d815b16aa278479a84c70dd21dd47608a04800f001c00d869e803b0d4c725824e8037006c02a8009110e121401b401b802a18540d2923706ca25644d689b9045e221c01a89b30b5215fc93c93168033083c3ea850100360ed406a83e30dba007a003c9c5000e10ac00a869f00320c6482b800d136626e436489cc8033005400c81a5014e26cc15389b8803300544d689d70bde00b405384d309c60582003c9bd0007005421d801d0042001c26588050ed236843b780190b9e185434f8f350582056c00189031e8210940684003803a008401480150876001c26580190632000c34c88f311d61444018805e8053005421d801d0042001c265803f0031008600c8021246e0c6401680370bbe069400a80070996173c21d8071006a04249239297058a00a201ac0151372256401d89b2804300640108015000e132c01a8a592416275a01ac01500aa002400c8319090a01f2010c015000e132c2e786210ed236846b2863d0b6a15649648e0509c640dc4e2869913710066010815b001a006421d801d000e00540648034803300340218018806703748ed813c8033005400384cb0b9e18843b48d650042056c0068033002a001c26585cf0c421da46b2876f0e2200f40d7801d0032241a01ec01d007a23347af8906807b10ec064804b1ebe1cd44ac4021802a001c26585cf001a008401e804500aa18843b48d65009205a462a404b802a001c26585cf0876296406e844b26521d02024c95b1ebe27ca022c03d001a010e00a800706ca010c78b89e4808710ec1b2802d01c200da01ec00d003a005400384cb0876238c40287730d3600f421882db11ae380c434403d803a005401a80068043003400e8015000e132c21d802111c620143b480191c42241a01acf1711f500860068015000e132c2e792370c421da46b2802100671b7c4f94021a46e01541a5816918a100760198007004213a400e8035000e008400a84cb0b9e18843b48da102b605fc05b800c806b47f46ec8a24806710ec0384029879a259a010c43b000e0054265817f036a01c4659401f841e0e14116822f0555007600a931f000d00666b287350d3d001e00a85cf1166006400e88fd006a0a8c01b8a63000e2c5c4f3401d9166005400e89cd267a489200ec17f003222cc21d89e7001a06d464483391336043400e8bc6803322cc00a893f1da21da46b28da1003e25a400c802114c636740068a630e6a2732010c8b3127e008471089e6804308b49254019803e25a400a88b3127e160400c85cf11fa00d401b80150f6210140ad89cd254e279a00fc015116624fc7688769003e23f41518d65051a298a00fc015127e1604459861f04e200340bf81b50566499463a401d82fe04fa00ccb13002b0064006801501260084218801d00f61a7c05984e9010e35bc6c7815b068e027c2ef839d079a040c1c982c503f2020c11087c700e2357c984401d8032005404984eb0165006600c80210862007c04380b3005213142a980d3003900a60ad801900f6007c0438595002a024c34f8d610f021a940c6818b0146047402a81b51581007e00f8085003201ec010869901ae363c2638d6f02b60054049869f1ac202cc3c086a5031a028c0f3840f0095007e0108d6f02b60054049801900f61a6403985ed0c861e04352877f0e8a035c6c784c70d3e0c2c0598387031a028c203840f1f4900660598021002a007c0438e4b1ade363c1e985a100de1efc05281b500e200645a581890ffe0cac0488353082a013a00fc06f07d64d1400ac0a50052008401b85df011600cc03d80150be201d400f87b1079a056c16281d7010a0dd4043859522be18fa019c0210862177c0148365246e1ec412a8075003e040c042815b02ce0b1419086e50e8a00cc2cd879c80670214045802100e637b40f7830b199a0e1c95c4029816602940068319005200dc00f8033004210c404585df246e0214248802506a204742a18fc100e500ce0068021005248dc218803707662d5426387b102b6021404583230dce196c0d28087093200cc01e933303ca06545c483f1190500f60d085d5190100a6010807b0166139c04380a5006e061c25480e08043022c0148021012600f41b2807a807b00a40108093002a00dc052401582d218f49949213002900a60108093011a17dc03a803d00f602cc27180a50052021c03383d302b6164404280bd0b4a079c0758055197100a603784d1006e138c6f9859501a60f3c1fb877f01461c043828e350eba0fd40278073070e047c04487130af618e402283e707d20214215825f06e2023c0ee83b3058e0dbc014832d1a9500f60108093034a021c03a808d016613840169237010a3a2c373865b00de034c9664021811a02cc272804902fe013403d808d024200841a6803d02fe20f201ed2ab09023dea010c08d02fe02cc27281210042010c01e4021811a0484026807b004205fc05984e50087010c83a40218b360214046817f01661394043806b01522e0406380c5004201e2026c08d09e205fc028852d0e320132028c05108560b6c04684f100910146046809f1eea13c4368852c809b024c34f8045011a02fc059404980ea16140524043890219ac6c440418ef6196476188ea807715fc0ef9294804f0d4c725401d80aa354200bc0551099) (ReplayFast.packedGroup 4 0x7452688fb00722654016842b07660574000401d802e097c2158009000e005400e83b3003e23f401680211b12056c0004021802a23cc27086c911d5007e0038121002e007421583b30bee001400485dd0ad2007c4b485a3005a06d40ae8c03180a2fec11880cd03b604540f48083256d007e0098006803b0024003801d1336004c46b401d802a00e4003401b944a202401640178012005a00cc0551e05004e01681b7244900260028007002a00b405384d30012004c00c800d13e61cd43bd865902150066002801509a6001c2da886110ca29640d9903d0ed21dcc3ba8da10cb61bc479a835f06c2056c00c820909c228d2009c0090856001401680a70026001c00a81a504be0ecc14e815b0002005400689db0d922772000c2c709a63cd437386e91b421a6c3ba86ed02f614d481e8361011e000428c829f0a0a01fc4104009800a00b4053801509a6001c0018a3913c216d452381a5246e287c4b1802b1e1a172c5214005800e10c4002800900360c641b2800d036a32242ee832880370024002801d003603ea00ec5dd09520094984825f034a0a8c299802d05a2106401b82e10135006e98484a90bba0f0400e824f1e8e15243e385a307a61ffc411804680130154004801b090a014a00dc01b0632003402a8e148037001429d854c800b)) (q (ReplayFast.packedGroup 3 0x3447e8e21120e010439a4009800623d4215800104e200240058d891c960cac12f400b86b60062004c001002a0c6400688eb02e2143c47e4001800a001c0048017000209c41a980270016004447d86c111e63c344814011800e002c1608017001200041388353004e001400a8011149a00bc51581210b3601ac8c880a916fa297406291c68023002c00b8009000209c401380070582001473d86e30dce368436886a50dda0d8402b801a80170024003800104e20d4c002800313ca278447189e70bba15a40054001802e0004008895a8003002400380050006000451c88f5002628ea000c009000e005c002801504be) (ReplayFast.packedGroup 2 0xe00040028009000622840bf8319001a005451d81b50046134c4c78c8919660b6c25b800e80131774215800502fe000412f81b50102114c1958c80800b0024000816906ca0c640068005000e06bc01987350ef6196400a80a71d86225401b903d26523d0a004c0070002002446680150632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26374 : (runProg 6 (evenMask 217) (s26374,get4 s26374 0) p26374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h31 h32 h56 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s26374 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4407 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5663 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,(R Z7191 u16 16),Z2010,Z2010⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z208 65),(R (R Z4803 u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,Z6010,Z1160,Z1160⟩,⟨Z2212,(R (R (R Z7444 u16 16) u30 30) u31 31),Z2212,Z2212⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R (R Z5043 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u31 31),(R Z6594 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7704 u31 31) u64 64),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3675⟩,⟨⟨Z716,(R (R (R Z5359 u56 56) u102 102) u120 120),Z716,Z716⟩,⟨Z1762,(R Z6914 u111 111),Z1762,Z1762⟩,(R u53 Z2762 53),Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4552,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5716,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7264 u31 31) u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R (R Z4864 u56 56) u78 78) u120 120),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u32 Z1184 32),Z6206,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2264,(R Z7470 u16 16),Z2264,Z2264⟩,Z3462⟩,⟨⟨Z512,(R (R (R Z5098 u56 56) u91 91) u120 120),Z512,Z512⟩,⟨(R Z1472 u30 30),(R Z6678 u111 111),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2602,(R (R Z7758 u30 30) u64 64),Z2602,Z2602⟩,Z3727⟩,⟨⟨Z745,Z5407,Z745,Z745⟩,⟨Z1816,(R (R Z7006 u31 31) u111 111),Z1816,Z1816⟩,(R u117 Z2846 117),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4657 u56 56) u112 112) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5775 u56 56) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2149,(R Z7333 u30 30),Z2149,Z2149⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z329,(R (R (R Z4900 u56 56) u78 78) u120 120),Z329,Z329⟩,⟨(R u57 Z1248 57),(R Z6318 u16 16),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7522 u30 30) u31 31),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3550⟩,⟨⟨(R u4 Z560 4),(R Z5176 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6784 u16 16) u31 31),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2665 u123 123),Z7819,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),(R (R Z5474 u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z7076 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2934 121),Z4126⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4717 u56 56) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1120,(R (R (R Z5848 u56 56) u112 112) u120 120),Z1120,Z1120⟩,⟨Z2178,(R Z7412 u16 16),Z2178,Z2178⟩,Z3351⟩,⟨⟨(R u68 Z372 68),Z4968,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z6410 u30 30),Z1320,Z1320⟩,⟨Z2406,(R Z7666 u64 64),Z2406,Z2406⟩,Z3591⟩,⟨⟨Z637,(R (R Z5264 u56 56) u120 120),Z637,Z637⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z6845 u30 30) u111 111),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,(R u117 Z2737 117),Z3854⟩,⟨⟨Z913,(R (R Z5547 u56 56) u120 120),Z913,Z913⟩,⟨Z1937,(R Z7131 u30 30),Z1937,Z1937⟩,(R u121 Z2977 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4498 u56 56) u102 102) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z5671 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2027 u111 111),(R Z7196 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z218 65),(R (R Z4811 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,Z6106,Z1164,Z1164⟩,⟨Z2219,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2219,Z2219⟩,Z3425⟩,⟨⟨Z447,Z5057,Z447,Z447⟩,⟨Z1396,Z6610,Z1396,Z1396⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7733 u30 30) u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3689⟩,⟨⟨(R (R Z726 u16 16) u31 31),(R (R Z5369 u56 56) u120 120),(R (R Z726 u16 16) u31 31),(R (R Z726 u16 16) u31 31)⟩,⟨Z1773,(R (R Z6936 u16 16) u30 30),Z1773,Z1773⟩,(R u117 Z2788 117),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4574 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5724,Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z7280 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3196⟩,⟨⟨Z301,(R Z4870 u78 78),Z301,Z301⟩,⟨(R u32 Z1196 32),Z6238,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u124 Z2271 124),(R (R Z7476 u16 16) u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3491⟩,⟨⟨Z523,(R Z5137 u102 102),Z523,Z523⟩,⟨Z1479,(R Z6716 u16 16),Z1479,Z1479⟩,⟨Z2611,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2611,Z2611⟩,Z3756⟩,⟨⟨(R Z754 u111 111),Z5417,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1825 4),Z7023,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2916 57),(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4666 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),Z5788,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2158,(R (R Z7359 u30 30) u111 111),Z2158,Z2158⟩,Z3246⟩,⟨⟨Z334,(R Z4914 u112 112),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z6334 u16 16),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2359,(R (R Z7596 u30 30) u64 64),Z2359,Z2359⟩,Z3569⟩,⟨⟨(R u68 Z577 68),(R (R Z5183 u56 56) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6789 u16 16),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u124 Z2694 124),Z7833,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3792⟩,⟨⟨(R u65 Z854 65),(R Z5480 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z7080 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4747 u56 56) u78 78) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,Z5856,Z1125,Z1125⟩,⟨Z2184,(R Z7423 u16 16),Z2184,Z2184⟩,Z3357⟩,⟨⟨(R u68 Z379 68),(R Z4992 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z6462,Z1330,Z1330⟩,⟨Z2410,(R Z7675 u111 111),Z2410,Z2410⟩,Z3596⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5294 u56 56) u112 112) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1692 65),(R Z6852 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2742 117),Z3873⟩,⟨⟨Z917,(R Z5570 u112 112),Z917,Z917⟩,⟨Z1948,(R Z7140 u31 31),Z1948,Z1948⟩,(R u121 Z2981 121),(R (R Z4342 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4518,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z5692 u102 102) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2032,(R (R Z7201 u16 16) u64 64),Z2032,Z2032⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨Z248,(R (R (R Z4842 u78 78) u102 102) u112 112),Z248,Z248⟩,⟨Z1173,(R Z6134 u31 31),Z1173,Z1173⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z7454 u16 16) u31 31),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3441⟩,⟨⟨Z462,Z5077,Z462,Z462⟩,⟨(R Z1418 u60 60),(R Z6626 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩,⟨⟨Z732,Z5381,Z732,Z732⟩,⟨Z1796,(R Z6941 u16 16),Z1796,Z1796⟩,(R u53 Z2818 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4596 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5743 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7297 u16 16) u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3203⟩,⟨⟨Z310,(R (R Z4883 u78 78) u112 112),Z310,Z310⟩,⟨(R Z1229 u96 96),Z6262,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2284 124),(R (R Z7482 u16 16) u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3501⟩,⟨⟨Z541,Z5147,Z541,Z541⟩,⟨(R Z1496 u125 125),(R Z6747 u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2635,(R (R Z7784 u31 31) u111 111),Z2635,Z2635⟩,Z3760⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5445 u91 91) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),(R Z7038 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4694 u56 56) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R Z5801 u112 112),Z1107,Z1107⟩,⟨Z2163,(R (R Z7369 u31 31) u64 64),Z2163,Z2163⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z346 4),(R Z4940 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,Z6354,Z1302,Z1302⟩,⟨Z2363,(R Z7615 u111 111),Z2363,Z2363⟩,Z3575⟩,⟨⟨(R u68 Z586 68),Z5198,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1599,Z6794,Z1599,Z1599⟩,⟨(R u53 Z2723 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3806⟩,⟨⟨Z885,(R (R (R Z5495 u56 56) u91 91) u120 120),Z885,Z885⟩,⟨(R u117 Z1909 117),(R Z7108 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2953 57),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5865 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2188,(R Z7429 u16 16),Z2188,Z2188⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R Z5005 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z6510,Z1337,Z1337⟩,⟨Z2420,(R Z7681 u64 64),Z2420,Z2420⟩,Z3619⟩,⟨⟨Z657,(R (R Z5309 u56 56) u120 120),Z657,Z657⟩,⟨Z1712,(R Z6862 u64 64),Z1712,Z1712⟩,(R u117 Z2748 117),Z3877⟩,⟨⟨Z938,(R (R Z5582 u56 56) u120 120),Z938,Z938⟩,⟨Z1986,Z7148,Z1986,Z1986⟩,(R u57 Z3012 57),(R (R (R Z4356 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4537 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5703 u56 56) u102 102) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z7253 u30 30),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z254,(R (R (R Z4855 u56 56) u78 78) u120 120),Z254,Z254⟩,⟨Z1179,(R Z6174 u16 16),Z1179,Z1179⟩,⟨Z2242,(R (R (R Z7458 u16 16) u31 31) u111 111),Z2242,Z2242⟩,Z3452⟩,⟨⟨(R Z491 u78 78),Z5083,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1447,Z6654,Z1447,Z1447⟩,⟨Z2581,(R (R Z7753 u30 30) u64 64),Z2581,Z2581⟩,Z3719⟩,⟨⟨Z737,Z5389,Z737,Z737⟩,⟨Z1808,(R Z6981 u64 64),Z1808,Z1808⟩,(R u53 Z2822 53),(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4620,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5757 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7303 u16 16),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z3207 u125 125)⟩,⟨⟨Z322,(R (R (R Z4890 u56 56) u78 78) u120 120),Z322,Z322⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6306 u16 16),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u109 Z2330 109),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3531⟩,⟨⟨Z546,(R (R Z5161 u56 56) u120 120),Z546,Z546⟩,⟨Z1531,(R Z6764 u16 16),Z1531,Z1531⟩,⟨Z2649,(R (R Z7791 u31 31) u111 111),Z2649,Z2649⟩,Z3776⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5460 u56 56) u91 91) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1838 4),(R Z7071 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2928 57),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4713 u56 56) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R (R Z5813 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2173,(R Z7400 u16 16),Z2173,Z2173⟩,Z3331⟩,⟨⟨(R u68 Z365 68),Z4951,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,Z6370,Z1315,Z1315⟩,⟨Z2367,(R Z7655 u31 31),Z2367,Z2367⟩,Z3583⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5218 u56 56) u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1603 u96 96),(R Z6828 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2729 53),Z3835⟩,⟨⟨Z899,(R Z5508 u91 91),Z899,Z899⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7123,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4793 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1151 u31 31),(R Z5970 u16 16),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2195,(R (R Z7434 u16 16) u30 30),Z2195,Z2195⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R Z5022 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,(R Z6546 u30 30),Z1343,Z1343⟩,⟨Z2456,(R (R Z7688 u30 30) u31 31),Z2456,Z2456⟩,Z3645⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5336 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1738,(R Z6886 u16 16),Z1738,Z1738⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨(R Z967 u91 91),(R Z5654 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2003,(R (R Z7171 u64 64) u111 111),Z2003,Z2003⟩,(R u124 Z3089 124),(R Z4394 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4408 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R (R Z5665 u102 102) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,(R (R Z7192 u16 16) u30 30),Z2013,Z2013⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z212 65),(R (R Z4804 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R Z6042 u16 16),Z1161,Z1161⟩,⟨Z2213,(R (R Z7447 u16 16) u30 30),Z2213,Z2213⟩,Z3417⟩,⟨⟨(R u65 Z431 65),(R (R Z5047 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1367 u31 31),(R (R Z6598 u31 31) u64 64),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7707,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3677⟩,⟨⟨Z718,(R Z5361 u102 102),Z718,Z718⟩,⟨(R Z1763 u102 102),(R Z6917 u16 16),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2763 53),Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4554,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z5718 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7269 u111 111),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z281,(R Z4866 u78 78),Z281,Z281⟩,⟨(R u32 Z1187 32),Z6214,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2266 u60 60),(R (R Z7471 u16 16) u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3463⟩,⟨⟨Z514,(R Z5108 u112 112),Z514,Z514⟩,⟨(R Z1473 u31 31),Z6682,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2607,(R (R Z7762 u30 30) u64 64),Z2607,Z2607⟩,Z3729⟩,⟨⟨Z748,(R (R Z5408 u56 56) u120 120),Z748,Z748⟩,⟨Z1817,(R (R Z7008 u31 31) u64 64),Z1817,Z1817⟩,(R u117 Z2847 117),(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4658 u56 56) u112 112) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R (R Z5779 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2151,(R Z7342 u64 64),Z2151,Z2151⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z330,(R Z4903 u78 78),Z330,Z330⟩,⟨(R u121 Z1268 121),(R Z6322 u16 16),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7530 u30 30) u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3563⟩,⟨⟨(R u4 Z561 4),(R Z5177 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6785 u16 16),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2666,(R Z7822 u64 64),Z2666,Z2666⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R Z5476 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z7077 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2942 121),Z4134⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4718 u56 56) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1122,(R (R (R Z5849 u56 56) u112 112) u120 120),Z1122,Z1122⟩,⟨Z2180,(R (R Z7413 u16 16) u30 30),Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u68 Z373 68),(R (R Z4975 u56 56) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R Z6414 u31 31),Z1325,Z1325⟩,⟨Z2407,(R Z7672 u64 64),Z2407,Z2407⟩,Z3593⟩,⟨⟨(R u109 Z638 109),(R (R Z5273 u56 56) u120 120),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1659,(R (R Z6847 u30 30) u64 64),Z1659,Z1659⟩,(R u117 Z2738 117),Z3861⟩,⟨⟨Z914,(R Z5552 u112 112),Z914,Z914⟩,⟨Z1939,(R (R Z7134 u30 30) u111 111),Z1939,Z1939⟩,(R u121 Z2978 121),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4500 u56 56) u102 102) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2028 u111 111),(R Z7197 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R u65 Z219 65),(R (R Z4812 u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z6110 u16 16),Z1165,Z1165⟩,⟨Z2224,(R (R Z7451 u16 16) u30 30),Z2224,Z2224⟩,Z3427⟩,⟨⟨Z453,Z5064,Z453,Z453⟩,⟨(R u32 Z1399 32),Z6614,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7735 u30 30) u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨(R (R Z728 u16 16) u31 31),Z5371,(R (R Z728 u16 16) u31 31),(R (R Z728 u16 16) u31 31)⟩,⟨Z1782,(R (R Z6937 u16 16) u31 31),Z1782,Z1782⟩,(R (R Z2805 u102 102) u120 120),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4575 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5734 u56 56) u112 112) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7287 u111 111),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3198⟩,⟨⟨Z302,(R (R (R Z4872 u56 56) u78 78) u120 120),Z302,Z302⟩,⟨(R Z1205 u56 56),Z6242,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u124 Z2276 124),(R (R Z7478 u16 16) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3493⟩,⟨⟨Z526,Z5139,Z526,Z526⟩,⟨Z1485,(R Z6733 u16 16),Z1485,Z1485⟩,⟨Z2613,(R (R Z7768 u30 30) u64 64),Z2613,Z2613⟩,Z3757⟩,⟨⟨(R Z755 u111 111),(R (R Z5419 u91 91) u102 102),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1827 4),(R Z7026 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2917 57),(R (R (R Z4034 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4672 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R Z5797 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2159,(R (R Z7361 u30 30) u64 64),Z2159,Z2159⟩,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z335 4),(R (R Z4917 u56 56) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z6338 u16 16) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2360,(R Z7601 u31 31),Z2360,Z2360⟩,Z3570⟩,⟨⟨(R u68 Z580 68),Z5186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1593,(R (R Z6790 u16 16) u111 111),Z1593,Z1593⟩,⟨(R Z2715 u120 120),(R Z7834 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3799⟩,⟨⟨Z859,(R (R Z5489 u91 91) u112 112),Z859,Z859⟩,⟨(R u68 Z1863 68),(R (R Z7081 u16 16) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2946,Z4186⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4752 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z5858 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2185,(R (R Z7424 u16 16) u30 30),Z2185,Z2185⟩,Z3359⟩,⟨⟨Z387,(R (R (R Z4998 u56 56) u102 102) u120 120),Z387,Z387⟩,⟨Z1331,(R Z6494 u30 30),Z1331,Z1331⟩,⟨Z2411,(R Z7677 u64 64),Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u109 Z644 109),(R Z5296 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1694 65),(R (R Z6853 u31 31) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2744 117),Z3874⟩,⟨⟨Z926,(R (R Z5573 u56 56) u120 120),Z926,Z926⟩,⟨Z1977,(R Z7141 u31 31),Z1977,Z1977⟩,(R u121 Z2982 121),(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4520,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5694 u56 56) u102 102) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2052,(R Z7229 u31 31),Z2052,Z2052⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z249,(R (R Z4844 u78 78) u102 102),Z249,Z249⟩,⟨Z1176,Z6138,Z1176,Z1176⟩,⟨(R Z2239 u123 123),(R (R Z7455 u16 16) u31 31),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3445⟩,⟨⟨Z464,Z5078,Z464,Z464⟩,⟨(R u124 Z1435 124),Z6630,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2560,(R (R Z7739 u30 30) u31 31),Z2560,Z2560⟩,Z3712⟩,⟨⟨Z733,(R Z5383 u112 112),Z733,Z733⟩,⟨Z1802,(R Z6942 u16 16),Z1802,Z1802⟩,(R u53 Z2819 53),(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4606 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5748 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2123 121),(R (R Z7298 u16 16) u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3204⟩,⟨⟨Z316,(R (R (R (R Z4885 u56 56) u78 78) u112 112) u120 120),Z316,Z316⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6294 u16 16),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2290 u112 112),(R (R Z7483 u16 16) u111 111),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3503⟩,⟨⟨(R Z543 u91 91),(R (R Z5153 u56 56) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1497 u125 125),(R Z6749 u16 16),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2639,(R (R Z7786 u31 31) u64 64),Z2639,Z2639⟩,Z3762⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z5450 u56 56) u91 91) u102 102) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1834 4),(R Z7050 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4696 u56 56) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R (R Z5803 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2164,Z7384,Z2164,Z2164⟩,(R u124 Z3291 124)⟩,⟨⟨(R u4 Z347 4),Z4941,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u30 30),Z6358,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2364,(R Z7642 u64 64),Z2364,Z2364⟩,Z3577⟩,⟨⟨(R u68 Z587 68),(R Z5201 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6796 u30 30),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2725 53),Z3823⟩,⟨⟨Z890,(R (R (R Z5499 u56 56) u91 91) u120 120),Z890,Z890⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7117 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u57 Z2954 57),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z4766 u78 78),Z175,Z175⟩,⟨Z1130,Z5868,Z1130,Z1130⟩,⟨Z2189,(R Z7430 u16 16),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R (R Z5008 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z6534 u30 30) u31 31),Z1338,Z1338⟩,⟨Z2421,(R Z7682 u111 111),Z2421,Z2421⟩,Z3620⟩,⟨⟨Z659,(R (R Z5320 u91 91) u112 112),Z659,Z659⟩,⟨Z1717,Z6870,Z1717,Z1717⟩,(R u117 Z2751 117),Z3878⟩,⟨⟨Z956,(R (R Z5583 u56 56) u120 120),Z956,Z956⟩,⟨Z1995,(R Z7151 u64 64),Z1995,Z1995⟩,(R u57 Z3013 57),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4538 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5704 u56 56) u102 102) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z7254 u30 30) u111 111),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3158⟩,⟨⟨(R Z275 u78 78),(R Z4858 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R Z6194 u30 30),Z1180,Z1180⟩,⟨Z2243,(R (R (R Z7460 u16 16) u31 31) u64 64),Z2243,Z2243⟩,Z3456⟩,⟨⟨(R Z492 u78 78),(R (R Z5084 u56 56) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6657,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2582,(R Z7754 u30 30),Z2582,Z2582⟩,Z3721⟩,⟨⟨Z739,(R (R (R Z5399 u56 56) u112 112) u120 120),Z739,Z739⟩,⟨Z1813,(R (R Z6992 u30 30) u31 31),Z1813,Z1813⟩,(R u117 Z2843 117),(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4652 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5770 u56 56) u112 112) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2136,(R (R Z7304 u16 16) u111 111),Z2136,Z2136⟩,(R Z3209 u125 125)⟩,⟨⟨Z323,(R (R (R Z4894 u56 56) u78 78) u120 120),Z323,Z323⟩,⟨Z1235,(R (R Z6309 u16 16) u30 30),Z1235,Z1235⟩,⟨(R u109 Z2339 109),(R Z7500 u64 64),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3534⟩,⟨⟨(R u4 Z548 4),Z5164,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1533,(R Z6781 u16 16),Z1533,Z1533⟩,⟨(R Z2660 u123 123),(R Z7792 u31 31),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3778⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5463 u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),(R (R Z7072 u16 16) u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2929 57),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4714 u56 56) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,Z5816,Z1116,Z1116⟩,⟨Z2175,(R (R Z7402 u16 16) u31 31),Z2175,Z2175⟩,Z3337⟩,⟨⟨(R u68 Z366 68),(R Z4952 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z6386,Z1316,Z1316⟩,⟨Z2368,(R Z7656 u31 31),Z2368,Z2368⟩,Z3585⟩,⟨⟨Z599,(R (R Z5231 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6829 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨Z901,(R (R (R Z5528 u56 56) u102 102) u120 120),Z901,Z901⟩,⟨Z1928,Z7124,Z1928,Z1928⟩,(R u124 (R u121 Z2974 121) 124),Z4294⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4794 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1155 u31 31),Z5986,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2196,(R (R Z7435 u16 16) u31 31),Z2196,Z2196⟩,Z3390⟩,⟨⟨(R u65 Z424 65),(R (R Z5025 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R Z6562 u30 30),Z1344,Z1344⟩,⟨Z2459,(R Z7691 u30 30),Z2459,Z2459⟩,Z3647⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5339,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1746,(R Z6902 u16 16),Z1746,Z1746⟩,(R u53 Z2759 53),Z3882⟩,⟨⟨(R Z968 u91 91),(R (R Z5656 u102 102) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2004,(R Z7173 u16 16),Z2004,Z2004⟩,(R u124 Z3090 124),Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4478 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5668 u56 56) u102 102) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2024 u111 111),(R (R Z7193 u16 16) u31 31),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z213 65),(R (R Z4807 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R Z6066 u31 31),Z1162,Z1162⟩,⟨Z2215,(R (R Z7448 u16 16) u30 30),Z2215,Z2215⟩,Z3422⟩,⟨⟨Z436,(R (R Z5052 u56 56) u120 120),Z436,Z436⟩,⟨Z1394,Z6602,Z1394,Z1394⟩,⟨(R (R Z2480 u16 16) u64 64),Z7708,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3684⟩,⟨⟨Z720,(R Z5362 u102 102),Z720,Z720⟩,⟨(R Z1764 u102 102),(R Z6923 u31 31),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u117 Z2784 117),(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4564 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5721 u56 56) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,(R Z7275 u111 111),Z2083,Z2083⟩,(R Z3183 u30 30)⟩,⟨⟨Z291,(R Z4867 u78 78),Z291,Z291⟩,⟨(R u32 Z1190 32),(R Z6222 u111 111),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2267 u60 60),(R Z7474 u16 16),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3465⟩,⟨⟨Z515,(R (R Z5111 u56 56) u120 120),Z515,Z515⟩,⟨Z1474,(R (R Z6706 u64 64) u111 111),Z1474,Z1474⟩,⟨Z2608,(R (R Z7763 u30 30) u111 111),Z2608,Z2608⟩,Z3732⟩,⟨⟨Z752,(R (R Z5413 u56 56) u120 120),Z752,Z752⟩,⟨Z1818,(R Z7019 u111 111),Z1818,Z1818⟩,(R u117 Z2848 117),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4659 u56 56) u112 112) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z5784 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2154,(R Z7343 u30 30),Z2154,Z2154⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z332,Z4905,Z332,Z332⟩,⟨(R u121 Z1270 121),(R Z6326 u16 16),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z7565 u64 64) u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3564⟩,⟨⟨(R u4 Z566 4),(R (R Z5179 u56 56) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6787 u16 16),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2669,(R Z7824 u111 111),Z2669,Z2669⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z7078 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2943 121),(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4719 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R Z5852 u112 112),Z1123,Z1123⟩,⟨Z2181,(R (R Z7414 u16 16) u31 31),Z2181,Z2181⟩,Z3353⟩,⟨⟨(R u68 Z377 68),Z4978,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,Z6418,Z1326,Z1326⟩,⟨Z2408,Z7673,Z2408,Z2408⟩,Z3594⟩,⟨⟨Z639,(R Z5278 u112 112),Z639,Z639⟩,⟨(R u1 Z1663 1),(R Z6850 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2740 117),Z3866⟩,⟨⟨Z915,(R (R Z5555 u56 56) u120 120),Z915,Z915⟩,⟨Z1942,(R (R Z7136 u30 30) u64 64),Z1942,Z1942⟩,(R u121 Z2979 121),(R (R Z4322 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4510 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R (R (R Z5689 u56 56) u102 102) u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2029 u111 111),(R Z7198 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨Z225,(R (R (R Z4822 u56 56) u78 78) u120 120),Z225,Z225⟩,⟨Z1166,Z6121,Z1166,Z1166⟩,⟨Z2230,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2230,Z2230⟩,Z3428⟩,⟨⟨Z459,(R Z5066 u112 112),Z459,Z459⟩,⟨(R u32 Z1400 32),(R Z6618 u111 111),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7736 u30 30) u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨(R (R Z729 u16 16) u31 31),Z5372,(R (R Z729 u16 16) u31 31),(R (R Z729 u16 16) u31 31)⟩,⟨Z1787,(R Z6938 u16 16),Z1787,Z1787⟩,Z2806,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4576 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5737 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2117 121),(R Z7295 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3199⟩,⟨⟨Z303,(R Z4874 u78 78),Z303,Z303⟩,⟨Z1209,Z6250,Z1209,Z1209⟩,⟨(R u124 Z2278 124),(R Z7479 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3496⟩,⟨⟨Z532,(R Z5141 u112 112),Z532,Z532⟩,⟨Z1487,Z6734,Z1487,Z1487⟩,⟨Z2623,(R Z7778 u31 31),Z2623,Z2623⟩,Z3758⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5427 u56 56) u91 91) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1828 4),(R Z7028 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2918 57),(R (R (R Z4036 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4678 u56 56) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R (R Z5798 u56 56) u112 112) u120 120),Z1103,Z1103⟩,⟨Z2160,(R Z7366 u31 31),Z2160,Z2160⟩,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z340 4),(R (R Z4933 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z6342 u16 16),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2361,(R (R Z7602 u31 31) u111 111),Z2361,Z2361⟩,Z3572⟩,⟨⟨(R u68 Z581 68),(R (R Z5188 u56 56) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z6791 u16 16),Z1594,Z1594⟩,⟨(R u53 Z2721 53),(R Z7836 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3800⟩,⟨⟨Z864,(R (R (R (R Z5490 u56 56) u91 91) u112 112) u120 120),Z864,Z864⟩,⟨(R u68 Z1864 68),Z7084,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2951 57),Z4198⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4758 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R Z5859 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2186,(R (R Z7425 u16 16) u31 31),Z2186,Z2186⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z5000 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z6498 u31 31),Z1335,Z1335⟩,⟨Z2418,Z7678,Z2418,Z2418⟩,Z3614⟩,⟨⟨(R u109 Z645 109),(R (R Z5303 u56 56) u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1700 65),(R (R Z6855 u31 31) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2745 117),Z3875⟩,⟨⟨Z928,Z5576,Z928,Z928⟩,⟨Z1982,(R (R Z7142 u31 31) u111 111),Z1982,Z1982⟩,(R u57 Z3010 57),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4526 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5698 u56 56) u102 102) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2055 u56 56),(R Z7237 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z250,(R (R (R (R Z4845 u56 56) u78 78) u102 102) u120 120),Z250,Z250⟩,⟨Z1177,Z6162,Z1177,Z1177⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7456 u16 16) u31 31),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3446⟩,⟨⟨(R Z487 u78 78),Z5079,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u124 Z1436 124),Z6634,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2575,(R (R (R Z7740 u30 30) u31 31) u64 64),Z2575,Z2575⟩,Z3713⟩,⟨⟨Z734,(R (R Z5386 u56 56) u120 120),Z734,Z734⟩,⟨Z1803,(R (R Z6943 u16 16) u111 111),Z1803,Z1803⟩,(R u53 Z2820 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4608 u56 56) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5749 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2125 121),(R Z7299 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3205 u125 125)⟩,⟨⟨Z317,(R (R Z4887 u78 78) u112 112),Z317,Z317⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6298 u16 16),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u109 Z2326 109),(R Z7484 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩,⟨⟨(R Z544 u91 91),Z5156,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1498 u125 125),(R Z6754 u30 30),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2645,(R (R Z7788 u31 31) u111 111),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5452 u91 91) u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1836 4),(R Z7053 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2926 57),Z4082⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4706,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R (R Z5807 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2166,(R (R Z7396 u64 64) u111 111),Z2166,Z2166⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u4 Z353 4),Z4942,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),(R Z6362 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2365,(R (R Z7643 u30 30) u31 31),Z2365,Z2365⟩,Z3579⟩,⟨⟨(R u68 Z589 68),(R (R Z5204 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6808 u30 30),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2726 53),Z3830⟩,⟨⟨Z895,(R (R (R Z5504 u56 56) u91 91) u120 120),Z895,Z895⟩,⟨(R u117 Z1913 117),(R Z7118 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2955 57),Z4250⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5871 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2190,(R (R Z7431 u16 16) u111 111),Z2190,Z2190⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z5017 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z6538 u30 30),Z1339,Z1339⟩,⟨(R Z2423 u45 45),(R Z7684 u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3633⟩,⟨⟨Z661,(R (R (R Z5323 u56 56) u91 91) u120 120),Z661,Z661⟩,⟨Z1723,(R Z6873 u64 64),Z1723,Z1723⟩,(R (R u117 Z2752 117) u125 125),Z3879⟩,⟨⟨(R Z964 u91 91),Z5586,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1998,Z7159,Z1998,Z1998⟩,(R u57 Z3014 57),(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4539 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z5707 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7256 u30 30) u64 64),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4859 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1181,(R Z6198 u31 31),Z1181,Z1181⟩,⟨Z2247,(R Z7462 u16 16),Z2247,Z2247⟩,Z3458⟩,⟨⟨Z493,Z5087,Z493,Z493⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6662 u111 111),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2585,(R Z7755 u30 30),Z2585,Z2585⟩,Z3725⟩,⟨⟨Z742,(R Z5401 u112 112),Z742,Z742⟩,⟨Z1814,(R (R Z6998 u30 30) u111 111),Z1814,Z1814⟩,(R u117 Z2844 117),(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4654 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5772 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2145,(R (R Z7306 u16 16) u64 64),Z2145,Z2145⟩,Z3211⟩,⟨⟨Z327,(R Z4897 u78 78),Z327,Z327⟩,⟨(R u57 Z1239 57),(R (R Z6310 u16 16) u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7504,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3540⟩,⟨⟨(R u4 Z554 4),(R Z5173 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1535,(R Z6782 u16 16),Z1535,Z1535⟩,⟨(R Z2661 u123 123),(R (R Z7793 u31 31) u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5469 u56 56) u91 91) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R Z7073 u16 16) u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2932 121),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4715 u56 56) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R (R (R Z5839 u56 56) u112 112) u120 120),Z1117,Z1117⟩,⟨Z2176,(R Z7407 u16 16),Z2176,Z2176⟩,Z3339⟩,⟨⟨(R u68 Z367 68),(R (R Z4954 u91 91) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,Z6394,Z1317,Z1317⟩,⟨(R u109 Z2380 109),(R (R Z7657 u31 31) u111 111),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3586⟩,⟨⟨Z602,Z5234,Z602,Z602⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z6839 u30 30) u31 31),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2735 53),Z3840⟩,⟨⟨Z908,(R (R Z5538 u56 56) u120 120),Z908,Z908⟩,⟨Z1931,(R Z7127 u64 64),Z1931,Z1931⟩,(R u124 (R u121 Z2975 121) 124),(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,(R Z5990 u30 30),Z1157,Z1157⟩,⟨Z2198,(R Z7440 u16 16),Z2198,Z2198⟩,Z3412⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5038 u56 56) u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z6566 u30 30) u64 64),Z1349,Z1349⟩,⟨Z2465,(R Z7695 u30 30),Z2465,Z2465⟩,Z3651⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5353 u102 102),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1760 u102 102),(R Z6908 u31 31),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2760 53),Z3883⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5659 u56 56) u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2007,(R Z7179 u31 31),Z2007,Z2007⟩,(R u124 Z3091 124),(R (R Z4405 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4488 u102 102) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z5670 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2025 u111 111),(R Z7194 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z214 65),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,Z6070,Z1163,Z1163⟩,⟨Z2217,(R (R Z7449 u16 16) u30 30),Z2217,Z2217⟩,Z3424⟩,⟨⟨Z440,(R (R Z5053 u56 56) u120 120),Z440,Z440⟩,⟨(R u32 Z1395 32),Z6606,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7723,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3686⟩,⟨⟨Z723,Z5364,Z723,Z723⟩,⟨Z1765,(R Z6934 u16 16),Z1765,Z1765⟩,(R u117 Z2786 117),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4573 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5723,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),Z7279,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z297,(R (R Z4869 u78 78) u112 112),Z297,Z297⟩,⟨(R u32 Z1193 32),(R Z6234 u16 16),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2268 u60 60),(R Z7475 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3489⟩,⟨⟨Z517,(R (R (R Z5134 u56 56) u102 102) u120 120),Z517,Z517⟩,⟨Z1476,(R Z6710 u64 64),Z1476,Z1476⟩,⟨Z2610,(R (R Z7765 u30 30) u64 64),Z2610,Z2610⟩,Z3754⟩,⟨⟨(R Z753 u111 111),(R (R Z5414 u56 56) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1822 4),(R Z7021 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2914 57),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4660 u56 56) u112 112) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5785 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2157,(R Z7356 u30 30),Z2157,Z2157⟩,(R Z3237 u31 31)⟩,⟨⟨Z333,Z4911,Z333,Z333⟩,⟨(R u121 Z1271 121),(R Z6330 u16 16),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2348,(R (R Z7588 u30 30) u31 31),Z2348,Z2348⟩,Z3566⟩,⟨⟨(R u68 Z574 68),Z5182,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1551 u78 78),(R Z6788 u16 16),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z7831 u64 64) u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3791⟩,⟨⟨(R u65 Z851 65),(R Z5479 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R (R Z7079 u16 16) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2944 121),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4720 u56 56) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R (R Z5853 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2183,(R (R Z7422 u16 16) u64 64),Z2183,Z2183⟩,Z3355⟩,⟨⟨(R u68 Z378 68),(R Z4991 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R Z6458 u31 31),Z1329,Z1329⟩,⟨Z2409,Z7674,Z2409,Z2409⟩,Z3595⟩,⟨⟨(R u109 Z640 109),(R (R Z5281 u56 56) u120 120),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u65 Z1689 65),(R Z6851 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2741 117),Z3868⟩,⟨⟨Z916,(R (R (R Z5568 u56 56) u112 112) u120 120),Z916,Z916⟩,⟨Z1945,(R Z7139 u31 31),Z1945,Z1945⟩,(R u121 Z2980 121),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4512 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z5691 u102 102) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,(R (R Z7199 u16 16) u111 111),Z2030,Z2030⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨Z228,(R (R Z4839 u78 78) u102 102),Z228,Z228⟩,⟨Z1172,(R Z6129 u30 30),Z1172,Z1172⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z7453 u16 16) u31 31),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3430⟩,⟨⟨Z461,(R Z5076 u102 102),Z461,Z461⟩,⟨(R u32 Z1406 32),Z6622,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7737 u30 30) u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨(R (R Z730 u16 16) u31 31),(R (R Z5378 u56 56) u120 120),(R (R Z730 u16 16) u31 31),(R (R Z730 u16 16) u31 31)⟩,⟨Z1790,(R Z6940 u16 16),Z1790,Z1790⟩,(R u53 Z2817 53),(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4594 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5739 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2119 121),(R Z7296 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3200⟩,⟨⟨Z306,(R Z4875 u78 78),Z306,Z306⟩,⟨Z1211,(R Z6258 u31 31),Z1211,Z1211⟩,⟨(R u124 Z2282 124),(R (R Z7480 u16 16) u111 111),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3498⟩,⟨⟨(R Z540 u91 91),(R (R Z5144 u56 56) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1495 u125 125),(R Z6738 u30 30),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2634,(R (R Z7779 u31 31) u111 111),Z2634,Z2634⟩,Z3759⟩,⟨⟨(R Z757 u111 111),(R (R Z5444 u91 91) u102 102),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1831 4),(R (R Z7035 u64 64) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4691,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R Z5800 u112 112),Z1104,Z1104⟩,⟨Z2162,(R (R Z7367 u31 31) u111 111),Z2162,Z2162⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u4 Z341 4),Z4938,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z6346 u16 16) u64 64),Z1288,Z1288⟩,⟨Z2362,(R (R Z7604 u31 31) u64 64),Z2362,Z2362⟩,Z3574⟩,⟨⟨(R u68 Z583 68),(R (R Z5189 u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1595,(R (R Z6792 u16 16) u64 64),Z1595,Z1595⟩,⟨(R u53 Z2722 53),(R Z7837 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩,⟨⟨Z882,(R (R Z5492 u91 91) u112 112),Z882,Z882⟩,⟨(R u53 Z1874 53),(R Z7085 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2952 57),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4759 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z5864 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2187,(R Z7428 u16 16),Z2187,Z2187⟩,Z3375⟩,⟨⟨(R u1 Z392 1),Z5003,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,Z6502,Z1336,Z1336⟩,⟨Z2419,(R Z7679 u111 111),Z2419,Z2419⟩,Z3615⟩,⟨⟨(R Z646 u78 78),(R (R Z5308 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1706,Z6859,Z1706,Z1706⟩,(R u117 Z2747 117),Z3876⟩,⟨⟨Z935,(R (R Z5577 u56 56) u120 120),Z935,Z935⟩,⟨Z1984,(R (R Z7144 u31 31) u64 64),Z1984,Z1984⟩,(R u57 Z3011 57),(R (R (R Z4354 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4528 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z5701 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2056 u56 56),(R (R Z7248 u30 30) u31 31),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z251,(R (R Z4852 u78 78) u112 112),Z251,Z251⟩,⟨Z1178,Z6170,Z1178,Z1178⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7457 u16 16) u31 31),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3451⟩,⟨⟨(R Z488 u78 78),(R Z5081 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6642 u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2576,(R (R Z7747 u30 30) u64 64),Z2576,Z2576⟩,Z3715⟩,⟨⟨Z736,Z5388,Z736,Z736⟩,⟨Z1805,(R (R Z6945 u16 16) u64 64),Z1805,Z1805⟩,(R u53 Z2821 53),(R (R Z4002 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4614,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z5752,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7302 u16 16),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z3206 u125 125)⟩,⟨⟨Z321,(R (R Z4888 u78 78) u112 112),Z321,Z321⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6302 u16 16),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u109 Z2328 109),(R (R Z7485 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3527⟩,⟨⟨(R Z545 u91 91),(R Z5158 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1499 u125 125),(R Z6761 u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2646,(R (R Z7790 u31 31) u64 64),Z2646,Z2646⟩,Z3764⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5455 u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z7070 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2927 57),(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4708,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R (R Z5812 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2169,(R Z7399 u16 16),Z2169,Z2169⟩,Z3319⟩,⟨⟨(R u68 Z361 68),(R (R Z4948 u56 56) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),(R Z6366 u31 31),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2366,(R (R Z7651 u30 30) u64 64),Z2366,Z2366⟩,Z3581⟩,⟨⟨(R u68 Z590 68),(R (R Z5215 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6819 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2728 53),Z3833⟩,⟨⟨Z897,(R (R (R Z5505 u56 56) u91 91) u120 120),Z897,Z897⟩,⟨(R u117 (R u109 Z1914 109) 117),Z7120,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u57 Z2956 57),Z4252⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4784 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1136,Z5923,Z1136,Z1136⟩,⟨Z2194,(R (R Z7433 u16 16) u64 64),Z2194,Z2194⟩,Z3385⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z6545 u30 30),Z1340,Z1340⟩,⟨Z2455,(R (R Z7686 u64 64) u111 111),Z2455,Z2455⟩,Z3642⟩,⟨⟨Z670,(R Z5326 u91 91),Z670,Z670⟩,⟨Z1729,(R (R Z6882 u64 64) u111 111),Z1729,Z1729⟩,Z2753,Z3880⟩,⟨⟨Z966,(R Z5653 u102 102),Z966,Z966⟩,⟨Z2001,(R Z7162 u64 64),Z2001,Z2001⟩,(R u57 Z3015 57),(R Z4374 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4540 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5713 u56 56) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z7262 u31 31) u111 111),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4861 u78 78) u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1182,Z6202,Z1182,Z1182⟩,⟨Z2249,(R Z7464 u16 16),Z2249,Z2249⟩,Z3460⟩,⟨⟨Z503,(R (R Z5095 u91 91) u112 112),Z503,Z503⟩,⟨(R (R Z1471 u30 30) u31 31),Z6666,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2598,(R (R Z7756 u30 30) u111 111),Z2598,Z2598⟩,Z3726⟩,⟨⟨Z743,(R Z5402 u112 112),Z743,Z743⟩,⟨Z1815,(R (R Z7000 u30 30) u64 64),Z1815,Z1815⟩,(R u117 Z2845 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4656 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5773 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2147,(R Z7310 u30 30),Z2147,Z2147⟩,(R Z3232 u64 64)⟩,⟨⟨Z328,(R (R (R Z4899 u56 56) u78 78) u120 120),Z328,Z328⟩,⟨(R u57 Z1242 57),(R (R Z6314 u16 16) u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7514,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3543⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5174 u56 56) u112 112) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1544,(R (R Z6783 u16 16) u30 30),Z1544,Z1544⟩,⟨(R Z2663 u123 123),(R (R (R Z7795 u31 31) u64 64) u111 111),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R Z5472 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z7074 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2933 121),Z4122⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4716 u56 56) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1119,Z1119⟩,⟨Z2177,(R (R Z7408 u16 16) u111 111),Z2177,Z2177⟩,Z3341⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,(R Z6398 u64 64),Z1319,Z1319⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z7659 u31 31) u64 64),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3589⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5254 u56 56) u102 102) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z6842 u30 30),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2736 53),Z3841⟩,⟨⟨Z911,Z5541,Z911,Z911⟩,⟨Z1935,(R (R Z7128 u30 30) u31 31),Z1935,Z1935⟩,(R u124 (R u121 Z2976 121) 124),Z4306⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,Z5998,Z1158,Z1158⟩,⟨Z2207,(R (R Z7443 u16 16) u64 64),Z2207,Z2207⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R Z5041 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u31 31),(R Z6570 u31 31),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2475 u64 64),(R (R Z7696 u30 30) u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3672⟩,⟨⟨Z705,(R Z5354 u102 102),Z705,Z705⟩,⟨(R Z1761 u102 102),Z6913,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨Z970,(R Z5662 u102 102),Z970,Z970⟩,⟨Z2009,(R Z7190 u16 16),Z2009,Z2009⟩,(R u124 Z3092 124),(R (R Z4406 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26374 ok26374)

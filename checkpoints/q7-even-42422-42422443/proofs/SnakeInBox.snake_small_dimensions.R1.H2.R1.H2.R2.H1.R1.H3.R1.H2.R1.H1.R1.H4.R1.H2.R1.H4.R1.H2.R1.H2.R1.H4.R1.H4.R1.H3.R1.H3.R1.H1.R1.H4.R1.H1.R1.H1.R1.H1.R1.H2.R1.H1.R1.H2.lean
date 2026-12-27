import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29184 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 127555966140476) (lf 155653)) (node (lf 12416524455) (lf 136347495727111) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 9150620987438333214772) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1022431477239513148) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071971074416656526) (lf 963883575995449422) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367919390896) (lf 7231916387398939181068) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 6711246853) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119897) (lf 138554572243056) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441649815) (lf 1144040757645852762) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 6936723450620822208532) (lf 2056315) (lf 2056315))) (node (node (lf 4093861901) (lf 112156226453509) (lf 4093861901) (lf 4093861901)) (node (lf 12819325103) (lf 837765193840148526) (lf 12819325103) (lf 12819325103)) (node (lf 123709823778976) (lf 1022407285433204758) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522851) (lf 101165807632416) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1335431) (lf 3514795) (lf 127557308317776) (lf 1335431)) (node (lf 11745452195) (lf 13690830892) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 1008908577555513402) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 1022435875957178438) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 688133) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 13825163342) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1144027563506303054) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 127552744914956) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 95666437832750) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 1144013269854748716) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 9372026979807314968678) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 139104127525053) (lf 990896381558767636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2617548835) (lf 1008919575154917454) (lf 2617548835) (lf 2617548835)) (node (lf 104466222547104) (lf 1144009971320176686) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798886) (lf 1022435873004388378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 91270471270436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3539307) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 11677630510) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 1144016568390025274) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143))) (node (node (lf 96216999387275) (lf 1106020) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 17046683732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265082710607389065360) (lf 139646433263700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566517) (lf 7305793436785970806798) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 98965106933812) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 113255738097708) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 1022431474018287628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326211) (lf 114359276273686) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 136347495596037) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 109964384813188) (lf 837768493448773684) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454227529) (lf 1044959918857977888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 101166210285606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 3424633) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 123157382692916) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1008918473428697164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 6789095450437302304780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 15033204832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 9371954913417183887446) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 990876590349172756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139161) (lf 102263507550266) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 1135030259721961516) (lf 8389107757) (lf 8389107757)) (node (lf 8523538511) (lf 1022405086275698708) (lf 8523538511) (lf 8523538511)) (node (lf 3260687) (lf 990896381961420826) (lf 3260687) (lf 3260687))) (node (node (lf 15503515811) (lf 136347495645189) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1144013269855010868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 1022424878693253158) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342663) (lf 14765391920) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 8560226106682844512324) (lf 155659)) (node (lf 15637749925) (lf 1135033558861054054) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 9372062981116543303732) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 12617277500) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 1089580) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 13690896460) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 9150548944137946316878) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 101164465455116) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 136347495268357) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262794264) (lf 139654889193596) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 972895731106496662) (lf 1035951066443448416) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 8560081965106489327636) (lf 1007675) (lf 1007675))) (node (node (lf 4093812749) (lf 112156897542149) (lf 4093812749) (lf 4093812749)) (node (lf 12819341489) (lf 918829987535618094) (lf 12819341489) (lf 12819341489)) (node (lf 843875) (lf 1044959918186889238) (lf 843875) (lf 843875)) (node (lf 3326245) (lf 990896382364074016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 737324) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 8265105217603160948794) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 1022435876628267088) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 14362001413) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 9372062995410194464846) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 98966248267908) (lf 1135002772535476270) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 102261292744748) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 9372081032898448162936) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548160517701820) (lf 108861583835156) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3422871587) (lf 1144027563976278094) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 1080959575597547566) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 15234973722) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 96768029491236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 11677761582) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9372080998813587701818) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 5682263784414951669772) (lf 7449731119) (lf 7449731119))) (node (node (lf 927820697673220230) (lf 16107217008) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609772716176) (lf 1117024657037197396) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980582645) (lf 990900779202691086) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 98964972798004) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 6040485932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913268957) (lf 16845471756) (lf 16913268957) (lf 16913268957)) (node (lf 3383707) (lf 990879889286758426) (lf 3383707) (lf 3383707))) (node (node (lf 98967120789636) (lf 139646903238740) (lf 98967120789636) (lf 98967120789636)) (node (lf 56630151028807) (lf 918833286070501428) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 1022413883442593828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211583) (lf 101166881374256) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139655) (lf 1035940071327170636) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992432) (lf 8559982881516640485388) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 102258474057733) (lf 10805715087) (lf 10805715087)) (node (lf 12819308695) (lf 138553498501216) (lf 12819308695) (lf 12819308695)) (node (lf 12544182333624451366932) (lf 9372062999808240975958) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 113643491687329514818043960) (lf 6789122476433113088020) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 1008908580038639674) (lf 6107389979) (lf 6107389979)) (node (lf 16980091061) (lf 1080990361923141676) (lf 16980091061) (lf 16980091061)) (node (lf 6510288977) (lf 1022420479438716948) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 114359544709146) (lf 3211543) (lf 3211543))) (node (node (lf 2751782949) (lf 139646903238746) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1008905279020679220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 15235072038) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 107764488110136) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 990906280519008326) (lf 548899)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 918836584605384762) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 16845881406) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 12080685108) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 13691027532) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 113256409284686) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 104463000387596) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 139646432804871) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 1135002771930857516) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 8855473106447699329120) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 990893083023835156) (lf 2072701) (lf 2072701))) (node (node (lf 1279055281267048460) (lf 1080976069681348684) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 12819243169) (lf 9371873826633658515502) (lf 12819243169) (lf 12819243169)) (node (lf 57731139018789) (lf 1022407285701640218) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 107762877497376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 16107044908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1135009369000984634) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 16846028880) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 737285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579221) (lf 14362001492) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595473) (lf 6711623764) (lf 132505178595473) (lf 132505178595473)) (node (lf 1126034062429536434) (lf 7674566188674247294990) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 118207768879251) (lf 918833285130780677) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 112155823800364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570696) (lf 1022401787203895308) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14093884496544902529086) (lf 118757188632596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 8926216276) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9298239972726016966702) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 7674692301558441803812) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 963882476215369804) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933443) (lf 1008923970718351446) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 990910674807488526) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 1116991671687872517) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 117653784674348) (lf 4094124085) (lf 4094124085)) (node (lf 6510305359) (lf 1022407284896333838) (lf 6510305359) (lf 6510305359)) (node (lf 3260681) (lf 90170288537626) (lf 3260681) (lf 3260681))) (node (node (lf 10846892702916925472774) (lf 1117010363385823237) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 927840484922605620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 1130511269615927332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 990899681972748336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 113262180548666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465167) (lf 8855473095452583051340) (lf 5436465167) (lf 5436465167)) (node (lf 132507191877809) (lf 7231844329804901122060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 112159246352428) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 16643981412) (lf 12819161239) (lf 12819161239)) (node (lf 1761367) (lf 1144037459110920282) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 87970862596116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12483518602) (lf 1116994970222804997) (lf 12483518602) (lf 12483518602)) (node (lf 174826577149998) (lf 1144046255204073516) (lf 174826577149998) (lf 174826577149998)) (node (lf 1585320401054597152) (lf 1022431474555158548) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326231) (lf 6789140497428692369440) (lf 3326231) (lf 3326231))) (node (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1144013269855060020) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 15235153968) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 127555697705016) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 14765572166) (lf 1335429)) (node (lf 3020251147) (lf 1144052852877934716) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 9371864826031473524794) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1044942873944719428) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 12483354682) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 138552156323916) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192721) (lf 1008919572940324942) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 990906276626694156) (lf 679987) (lf 679987))) (node (node (lf 5704425491) (lf 837765197128482862) (lf 5704425491) (lf 5704425491)) (node (lf 2039993) (lf 98961684070444) (lf 2039993) (lf 2039993)) (node (lf 66526426865689) (lf 1080990361923141732) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436586065690684) (lf 990895282047123476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1297089471455625232) (lf 1144026464464650316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 9298122879135705120814) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 1022420479841370138) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506477) (lf 114359947362336) (lf 3506477) (lf 3506477)))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 98967723868206) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 16846094424) (lf 7584211047) (lf 7584211047))) (node (node (lf 25839664226315) (lf 15033475168) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339638464533) (lf 15435874388) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 1144037459110920276) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131093) (lf 7674638246268285353998) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 98964972666932) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1035940071326973996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 1022418279878557708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204511707326) (lf 84672461881366) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 29140078338083) (lf 8926298196) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 837768492375031860) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 1044956070835716132) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 113261777895476) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 112156897656908) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 8559955859918876213260) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 16912539772) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 16107044954) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 1135024762163773526) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 82473304375316) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 918836583665713157) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 6711623724) (lf 8389107771) (lf 8389107771)) (node (lf 8523620431) (lf 1044959917650018318) (lf 8523620431) (lf 8523620431)) (node (lf 3195149) (lf 101165404979226) (lf 3195149) (lf 3195149))) (node (node (lf 11745435815) (lf 123154228576346) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 98962758074420) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 15235055652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 990906279042613296) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 62125695688721) (lf 123157785346106) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789224625) (lf 6936714439023520940044) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 117656670355500) (lf 14027202705) (lf 14027202705)) (node (lf 104465954029718) (lf 136354877866086) (lf 104465954029718) (lf 104465954029718)) (node (lf 5839052823) (lf 138546787418202) (lf 5839052823) (lf 5839052823)) (node (lf 136905574121656) (lf 7969732111551181389844) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 2214813709) (lf 1144016568860000314) (lf 2214813709) (lf 2214813709)) (node (lf 17114325179) (lf 810743596478529582) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 1044959918052671508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 7674638256163890004000) (lf 3522845) (lf 3522845))) (node (node (lf 7046832169) (lf 131950321729636) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1080962874132430900) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1044959920468590648) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 108864268189756) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 14765506622) (lf 548869)) (node (lf 15637749927) (lf 139646903238756) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 9371981916323250487348) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 1022435875286089788) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 138550948364346) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416623758) (lf 8265105228598277226574) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367650955440) (lf 8560081960708442816524) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 8926298156) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 139654083887216) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211661586583) (lf 1144046255204073562) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 91269397528596) (lf 1024123) (lf 1024123))) (node (node (lf 2214764557) (lf 112159112249420) (lf 2214764557) (lf 2214764557)) (node (lf 17114325179) (lf 837765194913890350) (lf 17114325179) (lf 17114325179)) (node (lf 123709555343520) (lf 1022425977131155478) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195173) (lf 7231970441589584003104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3375461) (lf 14765719640) (lf 1597575)) (node (lf 12550791339) (lf 13825065004) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 1080966172667183162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389501029) (lf 124809335324742) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140957195) (lf 1089620) (lf 1140957195) (lf 1140957195)) (node (lf 1532083) (lf 123159127523406) (lf 1532083) (lf 1532083)) (node (lf 114912858317001) (lf 9150621001731984375886) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 990873291411587086) (lf 2007219) (lf 2007219))) (node (node (lf 83572884127876) (lf 95666437914670) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614280857) (lf 918836583665713196) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 9372063008604333998182) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548161054703836) (lf 104463537258516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2885984291) (lf 113258758176846) (lf 2885984291) (lf 2885984291)) (node (lf 104465954111648) (lf 1008901980754280494) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214755541699262988326) (lf 124809334964250) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260721) (lf 6936768495413189017636) (lf 3260721) (lf 3260721)))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 26941189349415) (lf 117659421818926) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531337228) (lf 9298239979323086733370) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927759) (lf 5903597691702104670220) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 15435874309) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 14362034262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 1080990361923141716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852564565) (lf 7674728318260832927758) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 1008905279020367877) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 113256409186348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 1022435872064864268) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 14765178902) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 136348368306260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112163408068740) (lf 8855274923874838855732) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454227497) (lf 15235022880) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 103365233573926) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 12080414772) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 6936669403027247153164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 95666437472300) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 126458870415456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1144031961552814166) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164312) (lf 8559982885914686996500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969822190145161576596) (lf 102263641767994) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 1144037459110920236) (lf 12685107381) (lf 12685107381)) (node (lf 1576312652178309198) (lf 1022407285298987028) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 3326223) (lf 107762474844186) (lf 3326223) (lf 3326223))) (node (node (lf 15503581351) (lf 136348368306266) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 963869282344288308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 1022425978204897318) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244363) (lf 127555160834096) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 114362363281476) (lf 548875)) (node (lf 12416589993) (lf 1144040758115811430) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 9372080995515052818484) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 15235252284) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 1105964) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 9298122896727891165262) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 7231970430594467725324) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 136348368306220) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 810743593928343596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118761685827734) (lf 1080987063388242016) (lf 118761685827734) (lf 118761685827734)) (node (lf 2072827) (lf 96766955749396) (lf 2072827) (lf 2072827))) (node (node (lf 1279039888104259596) (lf 112159112331340) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 12819341473) (lf 9298077843139431333934) (lf 12819341473) (lf 12819341473)) (node (lf 1892579) (lf 15234940950) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 104464342564896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 15033172012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198019) (lf 8855401027962940342330) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 124809335406672) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787531) (lf 14362386518) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824083) (lf 136353267253326) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 9372081009808703979598) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 82472901722126) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 1080966172666970156) (lf 34638710399027) (lf 34638710399027)) (node (lf 136903762043033) (lf 1022395190134030348) (lf 136903762043033) (lf 136903762043033)) (node (lf 9335178535360133824700) (lf 990906277163565076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87650737709102135901454371) (lf 1144027563506122759) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 1135002771931299886) (lf 13624713411) (lf 13624713411)) (node (lf 1071984270166999238) (lf 16845586458) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473717) (lf 7674674287159932289060) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 126455514972206) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 8265069198701746569292) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 5903624713299868942348) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 16107233392) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 1144046255204073556) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 108861181181966) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 98962757812231) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 126450682986540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244364) (lf 1022398488803180558) (lf 16913244364) (lf 16913244364)) (node (lf 3178761) (lf 87971265249306) (lf 3178761) (lf 3178761))) (node (node (lf 98967322140804) (lf 1008923973335646294) (lf 98967322140804) (lf 98967322140804)) (node (lf 56630687948871) (lf 8265060178308352278580) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1022418281489170468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244351) (lf 7231970450385677025328) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465223) (lf 1080976068271964236) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510795824) (lf 84671790792716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 102263507337260) (lf 11879456911) (lf 11879456911)) (node (lf 12416508055) (lf 139653010145376) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623764) (lf 9372081014206750490710) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543862660726840) (lf 6936696429023057936404) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102264984453258) (lf 102261292744709) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198964) (lf 1117019159478976556) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288929) (lf 1022421578950361108) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 118757591285786) (lf 3227927) (lf 3227927))) (node (node (lf 3288670247) (lf 123154228609120) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 98962758123572) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 16845684774) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 990910677626060856) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1144046255673950320) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 1022425980218163268) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 12080701492) (lf 11476770955) (lf 11476770955)) (node (lf 3557187619) (lf 126457528238156) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1117005965339344974) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 8560172032700990390284) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 139647037456428) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1144009971319816236) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 9371981940512506298464) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436586065756268) (lf 101165002326036) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279055281669701644) (lf 1117004865827602437) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12685090993) (lf 1008901980485746734) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 1022413882771505178) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 7674737335355692335136) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 16643981356) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921925) (lf 1144016568389943354) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484301) (lf 124809335472216) (lf 16980484301) (lf 16980484301))) (node (node (lf 112159649513604) (lf 1089626) (lf 112159649513604) (lf 112159649513604)) (node (lf 29140480991253) (lf 737364) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 136347495645268) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 87970459942926) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 918833288956182580) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 963882476215304236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 1022405085738827788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114808558) (lf 1044956069761974292) (lf 17114808558) (lf 17114808558))) (node (node (lf 11476983971) (lf 123151745449989) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1022418281220735008) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 103365099356196) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 91277957880799342247591950) (lf 139649654702126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 112156226519116) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 6936642381429482881036) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 16644104312) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460773) (lf 15033172058) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933395) (lf 117654455795798) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 118756785979406) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1116991672560844852) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1008923970718318636) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620443) (lf 1022408384407977998) (lf 8523620443) (lf 8523620443)) (node (lf 3293449) (lf 7969786158045244817434) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1117010364392734806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 9298086853637220974644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 1022425978070679588) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 8560172052492199690288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 12482936890) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 9150621000632472748108) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856721) (lf 990879888347234316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 113258623778860) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128038) (lf 16912449636) (lf 104465954128038) (lf 104465954128038)) (node (lf 5973401671) (lf 126450683117658) (lf 5973401671) (lf 5973401671)) (node (lf 136905641107641) (lf 6936714443421567451156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102264984453258) (lf 1116994971095728186) (lf 102264984453258) (lf 102264984453258)) (node (lf 174830805049390) (lf 1144050653250650156) (lf 174830805049390) (lf 174830805049390)) (node (lf 123709890961617) (lf 1022435872601735188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 6936714450018637217824) (lf 3375389) (lf 3375389))) (node (node (lf 3825541157) (lf 126452763508836) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1008905279289163828) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 16845766704) (lf 811083) (lf 811083)) (node (lf 3260753) (lf 104466221613116) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 127556637229126) (lf 1597573)) (node (lf 3154468899) (lf 11677319212) (lf 3154468899) (lf 3154468899)) (node (lf 6107553867) (lf 9371873833230728282170) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 15235317828) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 13691297868) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 139651667968076) (lf 1482931) (lf 1482931)) (node (lf 101553310987325458780586000) (lf 9371954909019137376334) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 114358605185036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704458261) (lf 918829990421299246) (lf 5704458261) (lf 5704458261)) (node (lf 16711622825) (lf 963869282075574316) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 1144040757645852772) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 103364025614356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813465) (lf 113258623828046) (lf 15100813465) (lf 15100813465)) (node (lf 855787295642878112) (lf 9371909855430677545006) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892455) (lf 1022421579353014298) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 118757993938976) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 102266258800686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386436) (lf 9371954898024021098554) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 1859804) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 15033491552) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 16107044948) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353737) (lf 126450683117652) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131061) (lf 96766553096206) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 98961684070407) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559979) (lf 1144026463994478636) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454455960) (lf 1022420478901846028) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162371) (lf 87970996813846) (lf 3162371) (lf 3162371))) (node (node (lf 55528894275619) (lf 126452763508820) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 7896044232040197341236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 1022431475360464928) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 14765293604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 12080283700) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1117004865827717196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 81373255860236) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 17046683653) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 16643981402) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1144031961552732246) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 5903651739295679725588) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 918836587491065914) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 131948912263212) (lf 4094074925) (lf 4094074925)) (node (lf 6107619407) (lf 15234875406) (lf 6107619407) (lf 6107619407)) (node (lf 3162383) (lf 7969840201240773361690) (lf 3162383) (lf 3162383))) (node (node (lf 15503532199) (lf 6711623685) (lf 15503532199) (lf 15503532199)) (node (lf 118211393151171) (lf 1035926877187506228) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117024664621465800) (lf 16845668388) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227975) (lf 114361021104176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 62125695672361) (lf 12483067962) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416656582) (lf 963883575726997582) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919587536) (lf 990882087370522636) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674638256168252850316) (lf 6040158213) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104465551376534) (lf 138553901154406) (lf 104465551376534) (lf 104465551376534)) (node (lf 103367511405016791359471638) (lf 139646433263706) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905573990584) (lf 990882087907393556) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 4093911067) (lf 927853682350473292) (lf 4093911067) (lf 4093911067)) (node (lf 1564847) (lf 8264952088618760306734) (lf 1564847) (lf 1564847)) (node (lf 123709823844560) (lf 9932922900) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178785) (lf 96767761055776) (lf 3178785) (lf 3178785))) (node (node (lf 7046897705) (lf 131948912345095) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1116991671688265780) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 114361826410556) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 7674737355146901635140) (lf 155655)) (node (lf 11879653541) (lf 139647037456484) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 9150666023434607001652) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 124809335242812) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 139650460008506) (lf 11879702673) (lf 11879702673)) (node (lf 1071970524325265550) (lf 963883576666538062) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085497268139327664) (lf 96766418878476) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094675) (lf 126452763508780) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262892568) (lf 138555109113976) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 118761685926086) (lf 1144050653250650202) (lf 118761685926086) (lf 118761685926086)) (node (lf 1040507) (lf 6936768486617095995412) (lf 1040507) (lf 1040507))) (node (node (lf 4093911061) (lf 1008918475643289676) (lf 4093911061) (lf 4093911061)) (node (lf 140200551866543) (lf 9297996778346138517550) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013430876934635680) (lf 1022435872735952918) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260709) (lf 990895282852429856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3391845) (lf 15571058792) (lf 1204363)) (node (lf 11745452171) (lf 688172) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 1116994970223018042) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 15235334214) (lf 7315693645) (lf 7315693645))) (node (node (lf 3020038157) (lf 688135) (lf 3020038157) (lf 3020038157)) (node (lf 1466531) (lf 13825245262) (lf 1466531) (lf 1466531)) (node (lf 123709085573325) (lf 9371981930616901648462) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 8559955861018387841038) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 1080959577006932014) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 102260621656108) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 9372081023002843512934) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703804) (lf 8560172037099036901396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3422855203) (lf 1117005966212005966) (lf 3422855203) (lf 3422855203)) (node (lf 103366442483872) (lf 9298167915131978907694) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 1044959918455324698) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 990888686051000356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 34637904994347) (lf 11677679662) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082885) (lf 9372026955618059157562) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 6493893502061884063756) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198697611) (lf 15436128358) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995749) (lf 123159664394326) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906966672) (lf 1117019159478976596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852564533) (lf 8560172033800502018062) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1008905281503756340) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 1135020364117164076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295948) (lf 1044959917515800588) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 127553416003606) (lf 3449251) (lf 3449251))) (node (node (lf 92370051022980) (lf 136347495596039) (lf 92370051022980) (lf 92370051022980)) (node (lf 112163609419908) (lf 9371783757939645825076) (lf 112163609419908) (lf 112163609419908)) (node (lf 66527500738633) (lf 16845635616) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 8560172046994641551398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 126455917625396) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 9298167931624653324364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 7969687071156861091852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 98959536521221) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 131956428636256) (lf 12819308723) (lf 12819308723)) (node (lf 48933972254741) (lf 9371981935014948159574) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164280) (lf 84672327663636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 102260621656069) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 131948912345132) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145255411790) (lf 1022413882368851988) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3195157) (lf 990900780007997466) (lf 3195157) (lf 3195157))) (node (node (lf 8486285992611741450374) (lf 138547391594586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621220008) (lf 124809335062566) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293515) (lf 7674692312553558081592) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 14765555780) (lf 286739)) (node (lf 15637815465) (lf 1144040757645852679) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 918836584202731578) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 16845865020) (lf 1859787) (lf 1859787))) (node (node (lf 80396297311661228071944203) (lf 11678031918) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1080961229026295952) (lf 13690945612) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192783) (lf 9371909873022863589454) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 990895281510252556) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 138547391594540) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 95663149137964) (lf 1515701) (lf 1515701)) (node (lf 118211594469526) (lf 1135030259721994336) (lf 118211594469526) (lf 118211594469526)) (node (lf 2089211) (lf 6936804515414115024916) (lf 2089211) (lf 2089211))) (node (node (lf 1279055281669750804) (lf 1035940073407561804) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 12819308721) (lf 9371864819434403758126) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 16845553686) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 7305793446681575456800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 819244) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 102261293006906) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1044959922079203408) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174300680324) (lf 14362001415) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 132506252353743) (lf 117654455763028) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 990876589946519566) (lf 1859763) (lf 1859763))) (node (node (lf 1252013892092182534) (lf 837768490630152197) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 34638710399003) (lf 1116994970222805036) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 1022398488668962828) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 8560226080294565445652) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 117656670355540) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144009971320258606) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1022407286104293408) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506485) (lf 990893084097576996) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 131953073193006) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 927853680135880780) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 6051198665889813790732) (lf 17114734831) (lf 17114734831))) (node (node (lf 927837190414786694) (lf 16643981317) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 990906276760911886) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 1035926879268028468) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 136347495596076) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 1022401787338113038) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 6936714446720102334490) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 117656804687958) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 918833286741590068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1022420480512458788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277119) (lf 8560136023695180660784) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 139650057355316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 1117004865827799116) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 6493974566855176880140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 112155286667269) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 15435874404) (lf 12819259543) (lf 12819259543)) (node (lf 12544308434414017740820) (lf 123152013983834) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496542763149099064) (lf 7231844334202947633172) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403070090) (lf 102263507681338) (lf 10403070090) (lf 10403070090)) (node (lf 1564735) (lf 1144040757645852716) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1130511268542185492) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 14765211674) (lf 3277079) (lf 3277079))) (node (node (lf 3825541159) (lf 123154362826848) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1080962874132348980) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 846773493613166640) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 1044956072177893432) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 114362497499206) (lf 1138821)) (node (lf 3020251171) (lf 1144050653720461432) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 918836585276473402) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1022431477776384068) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 12482723845) (lf 13624254603) (lf 13624254603)) (node (lf 3557187603) (lf 131955086458956) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 1135020364117262414) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 107761535320076) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 810743599364210734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 918833285130780716) (lf 1515689) (lf 1515689)) (node (lf 66526963769429) (lf 9372026976508780085344) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 7231970434992514236436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 1117004866700378188) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 1135002771931168814) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 1022418280818081818) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 8560181050895361425440) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 16912449580) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1008908577824047162) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168844) (lf 1044959922616074328) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 112159850864772) (lf 737287) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286629) (lf 15033172052) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353741) (lf 139646433181780) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389599349) (lf 90169483231246) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 927840488210939956) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 112156226453548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570648) (lf 1022407284762116108) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 140204511707326) (lf 14765162516) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8338730055520019054755) (lf 123154228576340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 9372080992216517935150) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 104464611000356) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 102266661453876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1144026463994544204) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 16912449541) (lf 2214731791) (lf 2214731791)) (node (lf 134702859460757) (lf 819290) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107619411) (lf 1080981565830021206) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 14765113358) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 117654455762988) (lf 4094124077) (lf 4094124077)) (node (lf 6510272591) (lf 1022420479036063758) (lf 6510272591) (lf 6510272591)) (node (lf 3326217) (lf 96767358402586) (lf 3326217) (lf 3326217))) (node (node (lf 10847144904496058220550) (lf 1135024762902249558) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768159698950) (lf 963869282075836468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 124809335046180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 107763951239216) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 9371981929517390020684) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 87970325725196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879587985) (lf 5637505029) (lf 11879587985) (lf 11879587985)) (node (lf 104465954128022) (lf 17046683748) (lf 104465954128022) (lf 104465954128022)) (node (lf 5973401623) (lf 131948912345178) (lf 5973401623) (lf 5973401623)) (node (lf 136904835801273) (lf 7231862348601457147924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102264984453258) (lf 1135009369605242938) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564859) (lf 1144052852273938476) (lf 1564859) (lf 1564859)) (node (lf 123709890961569) (lf 120956211978260) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440925) (lf 90170691190816) (lf 3440925) (lf 3440925))) (node (node (lf 7046766629) (lf 126452897726564) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 9371954894725486215220) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 8560172059089269456956) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 118761215164496) (lf 1138823)) (node (lf 3959808043) (lf 12080021548) (lf 3959808043) (lf 3959808043)) (node (lf 5302214667) (lf 963872580610719802) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 16845930564) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 13825515598) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 13825114190) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1080977167783592014) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 118756651761676) (lf 2056437) (lf 2056437))) (node (node (lf 5704687637) (lf 95666437783598) (lf 5704687637) (lf 5704687637)) (node (lf 12416622761) (lf 98962086723628) (lf 12416622761) (lf 12416622761)) (node (lf 103972048106303450790821912) (lf 1144050653250650212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436585663037500) (lf 7231979442191768993812) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813457) (lf 963883579015348302) (lf 15100813457) (lf 15100813457)) (node (lf 104466222612656) (lf 95664223240238) (lf 104466222612656) (lf 104466222612656)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359023) (lf 14765260832) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 112161863598126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12248998395249496195084) (lf 1035930175722520634) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211023) (lf 2056412) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 819205) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337380) (lf 16643981396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 131948912345172) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566565) (lf 101164599672846) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 98962086723589) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 113255335444524) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586635) (lf 1130511268005314572) (lf 6107586635) (lf 6107586635)) (node (lf 3195139) (lf 96767089967126) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 131948912214021) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 837768492777685044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 1022435873407041568) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 127554355527716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 117659824472116) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1135019264605634636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 82472767504396) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 17046741118) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 16912449626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1008923970986836054) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 6789095454835348815892) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 927843783054671877) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 136347495645228) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523571287) (lf 16845488142) (lf 8523571287) (lf 8523571287)) (node (lf 3211535) (lf 990895282449776666) (lf 3211535) (lf 3211535))) (node (node (lf 11745419427) (lf 6711623687) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 1080962874132299828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465768) (lf 1022413883576811558) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260743) (lf 118759067680816) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 62125695672337) (lf 126456320278586) (lf 62125695672337) (lf 62125695672337)) (node (lf 936862535504150670) (lf 1080977167783460942) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085498367919587504) (lf 90169349013516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 8926216236) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1117019159478976602) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121530463204868280) (lf 8560027921910960783380) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812111373) (lf 112155823800325) (lf 1812111373) (lf 1812111373)) (node (lf 2089151) (lf 9297969756748374245422) (lf 2089151) (lf 2089151)) (node (lf 1013430876934635680) (lf 15234924564) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 6936804522011184791584) (lf 3244321) (lf 3244321))) (node (node (lf 11342766245) (lf 136347495727109) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1144013269855141940) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 16845832248) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 118759872987196) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548871) (lf 3277145) (lf 108864805060676) (lf 548871)) (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 9298239976024551850036) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 1044959920737026108) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 360453) (lf 5033271307) (lf 5033271307)) (node (lf 16174686383) (lf 113263388508236) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 8486466157483194499150) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 6936804511016068513804) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 131950321729580) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 139654620758136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118761685926038) (lf 1144052852273938522) (lf 118761685926038) (lf 118761685926038)) (node (lf 1007707) (lf 990888684977258516) (lf 1007707) (lf 1007707))) (node (node (lf 4093911053) (lf 1008918475777507404) (lf 4093911053) (lf 4093911053)) (node (lf 12819341497) (lf 9371783754641110941742) (lf 12819341497) (lf 12819341497)) (node (lf 827491) (lf 124809334931478) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 103364830920736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 14362001452) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1144016568389894202) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 16845946950) (lf 7315693613) (lf 7315693613))) (node (node (lf 5167751181) (lf 1106004) (lf 5167751181) (lf 5167751181)) (node (lf 1466515) (lf 126457662455886) (lf 1466515) (lf 1466515)) (node (lf 132505178595533) (lf 9372026966613175435342) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056403) (lf 81373390077966) (lf 2056403) (lf 2056403))) (node (node (lf 98966046916740) (lf 1116988374025961518) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622809) (lf 1008908577555300396) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 9372081028500401651824) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054572732) (lf 107762072190996) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2886000675) (lf 1135020364721520718) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1035923578652753966) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 10335576090) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 8560081973902582349860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 123156980039726) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301387) (lf 9372062984415078187066) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 990869992742436876) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 15436144742) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 14362116182) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906933904) (lf 1144040757645852756) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852433461) (lf 107761669537806) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893717) (lf 98962757812229) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 1144027563506122796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034196172) (lf 15234859020) (lf 15034196172) (lf 15034196172)) (node (lf 3514795) (lf 6936696432321592819738) (lf 3514795) (lf 3514795))) (node (node (lf 810740302977712260) (lf 138547391594580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162431) (lf 14765309990) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 131953475846196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 990876589812301836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 98964972404780) (lf 9731956877) (lf 9731956877)) (node (lf 12416606359) (lf 136354475212896) (lf 12416606359) (lf 12416606359)) (node (lf 12544308436063486623812) (lf 9372026971011221946454) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466033208) (lf 6051252713483388846100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644171) (lf 1008908577555300357) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021045) (lf 139646433263660) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1022418280415428628) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 990906277566218266) (lf 3162391) (lf 3162391))) (node (node (lf 1384489) (lf 138547525812314) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 963869283015376948) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893027) (lf 1044959919260631078) (lf 893027) (lf 893027)) (node (lf 3375437) (lf 103366441533496) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 127556503011396) (lf 548883)) (node (lf 15637881001) (lf 1144040758250029158) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 7896125300132025040954) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 1044959920871243838) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 11678048302) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1008919572671840334) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 103363488743436) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 139646903238700) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1008901980485435436) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1144037459110953056) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 7674674278363839266836) (lf 2056379) (lf 2056379))) (node (node (lf 1279055281669750796) (lf 1080976068271767557) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12819308705) (lf 9298086850338686091310) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 8560172043696106668064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 15435874348) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 1080966172667232314) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980517101) (lf 15235416144) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 14362402902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 1144031961552699476) (lf 123709085573265) (lf 123709085573265)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 837768495663366196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115739) (lf 1144016568389681196) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930329) (lf 1022399588180606988) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800639) (lf 114359142055956) (lf 8523800639) (lf 8523800639))) (node (node (lf 11476967587) (lf 6040485893) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9371981913024715604014) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 1022408385615937568) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522869) (lf 101166076067876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 136351119769646) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 8855365009061525962828) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 6493920523659648335884) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190347636870) (lf 16644087928) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 1144052852273938516) (lf 6107603027) (lf 6107603027)) (node (lf 138555110105268) (lf 114358739402766) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 10268893333) (lf 1080962875541815348) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 139646433132588) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305367) (lf 1022405085873045518) (lf 6510305367) (lf 6510305367)) (node (lf 3227913) (lf 8560027925209495666714) (lf 3227913) (lf 3227913))) (node (node (lf 56628003266595) (lf 1035945571099918422) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 1022424878559035428) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 103365904662576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 112162668904506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 1144026463994675276) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 6936696424625011425292) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 112159112134700) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 16107044964) (lf 12013854871) (lf 12013854871)) (node (lf 12544308436063486509076) (lf 1135030259721961562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905641238745) (lf 990879888884105236) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12483518610) (lf 1080966174076698682) (lf 12483518610) (lf 12483518610)) (node (lf 69823216705583) (lf 1135039055815114796) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 127553684439066) (lf 3293463) (lf 3293463))) (node (node (lf 7046766631) (lf 1135030260326170720) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1116991671688183860) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387)) (node (lf 3178833) (lf 14765457464) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 118760544075846) (lf 1204357)) (node (lf 3959791659) (lf 1144052852743716988) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 8855355991966666555450) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 1044959921273897028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 12483338298) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 136353133035596) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 1144027563506221134) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 108861046964236) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 837765192095219717) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 927840484519739436) (lf 1515673) (lf 1515673)) (node (lf 66526426865737) (lf 9372081019704308629600) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756220) (lf 7674692292762348781588) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6509830161) (lf 1135019265209892940) (lf 6509830161) (lf 6509830161)) (node (lf 12685025441) (lf 1144009971320127534) (lf 12685025441) (lf 12685025441)) (node (lf 107598382910851810972958756) (lf 846761398985261082) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457325) (lf 108862389141536) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 17046683692) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 15235481688) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1106010) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 819284) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085556881) (lf 1080987063388209236) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131109) (lf 91268994875406) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 98961684070405) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 112156897542188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 1022408384273760268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114808510) (lf 127553281785876) (lf 17114808510) (lf 17114808510))) (node (node (lf 1351717) (lf 6711574533) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 7527109350565335220276) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 1022421579755667488) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 107763145932836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335879) (lf 3473779) (lf 335879) (lf 335879)) (node (lf 97318524510375) (lf 112162266251316) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1008918473160212556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 990873291277369356) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 16912523388) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 15435874394) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586627) (lf 1117010363385856086) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 127552879132686) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 1144031961552699436) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620439) (lf 1022431474152505358) (lf 8523620439) (lf 8523620439)) (node (lf 3490059) (lf 6936804518712649908250) (lf 3490059) (lf 3490059))) (node (node (lf 10847144907794660253702) (lf 1144031961552699399) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118210990497987) (lf 98962086985780) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803273) (lf 1044959919126413348) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 108863462883376) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 62125695688745) (lf 12482986042) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967751) (lf 9150666036628746534988) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057660081) (lf 6493992581253686394892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 8926167084) (lf 14027071633) (lf 14027071633)) (node (lf 101167016493206) (lf 131956831289446) (lf 101167016493206) (lf 101167016493206)) (node (lf 48934106488855) (lf 136347495727194) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905574121688) (lf 7674584206371291693076) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2214813717) (lf 1144016568389681157) (lf 2214813717) (lf 2214813717)) (node (lf 12819325103) (lf 6862999539014284247086) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 124809334915092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 6936723457217891975200) (lf 3490077) (lf 3490077))) (node (node (lf 3825606697) (lf 131948912345093) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1035926877187637300) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443)) (node (lf 3375445) (lf 107764756545596) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 14765654096) (lf 1204359)) (node (lf 3959775267) (lf 12482723884) (lf 3959775267) (lf 3959775267)) (node (lf 6107521091) (lf 102260621869114) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 1022431477910601798) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 13825531982) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 117661569302606) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1117005965339426894) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 14765096972) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 963865986829303854) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622837) (lf 1080962874132037676) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 1144052852273938532) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104664395965) (lf 7969849205141493235732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123156108083344) (lf 113258623877198) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612640) (lf 1135002771931217966) (lf 104466222612640) (lf 104466222612640)) (node (lf 108203214782563847118798918) (lf 1022431474957811738) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 127554087092256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1351813) (lf 3506539) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 113261375242286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386380) (lf 1080966172667314234) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 15571116136) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863934074886) (lf 1089636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 16912449620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906966728) (lf 136347495727188) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389566549) (lf 103363622961166) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 98964972716084) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 963883575726948396) (lf 103916399648923) (lf 103916399648923)) (node (lf 6107521051) (lf 1022425976460066828) (lf 6107521051) (lf 6107521051)) (node (lf 3227907) (lf 103364159832086) (lf 3227907) (lf 3227907))) (node (node (lf 55528894341157) (lf 131950321729620) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 8264979113515059462196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 124809335013408) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 96768163708966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598041) (lf 3408249) (lf 598041) (lf 598041)) (node (lf 131403519221927) (lf 12080332852) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1144026463994593356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 5903651734897633214476) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 17046683655) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 17046683738) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117661905731730) (lf 9298167937122211463254) (lf 117661905731730) (lf 117661905731730)) (node (lf 66528440164409) (lf 6936669407425293664276) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563942553) (lf 102260219002885) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 139646433181740) (lf 8389107765) (lf 8389107765)) (node (lf 8523571279) (lf 1022401787740766228) (lf 8523571279) (lf 8523571279)) (node (lf 3244303) (lf 103364428267546) (lf 3244303) (lf 3244303))) (node (node (lf 127005338427555) (lf 131948912263173) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1116991671688134708) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 1022420480646676518) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 1044956071641022512) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 1144027563506171982) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8892402629997261095088) (lf 6936723446222775697420) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 123154228576300) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748119) (lf 1135033558256894042) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904768684216) (lf 90169885884436) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 4093861909) (lf 112159112200268) (lf 4093861909) (lf 4093861909)) (node (lf 17114325167) (lf 9371756733043346669614) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844512) (lf 16845537300) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277089) (lf 990893083829141536) (lf 3277089) (lf 3277089))) (node (node (lf 11879653543) (lf 136348368306276) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 8855473082258443518004) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1022425979681292348) (lf 2056429) (lf 2056429)) (node (lf 3539285) (lf 14765490236) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p29184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52484145458dea17642a28b9f1a0d15162a284a70aaa2e7e027804d0d520bda4f8c0ff025d1556041852b0e1a15544f8854f0aa2154c64649f193e2326c2ad8ce093e315742af8c828aab1c342aa8cf1191e158466845558e1a27c466d8555192d27c62ab85591901275687e85cd0bb2281430389d50d020c64675837b0d3a1bec354870d2212341c5cf8e1101da020c295910513e12e7e6838bb5173e154c5d24e118d3a1bec67586a9221238446f58d5d049237ca708c6a70c22181c17881e5005e38441f1850d13e1384625880830a560f942424d078a5e33be25e808299d71a7437d8e110d520db46758cef221e020a677c36d01ee0e8a675c36d0d52337e026804f05f53366362885590c6215434d4c9590b620123adc8690eb5286642d877c93e31c344f88d071956156c67549f193e243bc66c49f18aba158464a49d593aa1a744f3c3190df5275687f8a0521fa176438689d51432341c33c86110c0e14bc292808319d603ac240855b1955275687e86790bb22814308860713e214bc29289d48eb321ac3ac49d593ce15742af89d51916020c075848093cf279c66c80830ac203ac2408c9493e343f433c85d9140a184430389f119de279c2ac8557192a3364240852b01d6020a4f8ca050aa627c4295855d19bd27c64f890eca21f055417a510d82be442e07a8082a213013402782f6a2070d5c1a988e6a1fb1a7487ac3190df12816303869d0bae19ec20786f693eb03dc04149a38d3a0c6437c85cd0bae176437d8607140a440c88486811346149487f49a3a1ea184430390fd010641d402589f5139a389c23f83cb134543f671886110c0e03ac6ae848108e243f464851099c7a15cc2a451078aa6334a881c69d0632440c37d5105894e1512502c69d06321bec50291038a5e43fe2a48e3c940b1c3434e83190df217642eb90f3140a280c37d860721fe43b43409101897215162a28e3ca1ff1c345028a030c0e14bc87990ed097a1a0287ec55d0abe32124f6c7f709d527ae4f589ed01051d460318751100d43ee03184a121ef43dc3a750f9900a43de42d87f0a1eb38c430880410076117c70e8d490872262a879ca03140a020a878c0ed010505c60b0808282df05c4012816ea1df157c64550ed85160a2404150eb842e0d5c19a50e985f60bcc0858153026d439e3e287d11029439638686530e6920064318800a1c703e404150698e1205a483450e18fa21f1241ac84d1069437e1ef85aaa1bb21ec3dd87318e0a1cc43498330a1b7131443650d98cd209cc134481d90e2207286bc0eb0191435611190a0a1a70f2c2cf503984461c3c1bb8365207143463178724a0a718b40539052a19f029c1dc8440a19b129c23f50cb884a116a864c40d0105431e3a880628f6b216c3da47b990361ee2862c5a90bc11d263a48792a1871944340483d907a17e2860c64d0e651c6638187188e871d0c43750bf8e1e088c1bb8346a17b088c30b480b90fa202a818c07b00fe067a40fc3df0bb91d1e3a3881e8a6b1c3c81845318a6201fc29a50bb8e1e0e0c39c50b9885a10ac01847138e0a1c4c85bd093216b1c1436b86410e6116962c485a4a167162c32a83df0b5d42c635f8bde8e3b1afc38e50af8b16163c0f248378e9220dc2fc50ad8e3617e4436887d106d204e3a38812901b21c4406503f8e1e0a8c81f50ab8852109c01850a9805a05b2853c5b30b4142968488880a14716342c78030a1430dd438782a306951fae42687eaa13f150c3198728a13b19a484dc86f10e2211a847d02710891e76310908f0cd21e7443e8844a13318ec84bc7050e613e2e7c58f2303063a4284ac2750cd5424e842887aa123218c419508f842609d4128502ba05617e2846c5f91022213441e508b8c3a42263818712a10f202c842c87d10d91e8642687a0a1070c2403187b70ea3210c3a85081854e1ac408782f4a0ff0ea41f145a7809e169c12f81e485c700fc0fe81ad038d0b6616c86a305c5041e08481070d6141f614e8342815b194405a80ad0c6202541128616a0f70a6c17a4f95807a1b2c0944f9387e20fec7c94f8f835a07121d7c051075e10941f04f8d9f1a3e541f68f8e9f1b0fcc1fc8f8ca0f31954212861682430414090507783ee0c0a83ac051080e020a839cf9f0cca3e62838c03b01591e0e43587828faf21a43eb437f8e1a0dfa837c4b3010541b63a4906b90da1c6a1bfc65b06fe1cd2834c3370d321502057c0f1015d419e0df835b0e8941961929063864e020a830c4110105417e35f87050db213342f3c5e70e3621b43a487bb10a20cc42fa869a8bcf179c2f5869b0662417642a88630f7d416e08181268e8b0ee436180a70b0e1664413874520b31e543f490350bee110282bc0770a6520fe3f685f90e8e20fa82ac65d0909131643e87ba897f12fc03d84c4a0a71224828c417087d40d63169034a05f161c3628627205d413e08e84eaa09b18cc2a3504b853a0b82824c80b099e0ee43a487f709cd411e3b5885b0ebd41161ad81bf023a3bca821c31f05b9410615186b0a07f0dd41a147278e161c9a81ec6c10c560d7438a503b8e1e40e61518342a06f21fc3dec8710f7940d6053823ea0670a4419850318546088c1a1502f837e1662816c75b10d21fba815c871107140a61d484010781409e43e887a8bbb162c32b81e30b5d176e2ed80810bb9) (q (ReplayFast.packedGroup 6 0x12c06340c980960322058c03b016102d601d80b4824b00f40924129807a04a22d6c58b0b5916ae2c585aa839700fc0e541c7807e071a0e4c03f03910efe02083be878701041e143c180820f021e2c04107890d0e3878342868b1c3c1a243478e1e0d1a1a4c70f069140f6381903c8e571c2c39547298e161ca2392c70b0e491c8e385872288eb012c23a4c318e0630c2857c04f215d40a60209028846708dc1198e7c8e771cec009511981ca0fbc2905117818e026404d8616a22b0f942c683b10d61444e3078229044e1ac426dc4db09ba00c2888c6410b4111d607684752215443e34f86f6a217026c064510584460e0413651038096013c1354c318e0e1c2461851018c4e06fc11d50ff95d2154c56e50df8c9e162c2e690dea1fb0144285506d826641b287bcf5502f23a12877c50721bb1a8437d4b9f8a5a2e7a85bc1770306399a842c15502a61bea841c64f084a1202836c52b0a1541ae66f802b0216079417d50338bb20c6c37c4e6f803a007c0b64e278c9e129c3404c818c9e12c434049e58c9e175c255867a910b0c7c16c40658f3e01923e2c7c50fa22212437c70313c91eee813882280cb019400a806f00e21eec14386510d0221bc18c837b1c4d21be143865104460ddc13683190746067c25680c88f771e7c01788d71cde3e843dd871b10de24544a4892f12ae188c35e821d06de3202437c8d71cde3e844374e2786d60e72437c31906d6389a40ec571103a21ba3ddc8d71cde1eec7d0d103125e0d7447547bb86da39bc835862b0f7624544a4892f04261af41be89571903191c48cc70319011eee1b687031232248c4b68deb0f7621f4436903c92330db43818fa112320a4410b83310f7621f48194fa1837e00540378065018e0c6400c803f00e63e847d981e5071234f27d0c03f1d6a389c1c48fa104923ea23a4c7490f7541ae448836d1cde1b0438188e311d6240c6f5862313c9418e35084ff0df521ee43e887b216939be0328073003201d400d80711cdd41762c388230f4e165415e85b105fa1be2819c6bd0c461c0c8354f478d7a188c38ac7030e29376e2c58dda9cdf0c64151837510660bd485781e50b9a192c33d86ff0b56140429984ad07c1398e3d58797909a1e5a71cc6a30df1389e01e803f1c3b3ecc78d82b91fcd384601d8041096a11926fec17d1b1d1c5e38187169bd708748194ddb8b9a1c026e8cd3d039a09cc1284d8d9de235b673a817d1e95352632784ad0d0134f62e68d078c9619f2678c1bf1f51320638a8a09a10a4372502c9ef1cde05f47a349ef82ee060c73149e5a0da1eea4eac703216e1c524d3c4fd0d61221644290b493470a1c1bd83190745265e15e8829905221343d5498d904e218c3ca479f8d961e7a4c2c60b0d01260e82e869a8f3f00f401f829b0f3d25ee0df8dcc91fb07a46f348398c9e12b433d483386320dd41794735894e19ea38dc64d0e691c0632585ac8bcf149437b42558ca20a1c33e402f805e43f44d1870d04aa19e42f384a70e0220e44874701907223cc2af88fc8bcf173438685e70e02279450b871b095a157c4d3471b8aa627ba380c6250b62161c38687010e1e1af438d8832907300ec01f883892eb213441448399be6376c11a8d488bcf26644c18553130a12b42af897a84ab00bc01d804121fa17342d889a30b0e1c3438086110c0e1c3c340845f04aa188c35e82870bce20ce4b088f712fe27244dd89b106ae085c32084192159179e35e803d007e1c3438086a90e1e1a7438d8999131a256c477898312361b5c1ab84cf06de179c14889330f3f0c6416f471b8d7a188c01e803b007e01042c387010d521a741dc85931a7a35b46e8882710c621cc38d834d04720aec17088e684ab09cc2c389e5142e25d450489970dae1904143862508322434494821706de17e441d883910c621c4419879f0e9e09541e3855f016e11fc4d340bd808602f248fc77f03311d3e320859e8a8b216c3a780628a43127c057d0f700c500be057869d140a43f42ec86070a8a1a044d189d5123e33ac2e685b10e021aa432f86dd1c62371407185210dea37f40a4828b010614ac0aa815b1b1a35fc0228035005e389c1f78c810396376c0f9908299031af4311858705be0b740db834d0b2a1c54402c82710c621ca017c3e5005e0a1c35481e505ed1486718869d19d6371407186dd0df638e41fd814b0ade127c3f8885b100a148428f84f119020f9401683a91c3a13946bf8159024532062798e26815f1a7450290fd0bb2181c2a28681123e33ac2e6865f0dba119c7188dc501c633c437d8e39029615bc05783e7190203ac83140af9c6238e41fd84670d4e13c428f880510b61fc425080af190214240758153010502be21883e320fe00a470e8439015e3522678ce3119e214ac04180eb08e23572678ce3108ce0f9c2358e2684b7096c0f24ceba21a267437d480390061d9e4348766973f14bc041499d82ba442a48fc6070c22012c028847f173e1bd448f8c811339214e43888530d3532067188e2708da35724cec6a7009a0144284899d1c7213dc713491f809a36322a2d0fd140a320434e85450df619e42ec891f20c5286650c876a923f38e46f986a70c26181c026804b009e01446c68d5d1bd609ac7138509049213dc48f476590d61d92668cb21191f0d4c59745458a8a320625e91008aab) (ReplayFast.packedGroup 6 0x188c3158b54a41f00a4838520d83ee0a02905c62b0e3141063879040a413056c0945207814e064a902c2ab0691480e288811d2403133427551ff81de02d28fec0e9019947ee32a81e10b5d47e63b28768a3ef195430b51f5812205b28f9c09702d947c607380b49097078c42551ef8d9a0d9c14e872523db180c1a451eb85460bd28f4c1f5218d479e1b291d4a3cb1ad438b51d585460dd41a2513586c242ee35f913487070a8c1c191d5217546b631291aca3c7106422051e1823a13b28efc80b0ee5477636486f6a3b7078c17d51d98c521c628ebc10b026d214642881e5004e05b28eac60b0695474e08e8190a3a301dc09151cf86ca4736301903ea39719541ef85aaa39306fc3628594a38f0d4c41d51c586ea0c341b1839ea3871afc38b51c18d9a1c928c5c37906ca462c8c68724a37f0bf417a51bd86321b2437d51bb8da621528dcc0f5033d46de36683690e4946d615281e48bd717ac19b51b386b23d1a8d8c29b06260b6a8d7c6230c562d928d6c3b90b3146ae19f86b0a35342e430b51a78a4a46728d2c4a5084a45de32a9176a347023c01851a18c5642228cdc377233545663609158a33f144c273519d8d960c7c37d519b844645d28ccc35f232f1b0438b51958d6a1afc66451938eae21b28c8c5450ebd410e040807d0a75310e3659042980f46446038351188546461af83591785463e03c807d033d46362fd8738a3171a8c39c860b06852dbe8c5835f06b62dba8c5cc0706c22c7a8c4c07b077d461e19e816ea30b17a4844518385220cda8c0c217066945fe26684e6893b02bc24e517d8c461af484440cf8132033a8bdc09320e145e63bb818ea2ef0f7c23d517586c641f28b9c3ad077d194e3298732a2e316c42d5516f86ee450a8b6c6c710a945ae3e887f0a2d316c437b51678a1e1b8a8b2d0930e2906c60d881c6a2c704741af84ed0e2a45863fe8876a2bf0ee4273843b0fd61fea895c543225545762d785ab04061792060c225018209b28adc3c708f545661af8714a2af1afc874515590ae11fa8a9c6e30fe621728a8c413202d453e17e82daa29b025c063514b8d9227bc20986faa2931d0c42f5147882e41728a2c6b70b6a1b928a1c223068545060df885aa27f025c067513d9f3e3e6c3708f808f4b1d343d2827ea27716d4435c62510d544e62a18580a26f421c38a51358c561c52899c1fb03da2102898c12f225f1d9c3a0512d80fa14ac2ef86fea25718cc3915129812e435a893c09701914496085816aa24719742528543084a18cc2408461018a030c83851218aea1bfa88fc4a5084a11ea88cc2850506020a88bc5932223139c875c7fd105543a63149088a1a708741ac871521b60cd2856c6330e4941ae07b819e9df3145408e81bf1df141a61e3859ea0bb1c0c10e8359215937ae15884ea93e308140e549ef8d921be24cec6b90a2a1b8a140c74d0f4a0a0243ec5b10b2521c610685de90d70ee42c948698cb21cca23ec60908f9218e1d483e490c3144c371485b8d8a417242cc0492231215e025911690a30a9c835484d883241a2425ccdf21d11e7613a879c815b00ec05648438db6434a3a2c62d0e8921062c49110907b06144f7483b8e1237aa419c04513e11d3e2c4874e84b7013c12d482f84162672413c2a31065209638490ea8b4716242d143358e120cd22c9c5870b25167e2c4859e838700dc0e141c1806e07021dec03907790eee01c83ba815300cc054412f808a04ba096c0450259047e01a811e8177010c05d40bf808602fa0e9c04703a5075602381d483a3011c0e841d7808e075a1e7c049079d0f4602483d0879b01241e643d580920f521e9c04907a516862c485a0904321c4412475790fa1d5a3f9c87d105d1e3e421878e8f0b210c3c247a390861e8a3b0c8430ec11f7642187f28fb7210c3ee473f90b61cfa3eac85b0fa91e3642d878c8ed7216c3b547d190b61f6a0d5c7d103551ebe3e887ae8f371f443cd47798fa21de2046c82101191ff641087fc8fdb20843f6477790421dda40dc84d1079205e426884a9013218c43047a990c61ea23fcc8630ff11fd643188268f9f1f3c40447e58f9e1fd23f0c7cf0fc11e9640d87a48f23206c3c8478790361e1a39ec86b0e791f4e43587d28e7721a439d47e390d2205a3e3c8690f8d1e2e434878a8d37216434d478190ae1a6a3abc8510d3517e642085f88eab20ec2fc44238fca108a3a9c7e3084506ae3c081aa811b1d5c04640638eaa018a3a6c75300c51d2e3a680628e831d2c03140138e82004a39fc73f00251cf639e8012a14f18e42c490a686631c2419843398e120ce2199c70906650cde38483368a831c1c2a045958b0e16522cbc5870b2d16662c38598a0cf18b4833510b8096442a38dc70d0e35435e02590d68e03162c3805083894e420a713c6311c4d38463188e10805f1c2c01750d18e164342860c70d2181169e0ff85a6a23b03c4838507f80a241fa84fc70b213d41f6387907c9f1f07f47c74121807a048288dc09120e1079602781e487cb01441f243e980a20fa21f1c05107c50f8602883e087cf01441f347378e1a1cda399c70d0e651ce63868738838b00fc0e2434b8e1e0d2a059c03b016506d62c781b4824f00f40934123807a048a065c04b0195033e02580ce8b5f162c2d7505b807a416a09bc04d026d033602580cc818f))) (q (q (ReplayFast.packedGroup 6 0x23f698d88fd1bad36660a581431ae534ee6cc81791a754ca60128122a64f056c29d532582460b72991c40b07814c7e98f82dca6431ab498fc2f5180b053c0818122980330146004d69a63e35a415a8d62a63f0adc15c8dcca63b114c058531b83ea07bc6e34dcf807200dc6e74e1587fa0fe470a5319a63206140bd8d5ea63335a40bb8d98a62f036c0718d40a62b115c1e14de79bce34ec0c18d689bcf06146f342cd859a086a6a9c0470086354a989c08f0195379e0c38d2c9bbb37746f781eb1bcd37760fc81ef1bb94c469888dbd0ad236ea988c56d0ad638a2987cd730ade35c2986c161080a14ea64ec76d025d31f66dd81771b3d313e64e8c4f077231f2985c81b0f820cda984c5770e454c1e0ab8128a60b0ccc0c693038eee1f0a662c58b199232fe65f85b319894c0609788030a354bfe0828126980b16cc60252fd81a6431a688c12100d23ada10dc58f0435342e6858d090b7e3442685c5b50b72342a97dc4c50f4d4be609e812e8503038414052f7809201146c152f58d56141a979ce3f1c6e1b846fd52f188261782977c33725db17dc2a052eb8b1e08240e351178c4a0ee488b52e99c36139471b52e58b1a0f0292ec44d08120efa884c6ad22113ade01e8eb6a47705640945115881203cc22784c89da703cc92e4ec781e613026d6c5611545086e10381c6839f1b142c882bc837736cc6d682b91ac106ae10d81cf03760a4c0d54ebd88da216275bc1050122428a75ac07f00fa177a755c0f9098d280631d86d1212d27162ae85531851252e2038a0080a701140298eaa8ea31d4428d42d7a2d6126a02bc5fb0c0609b2029c0471d6e0124765805305d63af402b86cb218a3b4c4a5840708023b5c16b8ec692971b2c0238eb700923b2c1778ec714023b5c16bc6e11296271475a84e505ae3a9a862c1550a0224ee202853680af011c75b82eb1d7a014c0248ecb20b63a9c49d8ed302aa1404202853720521bbc76382e300ae3b5a49dd05b1d4e011c75b82eb1d7a0124765893b09ca3b1c20090c49277011c75b893b05720b8c75a50c580920bbc7654a01840643124a5c6e10b222802177c3a90781015e75a82b90b22252a029c0471d6e01247658d5d00a6055428084050a6e013417782eb0df216a488a4053808e3adc178805305d63af2029c2fd00a63acc0a880471d6e01247658d5d1ab60bbc840813700ab140c3584053808e3adc0248ecb1aba356c02985032475014e769856b008e3adc0248ecb00a6015402b92e50b523b5c1758ebd0dc20c243da92e78efa0662972c0471d6e01247658d5d1ab64b9417882eb210204da972c07f07ca0ec491d52e38552089c1a152e19e9a39e40be8ef2a5131adc94452df81d2453296ec6770ce2185a96dc37507454b6634183990dfd4b5e83280830bb21bfa96ac425094e45da969c20703954b4632585cd0cf54b3e31791c186ce4702342d0ed0d071a142fd8682a59b18c425a867a9087162442152cb82a204da964d0870a8141a6834847aa58f42248a486e2a58b167c37183c70a1e1412961c3c7090e11ea960c6590e714afe3f9886ca57b21d440b866686f30de439b52bb87be141295cc5bf0dc54ade0488346a56b0d9481f50798b1641e2959c5cd21e94ac644088090dc54abe0f282f2a50f4a1c2ca51cda39a1ca2956c6e510122122955d107212d45ce8b983bf07521412954c97510214a9e1cc86faa54b164c21d92a38fda20aa950c20903954a7e20683c4a53b0bf428786faa5371c3492152998c76187c2498666a52f085c19852958c6646da949c5b104e619a2865c4a52195453e441888112ea20242ca86e5036e453a942d28511054a4614e904b05b60564091528f863e1bfa946c821108d48969128880a51716fc2ca92870dc94a262df8592a50f208442f484f8f36213a942c8170cd14a0e189907aa5031b041a98714a4ff1afc844527da4f2055409b84ff05da49da93dc5d900ca020a93cc10d021e49de37786b0826300ac0128131242547de1f283e1075e47da93ac10f021a1ac2939c08f01ce41c2938c65704d149be07f811ea4db17ec304845e88cb1194300845ca4d70aa41138348a4d3055c09152678066037c3a0526582ba03a486452638dea1782930c5730d01120e3f0877088fb11f4241525f81f2132292ec4530991496e07984c6a4b317ec3048460a4af16cc1de5255a412048c29d86cb020d427630e909ca4a70fcc2a2525185360bca927c65703c616b2926c6cd0e55492e22484550c2d492627b812e8f0320d43c05247a4521fc2922c1110d61490e14d86b0a48313c4299523f820a048a91ec2e70d6148ee17786b0a47302440585237813a05b2153c2a70061487e90f875e83af1e440eb5235811e039c0644731a04e131439852338d5a0bda918c709245e206c3e088830e6148be3478697245b425c81bd0370661427684e9088a457081c0e252298ed604ba864c0412191489e1fd856f01c61482912c8090dc92f7e36186c50d6e2f7a42ec6e70eae21727bcc0d701aa3de2911c0890179488607180d91d5d487e3b5812ca43b00d401c80371de9486e0f581d6a4330fec7165217a42a30243638ccca42b1ae435d8be0a427136c28351638d82458a852c6d7216a42943a752118d5e141a431c40110c5441e404888099c735e415d8dd699bb338c8838cdc96ab) (ReplayFast.packedGroup 6 0x50f603f943b80fa1792a1ccf052826394a8efd41923be0642946d28d0ccd50de3bb8798a86b05a456f543382fa13b2a18c6db10a950be0e682fd05e51d563fa8754a85b144c275542b899e106c2a0508d88324232a0dc42528354916212846082eb49140ba54298d2e206aa13c0a70c5a08f2846d08d2831509678c8e8d03063e12a11c62d103550860c48f8490b311ac42c541f82b248faa0ec5b90cd1506e2528480a5531b0c1dc92a92833133ca0b528b8c364a2aa0bc4190a8150569468668a5534aa42cc541381e202d2a08c5fb0c12116a1d5c3ab0785432e31990caa81f1b0c30d85bf099e0ee420c859325521502a06c63f0cd114d61c08534a15300a4854540b805a049aa04d33f2239501e03187e50935501636a85130dcd500e02883dd0061080610081e4a80303cc88d53ff8b6634928aac60b0c1e18548aa50698b7241a29fec155026d49c60f19270a7f716e468d4ce9899e1502654cd051952156c67453f984d2435c13853f785524f941a553f58c4208f2429c707099e214a426c6310c9e1094841847b24e640a422f45f9883217e440d90e110222132948c6cd23de4f949485325812202ca948c29d25220414825922b05b94a4614e9291038a01f41039324a7e7083c20385e4a7e3078c92782f30b620bf437252938cae09a494985ac836b08840ee81b4a7df09cc34153ed8c461af42ca53eb83c206d2837c4b720dd4fa69f2926aa44b4894500530b8e124c2a942c63b0c3628042df9284a7cf084c88050d98cae493c0f185b121b137466e88ddaa7cb009c015816ca31b463439452ada55a19a295bc0a706b639e2049c0b301264ada883d10714014f8e1ae821304ea40f488093e18f3621e28b2d165212d33be25d8ceea38f4a0486d91c6a52f0a441a79296a7970bf41ce4cc58b7e3312914c13b245149ee2eb927a8007012400152278296489a889c70f22254f1603b923ea6e30fec9e2517f8d7e45fa917c10126e104c603881308bdb17b4917512d80fe44b23cec63f0f3927d602689f4a67b036499e533581ba4cd299dc3f9267549260a092488357161c0d55265841e4992931c41324c545163699144a69f101c9e5414f829e4d3a9efc40d077d4d062059340a513186c944525186264942421c64310854f4610281c49ef303647bc522181ca4882899c6d7226546be30e91ae90831b5c4204833827620ca3a7c6d70e9d096e0ff825a81cf039c9e853dd82ae48fa029c04300a54c4e07393128bff102c972402f8bfe00ba83fc40120fd3e3e01f8f8ea7b7438443c8716a7b3104c29d4171841605c29ebc20d0bc90b3e0ac82cea7ab0fec0728740a7a703cc05a42cf859e041a9e8c08f246a4f3e32e80c6a79b19748a653cb8b520f8a05fc471017d4f263008480a78f149428553c58ad211c424d53c381e2446a9e0c0eb22994efe816849a8b4f009c2d3933ea77b182c30a8484a77703cc2299238a6fb056c9be8122a7730eac1df4e49841a392204fc09f013a185a9dbc43126bd4ed607c820d0cf20a329bbc0f326ed4ece3278425276318c430b53af8c52106421d49f582a227d29d6c631084a420c9d5c263275303ac42b53a7882e10ea9d2d09b0cd54e8e364912aa743142c8318504a73f100c1f152e795a22abc2ad8adea43f0354973426fa446040490f426784de182c133539d8b1218e441b539b86f60bd2621c29d06c6310a9ccc5cd0dfd11761be873685df0bbc22e539790ea25d42cc539585464e261ba9388a72703a48935391861a41ea9c7c6a305e90cce1a88332a71b03bc88d538b8c62083433c90c908b54e2618c82f4a70f41c4232535187ea0e9c2359350900f431c403851e875f11f4431935f075e195424047df877e4d7c1d5847a83af075c3ef5385a6ae04b2922c11324894d761d3935ca7070fe48635381834207429bfc03907ea431a9bec01f002e056c2078082a6f71014041533d81124cf29b8c03301c604f40229370a6f30f4c3f08062a6ef113c0585191a322488a98ec0f3263919ce33985e4a65b0ae499653758aea4dce0af853aa6e3431c3b6812ca6df00948384a19943206629b6c40d07814dae20383e4a6d303bc9b3c45701614d960b086f5082614da9b1c0ef01614d860779070a6bf0ea420083bea6bb0fbc1e6535b841e020a9acc13f03f604b418493578f721dba9aac08501a602f29a9d275026d0f8620283e0a6a313e41e6534f820604da172c2e50d61238647088dd01054d360829060a4a70124929534b802e007c0415349802a00740414f959f2a048a083c10702454d1e1f7846b09354d1603b807b0a754d0e0928f959f2a041a9a0c457077d4cfe04980950c2d48a607f9228a67b11b405e533b874e16741e7533982aa475a99bc03b01de020a3ecc3ed074e0f341dd87d30fb1098e12c82630c2d4cd611a80a8a667011c998c74d265f1ee4181532d83e60c0a830c15b0245415e03d905680071f6c86380030799392607c9060859f0b3c91d483d907a39240bd8e529a7734ec0c3817b1a614cae2b58e34a637025c8514df59b4215bc6cf4d699ad2372c6fa82bb1acd355e06a8d569c5b35840a38dbc9c2f1f5c1e74cc58b7232ea63bc13b01fe04b25fdc58b17f633141dc8c7718e716cc6394bfb8b7e16d463883b919852fe62c58bf797ee2fec2dc8bf89c2b385470b83f51c59)) (q (ReplayFast.packedGroup 6 0x18c439a5179a2f21f0aa81c35116f9540631890c2a9ff060473a54fd8cd2199c9ea86e2a9f712d434154f9896a1602a7bc63b0c8a2aa2a72ca71239629f2a66c3c709f52f9640486b90b0e2f929fac21d06aa029c13a83310e924fd2a3ec0a71d1551ae212947ca09b0da436691b7209a1c9aa16c11705b12f965f28854a85305a45695423a9ca30d2849d09322f9500e08e8351057d4c3632793aca5df21bc19852eda80616ba8e0c6b92859464e03b828ca277203426785410be6214a85dc587232645f283ec15d033d338629d850899bb53345004c9b823a20a20efc22103bd30c610e90ba86734bb419c4be58d7216fca354b53a5fe049c155834486cf0d9c83e860323812a8e20b9422938b1ae489d44dd97ca13741ba8a7889bb2714a748aa309ba30c43968ad317ca15745a98cdc938b13746188ad317ca271226ecaa30dba326c95a91e7054648dc09a84dd261a0bd2633c5b90b3d30c65f28aa329e2319c08e8c9b23160a8c1b28b631862343a64dcbe514f1319e5df918b17e930c61a292e325fe538a5f2cad30e0e50a46188c6706fa2f92633cad3186250a43838c6717cb326c36889830aba2f9264dc70719c22fd436a8982986350a4569870719360df46184c9ba8522b4c3838c67186330c4368898314c1319e569816906521b748608ae121ca05bc2ed8ae50b7e3dba618c169099e1c1c5fa829106a2260c9778c310da6211ca1594450a82344c64d8c670bd210542f791cb22ee4b542d884870cce3452618c169099e1c1c08e8c30a9eb055c0cf54f186d20a6c366830d263d50a6a788aa2909b129c4264c2986aa085c310942896a730a45f292b523ce0d9408e822725fe538c5a954f38b16176c71f54f185361b34186836905ba0b6c60294ef9f1e0bdaa76c61b04ea47244c6c98d220153ae0489362a9d30dd487354e784e60bf41d14829837e472441482c0a9cb2c9c8338c12a8fb193c253947d2052116a97dc291042e06fc19b92fb05814fbe05383b90c4e25d43f5879710d6110ca1385b1090e4fbaa71c1c929c306fc1ad8ef2a1870a1c8615303a6060642a6fd0c115d5537614886d1245b0dbc323821d2459536e2ca82af0dc953663ee87b6a9af04d401854d58c5e1ca2a69c4c51045534614d830d05e5533ea179458a99b21fc3de9296a177192420b8836904b0d5c41290baa8e3106ca384983899e047435c829102d20d4461885410bee17cc4c18336a9970a1c1334aa395462ba2a64c1dd05e5531e43987f909d50c0635c851906021b9aa61c5b51081513e2c4944e9547530c1ba8aa2a98b15745624d758b6a4722551d4c315461ae42a48ad3099e2bac3688d74a92b19042d24d7585461c0c8738a2b14c244d408e886d292a0bd41798c0505c635d47888efb055e1d5aa61c54914f205bc56981691ed946164068743230a33a2a60c53525c60792873c2a306c60c349c882f3180a439a551c37906fa2a8a986c507261a1432960c5bf1a1130c614886b9101e205440987f90f52438427582bf066e1b7c2fa869a95472ba453c8c310e36439496086b9298221b41bf8a4715ca18745518ad2a9834224a5f861d186d52fe1ac8716a7b70d4c9ed54978522464c9404aa3843a2a8ca4b8ae2a97b186c40d54bb81d20322a5cc0f503fe0a328d7d1af21110a9e15282a6a96f3ff480086e11fcd52d69e994130d01436e3178722904b436c41254b3858a1ac2a58c40908f552be01f803d05c152b634c8330a957419c67647bb94021eeca24529fa53e0f14204867aa8670ee4a1954a99e6a408c272900ca94f3db40bb8f34a94b191c84b547d894e51f49224dad9b5a2b128b2c63b0c3a4592a51c2731c4d17b62fa85eca943047479a53dba7b620eaa4fcaeb15a6157c55150bd8ca242f2a4ecffd1fee139478d549b810a034c0545499881614eaa4bc5890836513a9d6d3ad1c4d196e386865b2179525691d8f34a9273e7479a81831d3d491631884a724895246253842508bd523e20483c4a91b0734a2f548b8d3213aa977c80d0f7a4bba0bac09f02e9397e0c48e5e96d305a4a074b6596ca16d45b4543ba7b2104ca1d548988160f12a43c83f274d521635c83b922225122a41c41728a150b6266942ca9031fe4273547f826a137408a51bb8b1246eaa3ed27308fd50ce436880b2832133c43987f910ea1faca1991e2a85350a419b547b82d215025d0cba103c63402a18c6550b554a4e35f8703099a50c2947c5b1251d077e0ef9292a8f304744ab54778cba1202a3ac14509d551ce28784eaa28f18a43249146a8e3192440d546f88d6167aa36c169285551ae37184e1251151a62d8924ea8cf013c02885aea8cb07443c7876ca83b18e4a0e5463a18a11eaa30c419087d06b60d681e4a8bf18e42dc86d30b41517601a803909d9516e3f887d5077951662dc86d30dc91e760e6879ca8631624a1841b5854a06d2a2bc6c30c3e5054435466187721b0c2c384190c3e25d43f5881b10d6198421d51b18d9646c2a2ac6270b25514e95191e2a8a31624321881aa1cf3e3c16c433582d251148738334a89f190c41b48618d722182a26c5410bee0cd2a02c6b92809467e266919ea89717dc19b544987724a22a23c1e305e551160b49418a7e7493c9f985dc9f073e0c0c18f14a887202c26292eea8831fc49a348618daa2182a1fc84f0cd5) (ReplayFast.packedGroup 6 0x421c58342318d961e2457382310b861704a8084b50c621a7c34e864f2766389c145915520525024a4845c38462540432280110b86188c2c386cb0d6653a456d841b150241745274789987a00442e18789166d47ee2a5857a8f131e248fd82310022170c31187eb077225d48d691af0d6645aa8fdc6cb146546be2fb954ea30b03c491c516b86c24fba8a9c3df2a0a45dc8fd81352171450e2af8aaaa1cf0ee4a4350c5a2fa21cc3fc88750fd6133c1dc93af0ad2139a843d0c1046141a62f086829cef133c1dc84ec9a370ee4a3e4cc58772514c8d647858f0a1eda118c2310d962b6a626d35d22d64d1a5d3c5b315f11e263658a9684632d6436582310aa62b9a118c6cb0f1208c436594e9150114fe32a86cb0d424aec1ef852322b908c661e80110ace2d6436582ad0d6645f42ae853f152e08c457f453f802245f443684c5101621d441a8ba686730dbca8490970d2614fc19c4ba7899e2e9c5ac80110d9605a41ac944d0e5e0db4a6881cd15fe2b3485391a515f130f63658abc974f2d642af85c096b32e9c5ac86cb10d22aaa5d3c6cb15b61b2c2e18b59174e0dfc5274ba78d9600443118b43042628ca3c4c6cd1609170e36686cb160917063658aaa846321cc3fc88750fd625d426786230e060ee433091ad10d6478c27684e70346170c2e08231028e07043c4851e96b31b2c5834b5590d6201438a4b438e06161ca388b3790ea45f2504d46f0ccd0046365801115e11ece439880910ea20d436986b30d461684a1786e480232adc504801110da409c3d986d10c8e425c1b794e914f528265048a488023331435980110f662cdc89a8b58966f455c2af855d211246848d78b4316aa4b5459b4b29870214d4165867494130044409c30d06f619d23d9caf50ca600423c1c61d24fd1a6ea0c908722ad19d635194468b77476c86285dc865f19d430b432d8c8e08741b78359141252fa195c049008e5252008c01106ea439c008c45d002233141968d1b187a1b44323836f0656425a196ca7b065a117457a432d802233141b7832b216902b61b1834480230044056845d175902b61bf8af5002329241bd8a49198a0044056919b0d6630f4389862b165102b666280ad065721fc3a194be815b42d4576401195da292400884dd015a466c66287030d6653440e68cc914f62bbca808a910c52455c20b8a2d10da085ca2740ad954a292400880ad09b9070e0e694d0815b2b5432086d1198a1acc35180ad0446450c1a5834d02ca1c5c8c2886d1062202ca0c8ce9082a2a4434f869d27660caa056ca7b0da2331426786410b121c0c35981c310ea21cc43680ad106a46ec405832f283233a420a8a9106571974252906915dd070e267870321121c5c2f4832b065a1a6c4098ce8815b133c381887310da46ec405832f28325404548401194922e9c5768af50d66331428a92bf15de1acc662851506f653440e68ba90b620c348cd86410da6194414380110ab231348ab887510ee20d43a385a50ae20f1c243867f0c0211ec5524011850e1acc6628515175216f42dd86410da60ab434f869d032a0e6c1a682d3238621d443988351012169437381490ab2155c18187b10f661edc3eb878300060f3406880db01c2004405681c31ced31363288515175216c432086d30ab229ec1ac91c310ea21dc41a87470b4a15c41e384870cfe1804318847b18992ea6369915310812e9e5d4837f174d4afe369861d0b724b1a5d4ccc50d661a8c186837d21820bcc0e68cc906fe2ea2664c61d28be4afc8444cc58d9a2bca661ca5104ea28d25c8c63d0c7e2e4265eccbd199216d46614cbf998a32faaa7c2310881553629291bca24b025c892554b88f6552620283e4aa8f17ec399535b88224d6a07dc74322f902ae05580faaa8b0f6423e40bb810a02eaaa1c6c90e45550637984ff0d6154fe7ee8f0b09ca3f52a9ec4190c5a029c21f83f523c504860ab8120aa7721ac1dc9452a0b3029c3169058aa7302cc9928229069154de0128077024954d69f69533900a45f2a98c3f707f64ebaa30c16928c215b40c755218c625482a97c419103535d63138d74a17b1c3c85e54bf8d7e52faa10c18328414fde11393f6a6e303649b840bf81b202fa098c069026146b636191aca92b1b5ca4a54918c625242435c6c310d54fae15293eaa393189c8e4526580964992a96c62f236d453e35b914ea66700dc999552b80f217924cbc627239206fc4cb55298c6219f29d3c3b92186095424385b1274e4a8c43544898c4a1222a93c35106aa2c82a92ca8d15aa419c514529395864a4c56b5523896a11842329259084e4db49665521896a1a022fac80f102a215487085f5066d4e2e318867b27161a02a8fc34f16e954761399426aa371b3489555198b16192ca04867ea49b18cc92655178d9a0da439355158092011427d5513899e133466d5149a29245f2244c3b909111d263a49034a29316d48a4524d86d24932a43c417290d122624493a6aa231efc19b5149a2922672a87cafb0b722c0224ac41b0929543631d8666aa17472c56351a98c9e46a2980c14126010cce0b48332aa131c24323821d10351e263e78788892b1c2410b86211035124624884950ea14ae635b92b8a4c7083c9314b1f86aa0d4458f5501896a5402828c0a70c5a4142a83c62f1a91505e0b49416aa0b0f7c28647358c9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c8a440a381f6028c0468339002245f443a897510d62a6a051c33915be028c42682d481471b34051833904620044108855109ba2c243118b432a02294a16ac339155d028e19c869f0d3a4ecc0518aae85a71b4c96240a3802203ec19c80a30d462b7c8be841b10da202c6748165069251b45424281a10e1374311927f10ea21cc4ba87f910124fb44ce86ed036e1a4417e942d09d5063e31195330b25028e366833916120d3434f869d276618c40468339046200443598f4710ea21cc41a880911ba063c30b86370c962bf4369859f0dc60f1c2878aaf0d421414051418f8d6600441188339011a188c1a68f4710ea25d42c9818f096a1a7c34e93b30b8a15c443988090dc61b948b584e50a32143c22584270ace0edc9f68037106a0b5416982cb0cbe1a8c35092e70a0e14140268281078e2bf41f185a30b3e01ec20380470c86442c7528e591e5a034c29045c58d66004404686310c460d347a3887512ea164c1d9818f096a159c34f869d2766197c708845b0022188c04686b3069a3d1c43a89750b260ecc232923510e6202416a8431046215c43118593076e4fb401b86e30dca1464272916b1e563a8c02180d921f515c63048231011a00441a68f4710e62024430886d10160b5416982cb06721a8c34886d315fa519c2b88415191a325c9f5854121560594a3f45718c12519c35180a305034fac855947f021605bc19e91ea831f023411886b300220d347a388731012421c37684dd0ff2267434884eb028a1b4c311887512ea164c1db869f0d3a4ecc19c818f0d3a18c434f864b0c2e10a40088231069a3d1c43a8975011a1acc43988090dda45ac311859307664fb401b88770e8e1b2c36682ad0a921714140846524e60c0c83887b901a24d143a680431da10a0634e86310d3e185c01b865f090e492c23a857100a63a7c7f082350501171688e84650cf240920c7cca50aa234020b3d09310d5023611880110b7e0ce40b386b301f6023463c8ccb031e340a0b3c011011a1acc118833901f6059c2e29167031e2b022e2c5b518ea331c0c7c6232866455a0b3c011046216d419c8d01011a004407d82310b6a16c419c85870d661c048b3811929d230cc5d08167228e325a0b3c5b123961e2466d411986722b02046c011046216d42df85b10672023408c8af71a0634542a88ca72396153c6734119811a004411885b50b620ce408c8d011a26154439a8ca48233023419c8adf0b62192c2d59029067208c434e8ac109ba154408c8aae811b16c40c7905d046200442df833916e20ce411880110b7e16c40c7924f1766084c19c8231002216fc2d88ccb249e2ecc68180fb0c4602345a1816719cd15967ea85911f51065e99f9070831f004411885b506722bf20b3d1cb194d046631884a72a32524207dc6cd06722c2205cce71030a3952051c46725cd023604682310672004415694e9099a1b54289917d10ea21cc4ba87f9100220248e08861280a4ae40a281190b623114944864b0f6216ac3b383c7025a13ea046c231002203ec43085c70b8a501410e82ad0e06133436a851306721acc8be90bb06b221d4439887705320a5c4ba87f910021ddc27391c128ba54541da814525121ec43db87e30e76431c0b380b9014602340c78421083a065c2b240fb802203ec42f51678672194c54d51078b7e18fc13a909ca14b3e0c7454b598da2441a410c5b50e9d1ece541836f14a11e26289917e86732084118878922ce154c26e855d0abe1b4400886cd0d661a8419c8aad11ae23645288acf28de53a457d8a830b6a0dbc8524339904208c43c491670aa613742ae801122fa21b4813833916b20db43d990b50c8e22344478a4328de292a19cc0110f12133c2af917d10da409c43a84c51016188c2c38a3f0c8e0ce4a748a7096b300443c4916722fa21cc5ac94d10d660ab411886d1099e154c2af887512ea205c40491b30ff213742ae86cd285e213425691fb0a96143c7c78fbb0dc61644273542f95ee14fc565482184621e248b3855309ba15742af80110d961b3415686b30d460dec40994d119be4e440ee882115f623145538ac9026a45f485c887510e6518c4ba8817101246cc57b482186f653440ec81cd27221a8c66f80110f1208c4a618831104227143a1855309ba15742af86cd0d661a84a17850f22fa2ab446b8a99159e1974a0d81330a0a030c1ec8082a2cf08c40089453289a29141bd881315ae16d43209166a8df1a84a37853ea8c71974a8084ad28c647eaa37c4ad22a5514e3c494e9289a0cb453b544d8d9a2b728bfc3b922ae45848bf5107a20e4ae2a17c5b517514d76312932f814e54ea944d16b060546ce31186d10c7616fc8d992890cd2199c95c93ed0dca0edc0f880e50a32126ca6c8302a3675124849c80522ad2cde09594cc8f671b4484990968f131ecc52082310da2191c3c4909706de2cda3c4c789212600423d9c6cd157e466c1bd88130462004455c8a730b6a19043d991b2a2cf1ecc8be50a5a14a42d41e388810a0a20248b352d59566157455852bb8c9e11ea900c36f250945ae2e381f327d9455607280df04794246997876ea10f145426e505d8c964b3261ec3db08f52d6640490910462004435194c3285e451259bd4e914e51e263668abe846308c45ac86cb0b87154c56d45118a2248022e0d13522d621d2118c6cb0462) (ReplayFast.packedGroup 6 0xefe22783be9417371c2c88de092f716c485586050bfa19f44bd8d1d1406398c2d88c03215525ee73185b12156162c5058f2d12f6348c601d18325e525ee7318f2d1a3e16d485586ad0b16163c34f8289050e0714857916d05e60dd41c48c4705b60d5c4bd8c02a307096c0aa91090c0a17f4876840f0cf5460630285fd0cf9282e50585b5142945b65b985b516d9451681e9281165d398e7318f2d8b6217f485586050cf9398e17e8d1f2156162c1399145061a0e4c6018f2d1cc62d9c1ae8e0a9cc745b42da8a7d1cc62db28b6cb73188e398e1ae8e62998f331c2da8ccca28b16c48b64d1f8d3e16c468f858b1a4a16d487a8d2884b71ab42c5858f05ea096c91950ab8d3e2c0c85585b121ea45128b5d3ff1a3d42ae71f9181055a45ac58186ad22ce4bac85582f306f6460c8e6d05b1ad146ce8bc8b75234b0d3c6e65183869a294c57a8f75146d42ae8b590aaa3034604536916b22ce1ab42c7869f0502301416f51818d3e43d4a79517f84ea2ed28bccd1f037e2dd28b6c69f21e945ae5818319228a53ca8b3c6ad05ea48cc1bd9150a2bb37646f882351a8d45666ec8dfb057235f28a8c203215d45262c5914780f601e42ef51458b1645142df85b31a4545162c593fb1a3944be3328df0a1f7163c9e84e6385221b1410b81bf2202398c15e50f18c1a17f42c6840908c20f0a86dc6fb082621c2866c10b263542ee074826ca157162c34f85db04061bec853c4130bbd383e6ac8e0f049637ba849c37b074541769a29037881e131a80bcd0315cd3dd610994ec9e5b0c5418c85fd0c1e181481f83930cfa1a0478ac41106713b46604811d1999300e6048bfd0b6a300a753c52523b93a96605811d199d39c6301860b0cf934566658ccd0b7e3302689c6512209340e26e8cb89a033c8c785824b1d4d339e20790f099cb13745734cdb9f3a15b480f4ca79f3a408c2b7901e994b04740df8efe992f17ec9e44c8d9a8e35f40c18dc298eb00f401d803f1dfe39f40c18f74986301c4037803d007e01d44ab90f3208a27224dac4dd13692ece1fc912e975f0a9c3584ba18bae17640414b9b8d421e1a5c8c4c30ae6436a5a1c4a508f92ca676784732029283e35a92be93af196421284849357193c028804b084a433248cc405081e11ea46ec5cd0b5521be08e8e529027029c3f1c11d1cb51e1e02680510a191d1e565856115511c0608d85448dab01449bd46cd95b6154c58340ad853a02b2365c355014e45e42f8433385220cca2f8c355230117ae08591f282a7054c8eb45e986ae085c1b785c78c8e0b2a2e2c5eb22b116be1b291cc8b471094a3b457187723c5229fc61f0c7e09d4a1f942689470a4408e8499a6060cda225c27304cd110e267916c887b0d440b49182883b161ca5e43b790de0cda1dac4430bd210f219cc58b0bc10b568ab880523590b2e48c82cb0d1a40da165d0970d0e2462161c61d0e290a0610481c484630aa4113834a845b1b041ad9135023a21cc3d482c2834b4f940e441a38d8e04741604167824e4bfc9024119812200c2057c37b04d24464099831705f1028e09a82fa811b001401f803d05bd0016002837d0e6e0016002811880231c24618400586721b34584801122fa028c19c8b0304620014349869108960b540088623011a1acc43a89750b260edc9f6803710e6202443087f901460ce436580af0c6e18f40da81a309ba421c14086ed034a0d34165916b045a2bf40b383df239616bc10185e50946104c80e901709324de2116c63d0be2004431183390d662e446528b290cea306c1b692ee834718f419c8167155e469457e416786722b42057c23110ea205c04680110c4602bc334866701ca25d49f681f1000a1a443598593076e00dc439880910da1fe438183390b0e0ab40da88df0e9a1e1c0b3883708360ce456f416783e208b40d181c0815f08c4002869108960234439880910c21fe443a881712ea028c19c8011055a1acc0da80af141a275c4d581a50a7e421a057c6230cd2199c07293ed03e2164c1db803702ce15143f8849b0a2a02bc37641b58a3251d437641a586721b2c0248a0d13ae26ac1ef91cb0caa45448ae40af8c4619a433380e527da07c42d18592800b112c16a80110c460234359887512ea164c1da83b727da00dc11888731012218440b886d02ce1c0c19c8587055a1b8c372899d210e1464270916b217606942b881b5213a199c0728005083a126c05787f113ae1512002c6230cce45ac00285a3a6fe1edc94440af893602bc3f891a5141a151220ec6e30a321c0c46f866701ca00dca7e874d0e761e1c20e81c1045a20da057c49b135602ba2b8c0a30ae106d6051887512ea004404686b3089608c443988090dc6421c28782d527da06dc43085710c7e028c19c81b519ca204c5cd41b58c7e18f431b8339155e0ce4350853f084a12945078a0b175e11ec2408507036a0f6c06294d68ae30ce4581444b81460ce422586391605112e3598011046221cc404808d10ea25d431186d30b261b8c28c83b7102e028c19c844b0cce2c0a225c2310da6023443a88350b4221cc40486b3002225d48a2916b27da0ce4156933301ca427458142d58022188c04686b310ea25d42c983b727da21cc4048817106a059c051833904620ab463c916718ea1b4c31c90a7228a1b8c334866703d21464072933281f7)) (q (ReplayFast.packedGroup 6 0xefc05b8dbf0b6f163498a40b79b1e010c05b86050c1a163434f8d330066300c06981810bfe36fc6da8dbd1c0240a45c38f931b7611fc6dc83c326da36cc37e846d086237040a686e10b6d0efe6418e1b0b1a0efc64285ff1c0240a47108e2b26da387c8788e0b0302351a878c69f170e0e5c37d902da5e62bfc719ce3f225e38ba715ce1b016e32148148e211c661834700860508fe38ac70d8e010bfe43c40be8d43205a3502878ce1b1c0217fc6b88d73205b11b459f4e33a05217fc35585049c5734fc0be8d6e9c43386c6428e011b3e02dc6ce846d1c424b9259fc4f30ad22cfa710cd9d0c1a386c700860508fe17fc6d086ab00f601fc710850509e62cfa710c567033d387e30285fd0cf50efe05b8e1b0c0a18342c583bf1c3e120483f4e1f9906386c1df90f10b1a17fc98a8da31c3e10c48d24e1f9c56387c710910f205a4dc2715ce2b267a1d8c3f293711c65443e06c9222a1e30efc717858b08ce41fc2368c8b08ae388a645c58d07850efe2c68409077d320e05b8e1b0c0a18342c591f3190602449bb848120fe46cc64181190d56162c70d86050c1a02dc0489377090241fc2868c8b0b16386c83f85ff1b05381e71184f91b0d322e302860d016e120454f4c839c36320c642d0f125c9320e05b8e1b0c0a18342c58e01090241fc8d98e1b0bfe162c83f86ab0a0a321c6c18e0119062cfa0c7c6bd031d320e71785691c6d2cfe70d8e010bfe320c7038c8b190a0d8459f4d83a21e13cc27a8d82a21f388427c8d84990f05448eb4c858c0a17f42c58c85190e322c31186bd0e2a21d44ba85930b6216cc2da867b221e2bfa8f9c0b71c36181430686ab0b1647cc2408dbb20fe11c46dc85ff1b7a4c4428284f30b06320a8c4c58d0122115c8c49366823301340858118a3e738046df51dd88124b928e6c0f71947057c0cf4c9f81de067a2dbc58b1946327c2d985b70939471e08292e500fe048a8d9c47108e6387a8d2c58d0786386a8d1c6ab230701340288508a303012c8d1430783da0c1a8bccb870e49342e2c58d0aa2cf040c8515151a65241c25bfc13f16fe0c243c787b6a213114c9e950db81de41c485dc02524d142ae074819ea137146c843851e9e5b463c302860f215e3cb41bd90ba9e5b1ab40cf8151273504662c7858d0076046212ec1ff04ba42ba3c2c14526590706183878503813786047911c96ff07b40e842558c0a17f46f0825522a219f212acb7f0bfa095486182031e292dfe14386050c1e1ab42fe869f0632430c1bd82f504da0e8c84280ed16fe4c240cf4e638b6a16cc57f4e358096013c1384e138cd2426c1614e0f8b161a7c86d86f899a33344624951f1815381e2c6869f22560f0a6d7cdaf1b71380e70183ff07fa38a2701d2191c6938062c6925c9b5f36bc2ce8dc09a23344471f4dd38c461af49cb917c9a3f384c2c88dd29a2337a42ce8e2499c74d2c0914b87859248ea5aace3f1c3616446ec421b8d862d520ddc69f2156086c8688d110376083c18c8f1519c506ee855821b0d3e434468885fd0e4618148b38d1f0d022e1c78a91bd210a498470081bb20d60e8a700d0ab043654b45364b87a156086ca96869f21a23444356820305e629b40ddd0ab04361a7c868838b2a5a34448b3905b0b1e07240dd8a3715ea0dec1b690ab04361a7c8688d110b620d342c7952d0392183c95a86271bbe06fc8e48b871ac620b410981831bff1e6c11f4d118c0a17f433e8d111a3d377e8e494d3252d373e0788dcda69241c2489c90f12262e826aac41312f5300e6018c8f830605e46af4b67841e3c524bdc20d0671086e5b3897b041e42ac32f86050c1e17f42c58319061a178478a8e0f043601ec20384131b9e338c81f8c8f19a237347008e031bfe0124861868122a20e646ef8db503d2489c233846d019a3552671c6050bfa0e4c3404c8f96ce0c34605821b0c1e40fc731497b96ce25ec8558c8f1e5a0c346888ce31c0d3cb65b3897b2156183c1868d111c0e40fc6684c8f96ce42ac6478d118c0a17f41c9867c991f2d9c4bd860f0d5a381c796821b1bae323c688834919a245e46054cd199a20d741ab8bc4991f25ec5b3821b1bae381c3078d4504722dd4590903f191d3cb61868b6699c7086c6718c0a9c1f162c107840d0bc12d563118b549bfb4ba46be4c039bfa35825bfd10916fd2d9e8558b671c1e300a731d1b31891383e3568de107220bca601cb67180642ac30286ad0bfa1a7c707838b0cfa0b6c8b3905b1ad229b2707cb67221242ac5bfc6ad05ea0bcc0a886050bfa162c340867d082203dc101927b0bc12d9e8558b671a3e2dfc15692db06d5347e35683891bc20bca5bfcb67180642ac356869f16fe0b7c99083891a3e46025bfcb67221225ec85586050c1e1ab44ab836b06ea428417a82f30216428c04b8de104da2dfc85782031c1d37862c5858f1bc1344e1438d129bc30a2414381e49b8f0dec14383a296cf300c356869f05b62d9c12d8dc7239a2c826e3c6ad21562d9c1438289215e0bcc1b6860f207e300c6e3869f18061ab416d8c0b178a0d5c7054b678c1e40fc34f8c030d5a0b6c1cd836d06f62d9c5368dc79b8e31248bc91a49b8f40f41ae886d1b9a13140df929718812d9e5b38b7516422c4c5978623238d347e6029166980742ac30285fd0b1e43ec140867c92f71a7c2d890f512f5) (ReplayFast.packedGroup 6 0xf401d8812900b40f4402902e9a8b18b48674d43839a376a6a0c369166d34fe053811d1cad34e6038806f00e601d40464d37808a44c269ac03b00823a848078439204134be0df953490974354151881f1095073e0e7902e99b3161c66c4d2b837e4ada68fc61d0e3130c67b882bb1ef925e64e494791406255c3638073186227a467e836512f133f61ad816925f5322e01e803b007e395c11a8efa98030ee40538e8097f3394c77581791dbd276611c88e6933b1b4c2dc899c80af015c861499f8b0e20dc3c99100918b23144ec8559133d282e361911693430f8c2864935926a157c49f498d8c4a06fc95448cfa49e078c37a82f8918b154c2af89a0917747241a7898c91730ee481748aba0ce243a046c8cf06fe22ec041934b269222cc45588e10aa6157c45c889d011a2fe444b408d9146207c46286d70b12235c38384cf14163004464861d211221cc42a828f052202344484c01aa020a1c256868323f614942f048cf86fe22ec04188b3115623842a9855f1172227445d808326964d245fc88b3103e1c1c1bf88e11146231444b88bf099e282c2c486d717fe224414887571046448caa6889b138a233a5ffc29b011b0c3404647c58f8a4a5a5fcc16d21a92cde002829b295d282e35c86c7119e1e7c44848bb86fe22ec47048c1809e012c30a860904e122ee45d889f0abe22da45dc051009e012c026847d0cba4ef4881827104e60db44e888b70aa622ec25693c71196234c94288c093a322bc2ae88b691572384459855d115523f61d380630fc249041e645a98406101c2d485de8f4b00cc02192fc8bff19941fe87a4820f482400281068b3b50c459b82f4845f08bc41b426188e611c4802425d868605ba0ebcd691bfa2f5c02ec55d17a9016e01d858f0b1a460202cc5ff21f6016406d85ff01aa34ac12e8d371a6a02dc98b86fd1a8a164402d8d3f0b3a162c57640598bfe01646f08bf880b3035402c8d5a80b711e402d405980b24eec02581190076023c85180fd03ae01746c341d78bfe023c86b4059811e17fc02c90d680b7162c2c6939e80b3016401d808f0bfe1bf402d8d891b4a36cc0bb8d7880b7163c2ff93d1011e119c23c825d00b6034405b83b30c0a098439c81bb018e090447e8a0b1a3e4cec2ce81d691fb2b542a98ae110e312948f8426184c2031a37ec41110e101662ff808f009600ec851858f27a203f498e805882570e9c1e640598bfe097402c805b01a237546f281a100ba032c120946502590176095805900ba02dc23384791c0e388c09783a70eda1f6c1e645ff81c237c21e1c1e703f207d44e843bf87e6431a05bce1b0bfe386c2c6936d1c3638ec2c69315077e16dc1e183bf016e07d437e81e703f2274402d82eb11f927462c781c51b9123f62c5858f03ca090412e88fd1ac634d46c08d510176411c63b48fd8b1e07122dbc1e70b1e071447e40b787860efc0f386fd1c76163c6bc81c500b602dc70d88fd17fe375c12081f105d637bc6c4825d18ee35643b681770ec2369405d91891a890f0e1df86fd1c3638ec05b858d262a056491f8c01059a07d469a81791b210efe37e8e1b1c76380470180b70b1a0efc71483c3262a05646a1923f1b4248bc6028d8487870efc70d8e3b0b1a35cc1e184571bee350a1dfc3bf1c3616342db83c31c3638ec70080b70ade115c0c18d408b6f02dc1df856f0dfa386c71d8e010b1a4c3c98a81591b3e05e46a043bf9c3616341df8e1b1c76380405b8cfd1c76386c7008e030dfa27446fa8d39191602dc0a582fd1b2a16dc6978d4700c61f940bc8d5f1ade507c6ce4d5f9c02357c0ac923f1b51357e2338d711abe128423686651a9644a46b245b78b6e386a6cace3b1c3616346fb93151a8d34e664580b702960bf470d8e010b1a4b941e1807f08ae4c5c69780630fca126c6a081790306367a697c035006e00cc6de8d2c9917322c17592f699fb03445fc9317011e4d9a4e8c9d11803378c6a249d19c3616dc71d46fd9c3638ec2c68df91b2a1bf498a8d448dfb386c71d8df91b2a1a7c37e80b718023804701858d078640a421884571a7e350c6a08d3900921b842b780e313a23014696803519f9274669f80491a861aac2848d2f09ee27444034df98b1e079c6fc81fb03ea07146e54df99bf207dc0f98def21f6375a70fcc0504b536566ca8de3816e386c0c181791af2471c6d24d95816e386c6f1818302f2359c8e38d949bc7378c05b869f0dfa300470d8e3b1c02380c6fb8e1f1ae64b9403f923f02f2368270fc0b701b600cc70d86e102f240a4700858d25ca0f0c03f84311b3e33f402492f7180a35ba67ec58b00c6201c3f284a10936387c2ad8cfc9c3f16cc2ad8cf69b3f35c491f8d9e9bef060c05b4de3816e386c71d8e011bc6060c9874df5a052386a6f1c0b71c3638ec70092e500fe48fc0bc8df49b83083c8644dbd9a6a0b3469c4da39b4605ec7024db3809a459a6abc6c5105134461fd849b21f2146a645c049008e378a600c14b029237da5ffc1e7215e23f25fcc0e31aad2cfe2c58bf91802398c2df8bfe877f10c41e140b7816e386c64583bf0bfe181430686ab2052141423d8e251c5e38dc2358b3e877f356c93983be9803162c6008bf89a17342c5734c8ba3ba386a642c4670ab2527a641cd11139d21c62c5867910e10efe30685fd08c2322a05bce1b1906))) (q (q (ReplayFast.packedGroup 6 0xec0398075049a546ca9685e5051a092427183b90b7e23bc13a83691e123a0c0c48fcc849301bc1268d3900e654b414680750bca34e403780150032010403988690196194c0f2885d1f8a3f4c1248ec4886b186c2df932e849b118c86083b90c4a10c469c806f007a00ec00a8019008201cc03a85e510d2032c261865303ca21744358f251c323a4c76290091f8a208c6af894d086a09349ce485d8b7e16d450344638e66226c30485fb007601042a184628bf31c1c2fc481380ca19f4326890e8e9318bc340456580ca26641dc89c889c726fc1dc899085670d540df8749252d09462a18e1080cb0acc5ff806504a2204c32384e30aca222442e89071216186c36488b3118a0d94475836f043a10dc39892310db21b5c422841511f2241487a954d0b6223fca868559090e45dc47948c58d9201043928ff70c6623bc1dc88f6916722cc159885d1216204c1288bff0aca222415a88d6916700f401d803f1dfe39f445981891f6522ce032881304a22ffc2b2892911112176409825117fe1594444806509c606fc42e89349113253c13a88e68acb204c128806517fe0acc271806f1a7201cc146870b0076005400c803f008201d4444895311ce1b247d48e850aca08e47f18fcf0bbe0d94459822b126618cc89590791189222603782511a7201cc14682b3007a00fc444890b1f523c2c15c83191f912226409825117fe138c0378d3900e60a3401f8cf089c701bc69c8073051a00f401d803f13f2240c4a482751f523c2c742896f05723f3c7e4839503063dea159c88900ca138c1b2807304a201d436e85e50da22ffc40986471a7201bc01f828d1192256c481894905660d6c7d142b389c60194409864717fe1b44039825100ea1b742f28365111201bc69c828d1192256c4a486bb120600f4020896f1e0a37b41598fca92df00f401d82390576393a4adc03b007e1adc30d85bf1f4e4ab47418fcd056a2762464c2511191222612888c9102609d444444e380e6094403a86dd0bca1b445ff8813007a00fc4ad84e304ea240c47588e70d6e16fc1b78437244a0ad415b8efc92b71b44128881312de253c486c351086d138e5ff8251102634e40378073051a138c481920111d5138e039825100ea1b742f2881309c625b44a4836f19b9138e01f85bf250a3e9c1b781bf125d019603284e304a234e4037803f00e60a347d448d78632235a032c06504a22844486881289c701941288a111026138c486c275121925560be8f5489c7019401e803b12b63c2c742890d04723f3c5ff895505723f2427189c692b7094469c806f00e60a3241dc2bb05723a1a3f1c00520950946032803d007620ec128895b17fe25544cf82350fc6271a4cfc95b00ca2ffc4aa803d007e3bfc08e89c692b7094441d8813007a00eca96885d12b608d47478e5b06ca22440df82b912da3a241b783871d21256e41d825110ba54b4409803f1f660d9449a892f18ea0dbc1c58fb4926b00fc7d9892986ca00fc01e8eff102631d41c58fb506de04744b0485d807600fc1194251907609441ad885c91af00f401f8faf05763c4a42ec251069a2cdc448425180ca094446b44e3807a04741c98f0a886f0a44916425197fe20ec038803d007e010403a8251113a43447048fb31e363fdc35982b3037e24e41dc84e512663ff484f853a85671c144a489ff13720ae415986d109ca138c42e42519026191c41d821317fe0d9421b894912da0dbc94b82910f8248b43d086d10dae09444ff8d4313e510de38288130c8e20ec1098bff06ca00ec01f80410c4e24d449488b3037e267c73e84371f6d22ce40982130c8e24bc4599426926b34e400c801510761c14409864704262ffc317836504561c2c01d8041292224d4313803b007e01040df899f1f52376420a92dd08bd24a640982130c8e24cc4ad910111670dbc39887929077019441d88eb121a005c00a816d23cd20ee41d881311662cdc473890b11bb0a443688351245922ce41d8065121a2276317888d8d921c9241dc065121a54b4317834d1026191c473836511d60dbc10e8291107648b43e086d10dae1e844858dd11209204e4098d3900ca24a41b48b37102734e448e8d39122a34e44718d391ae6248a032cd39111a204c6c28065111222449f188be912f0d4c16a48139a722234032861d112e0d6416a45c7823a470216ac36f05a9170632588dc85ab08742e342cb86ae0b2a032c8a30e2200f401f88c9113a0194318879f05aa262c6c08ca512650b5644e879f008200f418c85c111ce240c16a83b91e4e0ae47f445c1913a1e7c2e08813129117068ab88750fd61c4403286190d7e0b541dc91af0b8122765ff88b3113a1b444a989a5132a242c40289fe934b00ec0209491134a157c4f148b38076010443f874322ae361ca4888b29b0f2ffc499903d11dd22ce43f874317fe1afc01d80410c62470c1a68fa1207e185422f84b5234233942ac88f2913b00ec0208d871136524444e855f1165361e69c8d87294a22326c3d15710ea1e5c5ff8d3900de00f401d80151b0e2244063811d06be222410980a7284e092c7204d879a7222326c2c03d007e00141b1904a9b0318c44774d7986321bfa4a6c11d129920161dc88049ae700f401f8ca49ad3205ca864c9b8d8e189c64d4d63800a0c7c37c4d5f823a253a6acc63b0cd1354631795429027) (ReplayFast.packedGroup 6 0xace10b82b2924b07b45bf49238d6a441a490c6271aad247635381069177085c45d491b8e5a321248ac151033d244e35c919e921f1b0c73b490b8c4a54ea483c6251989241635a8cc891671b1c45948ab869e22aa095c3ed0255212e1c0884a920707a49c048ff8a86432a05dc0d301750b6e00282da85c3001417042dd800a0b72367c0050d9d23e636193a691ef1b0c9f748f3800a453a477c709185123ae14d931e91cf0da494848e3813e05b246bc6312a452326318946a918b1c1c84648bf8d8a265a459c291280522ae36292fa91471b049ed489b8e0e260a448c70728e11986383866091131adc945488597f602da42ec015082608348864829827603fc27c84ef193900fe2b4803e902730247688b7329c234723cfc6c724051e4e364806900a2013403686a119c11ce62fd860108fd1966252911f08fa039c92c45e58e6a129c212864f0b1a162c05b936b076611fc939949081d7005439a8e27041a129c3278425210611ec9d680eb080e41d434f86ab067214ac842850685db0bb435842df82b64952066c00505bd03262e88d06813311d406680c9098e130404c86512761173e2338c85293e154456f4565802a4d6a28ace891d421b8474e44ef8ec21f6c05e800b07990c6e18d82f289d318b40b482172119138e17c91b505e9137e35a86bf1965122e35a86c121610f2e2b08ac285cb00d40198e4a820f056c08342618c42084c13a823a82e733040df86c50c4e0a4410b834f02e6472441482519046093641684c50f360cdc0be823e82e705cc6608627199e0ca48a28249869e085c14881bf0d8a189c43a887310da1e5c3d484c5047e0b040be833682e716c41a78217052233040df86c5055a06ec38581731a2a331c317864b0cfa09cc144910103961e543c987a9098a5024160833702fa39f20b9c5b102e31b2487a40cb9e36060c7474075828204fc7f54073806e47a2038c141025d01be364916880cb13bc34584e8808300540418171041a1be201fc14709ea426c4018832807b1afc89b8ce88077173c33d401597fe00541be87370029006630a845e802f09d49f3401580ca224400b8a131392005450b861d00e201bc01e803f00e601d400c90f313d251e426791630b223bfa00cc01500ca285c3608d39125618fc00c909c80371b04845401980ca34e44958275121d005e860806500e201bc039807511c1005600b803d007e0064442806f002e006444e8d3900e60a3400a891511ce22241284019802a006c038803d00ea00646a0894512a614ec0b989388033005c59b8019002a006c038803b00ea25144a9853b127214540c48e9c8033005c59b801700823fdc01f8fb3002a092403980751292164486085e52001005600b82491a7201bc00a8019007e01040398075049a09847d98ff721820df42f290e51fe61ce480081e50cb216447e180cb1246093c75f426184c200ec01f82bb031239f2130c24d002e092401e803b007e010403980751e4e3bfc72d8f1b047243042f28f370b22240a126c24d0491094600b803b007e3f3c74282391f51005e1b48249002e09361be82490d9201cc03a871b21ca177c87a4017803601c403a853b0492462c01e803f002e25b44b4896112e624bc77c88ea802f005c49f8017003601c403a853b13c6006c4da803d114604740b9c5151e61005e124918b007a00ec00b8015007e05a40b9824d1ea23b9473582b903063d641ca8f4a849b006c03880750a76254c4a289390a2a3daa124c24d00ca0922126c065049a285400d8a0300de01cc03a952d252a17942648a13133216fc69a424d80ca1e7c124c979121d006e38580651a72005400d8249274622fc2c3824d0c5e09440dd892b133215944f486250e0e0b9441c89a9085e19241308487290e084410992dd10250986968826085cb22fc12493a300ca09444cc8625049a27a4451807100de16c4a9d80a7122509860328d3900de005400d804100ea032c4d483e304c23b0c2358ec084a34304126c8bf04924e8c032806f003601cc03a824d139225fc4df88690ca6266c26189bb07c6177c24585b31d4e404c1e589ac849b22fc12493a300ca34e4037807304a224ac4cc8a13121e0a3413a824c84a3092400b801b00e601d432985df1d4e137c4f786c90e161ccc39b860505c90926032807100de01cc03a824921e643041284463800a4a6a128c24900ca01cc038806f00ea43cc128898b0bca27e44ff8d39124600ec14689030ca609d405389f30b723a0a128c24913f201cc0378d39124600f42a1951b137225241468903023a09d478342499a7201bc01e807300ea092449382510bca118c48d85432a36247448a828d11c604746458f0688c734e41288925124224742df861b007a0104a07953b077205f479242519a720194860892a849301941248a152182092457f89c300e601d42f28d3900de00fc020828d121609d412689950a863f7c7e885911f49093601d8041180109260328249049a118c12889c888c7427ca8d89bf069a24e42df8f7511ed0946124897f049223dc312918b049a09242c38213137e26c44b0863f06aa17e2126c24900ca43044e4424980ca0924126952d04a2255c4558998849b019401e803b008201cc03a85e5142616fc12685651e4a3a4ca3c818906d23fd2126c065007a4a542a194791e65092669c806f007a)) (q (ReplayFast.packedGroup 6 0x30ec5b1821705220d3c31381bf23920944490443b8b664722049d4e92316024c53642bd86ca151ca6a409386ca24b40494227920e0e72049d18b126e024c67d8cb5023a0ab41b292b506ea089c5a994e28477133c20c83b9235a204c41585690fda10ea049c93723160d94049868b0d2a1a6426a84cf198206fc65792b506ea479c151853504222e5c11d87ab246e0d6c09a91bf057908ee31389751122472463f85b12396331a049d18b0dd233043748937037e024c49b8627037e161c8c58365256a479c29a821102ca16bc5cb835b1286251c4088797112208eca518c7e928f150420d884d18fd250e6658d151ee916be2a385ae81270ab48c5836511ca315495a837506b6029c1138093039239e2409c3b9222246b2374c93706ca462c1ba91e7256a089c15681c902ca250c57a90170e0e2d4c40990870ce6189c0df85870d8e1b4c2da8d750dd2208c41587570ffa37aa4a1c2ad23160d944728b53208a31bc1ad811d014e477a49ec7270e521a8c8f6453f842614fa49bd18b146d24c61b2892d8d92231e8e78724900718cc74793d31ff51ce61aa8a2c84e3195c111838103c6435442593f9012e09c2353c7390d011a460a0851f100601c2155c34924d61ab41558982815b1b4436b8af9125a231c1ba86a715f61a4405646a785461b244ab92b48d231b5c49686d115f20a8c9c4813515ae059436b86870d22157c353855302da2a9c5498ae3012e0244252941b168640a4936492d8db21b5c56440ad904e0a8c86a8231069602b40f28a65040607fc5768e7115ee2bec51793e3149517fe0fc85fe922f089415345f182d217c2484cbc31656472461f49078d9227bc37d885d073d23ee44e862f11f524065d88b8f21be2e6247fc36506d22f0a47dc5cd1a7a0e4c4f748f58fee1e9c363811d11664a74275465991fe40a432c48e586ca427a46ac14d26611a9e20c92c921d119ce22e85530ce62bf20fec62f0cf506b60fe81ac8ce7235447282410aa606ec2a781e115a110b6823935483c31954a3390b307be472c0f0820311d21a9c26d842d22ee121420880ed0106215c836867291d3472c859820303c20f7c32a946713161414a82813502aa251400a848491cb154c2a78afd11aa294c40f8ad091ab15442a98aae8dd31adc94386e8917b13ac2b5818c910f218c23f47ad84ea50323bac7072a5d1a3605980b5004a474201bc033006e00e401a8efb1c9a115c77a444188821a343ba8363007200cc01b803506320a8c413837505c60bd482d8efb1c9a3bd422b854c8f3305948504499806600d424c47758d1a0d3446a88870eea085c1098967122e0dfc4bb855312c91dd63158033006e1dd438c468d869a0da41b2868d0f320d3401b803912fa23d449b90590c5a1fd44d689b68f3300dc01c879912b224b447486c7117a41623ccc037007200d43cc86c705220b043d687fd00ca225628791bc8f3300cc01b8039006a24c4472894320b2085c3fc903500ca1e643bb87ed032615bc1da468d912a24f449b868d125922560198037006a24043ca8895137a23d44af8621042e05a411f94370321225601b8039006a133c36384ed0ffe1ebc160829111291e56019803711f625944d789df0c42085c363823f117a1e52480c9071202259c34689b2920f00dc01c803511f625944d782910d8e0b043d58975205e276a480c033006a240447a895f042e05a41488498920300e401b8035099e1b1c27687ff0aa21ebc1608291109a2572476c6bf134a458484548c3812205aa45ec037006a267a3bad3e1047d1a36019803502d21a343ba81908e8b18b48f14441888222f22cbc5b121e9110646184410b2e23522ccc36d06320e722cbc0370072374a220c033006e00e422089fd0b2e264c2a1924d213e25441a68365121240bc4b88627105a085c6ff4597888227844fe8033006e241c4e044418b2e276c2cb85990d9216243838441128e54b4473890113ee26dc4b5863909d111064db8419006600e436389a50ff61fdc3f5880b08821864316872506ca51144744599a74626222cbd3a30b2e189431388ec8b2f00cc01b89810b2e23ec48388f48b2f260401b8597069a0da41b28745135e00dc01c90590fea26b42cc868d1259165e4c0889d006e165c4d7874520ce0d5449e88e712c9165e01980370072478c48387e9137a1fd42cb4981a746260447689b1113a263c4be85970d8643ac4d249b1806a0da41b28931124e25622cbc037007216cc2cb49ad806e00e4362859893534a8c81747758eea133c3fc945c8d1b1a343458033006a05a40c894430ee52696267945c933f1fe43d4945d0d320b024cdc033007218a48f14999827e04b49ab9076802b00546734997802a43324cac01517411b5600a86d4932300545d740af802a02ba4c5c01522a51a1600a8684930700548d4497f802a4bb2153c015054d25e600a906e92e70054677496f802a27d24b6c0151c9125a600a92d692c3005490944db802a136a4adc0152231255e00a911292a700545cf494f802a33aa4a6c015221920be00a882e929300548764945802a42e249fc01520e900c600a8030810700540414939802a419249ac70f02dd24ce1ba816a87db0fb447e492f9d1e08d47d9492b802a103c871412d827e04b2494c6c3218923ae00288ea807f0fec01f44438e0e110a493c6c519f9) (ReplayFast.packedGroup 6 0x28b2257c35b014e21bc25748f9834a1b2439285fb0e6646f49a690ad044e05c429288f918a631648228b3491f323e462a8c6f208a2cea47cc55d1515069614081a491e3159c48d48cf8d9242b42b385470e4d231e364872710b742b42a3448989120ee44d444af97ae32c46958c52853f2c7459a8b49053e0ee485244a9895e12a404148438c0217ec0258051090920c636186c717f91646a628ad2853f1f9c5a483b90b21021e1a7808685030c7c36487250bfa1c2c421828110620b72140c29f050227ba421c31f05b220c6083919c8fcf2cd41ad8bc88b330ee4408880f0fd61fe48f18189121d164608e8e55030e3bb2113c6c9044e43d211cc2390b2228b2113c5990d921c942fd836d0022083411385df28ce0cc2113c59906da0044113871a8f8b21246ac471b80f6020414646c59eaa3da43328f6e86570d54195417397c22d3c0b98c268c87190c56f854f15a1190e2ab8553158512362b6856b20390cce30185fb1c69089e00886c9237a0c6487a914b044e0134467424d842e0d3c0df885b2392093449043318632089a158c2e303960a0c134417194420ac404981710662194c60c43318d920a441a79297098a0ccc3298c6e82e30ac40b8848d05220cc2246c09310d23062198ca2100221b241a79297098a0cc46388621228231a2198c2b102e20044198886918f10cc651082b102e221a463785b31bbd0ac6510801105620a441a79297098a0cc463186210d9245046304331a52e13141a7829100221b241988c6b0667189c8a04331a52e13141a782910c42154c8a08c5885630ac4498855318210ac63648c13039f0d944634171951e2a1c51081710ab2004454a9297098a0d3c14886c90c424504637848d0c7a0dfc51e8621252e1f0440b909482e32a1c2ac809314dd004600891bc810f0a446ef92970b621f043df86ff12ea1ea417e81ce802305c4158952d0b6223ec38d86c5010e0ccc0088331126d110e3bb84428663085c287889d069a0cc45e888f7082f282c3e094ac8663105c1988bdb10d64a8c6a24331882e189c10b85870e12190ca28944f20561f0440888230fce20c4198886b10861a645ea941720a614945f4401182e216c4317952d0562241c3628587010e2c5458b8625163221ac47c882300222c2a199c7c506661f0447d871b010e0ac448386c502e216c46ef8a2112ea1c24312886b167a2c345a58417043a5142199c1710b620ac438d80871bbe0ccc51446db9b5a15642ab8a9e8d8b1b2487a862f13ca143c15880870e3622741a685b10bb224b424384b10db6189436289430d8621ac1dc8a0b10464a9434c88f0928754b452d46c58b620ac4043871b113a0d346ef8a250d8a0a44312886b0772208c95288f1898a17dc19846db920e0ac42c380870e121c6c47d86c9126e0a446ef86c511e22ce4041852b16622ccc26686db0eae23d249bc9072a5a295a496d52d0c5e2274483864f296a482438d8681072e0e247c54907909a54b438d808705624e8c0b885b12182527c4838ddf14da246e48d85531541241ea4f8a371236154c5a047c5920e05c2274d337003a4d82220c08100fa14ca158d0c1145a021c38d84410be21f0c3bb87c10fd60ac410b889d069a1b242748d0f225631bc19a8cc089d315446508443109a31ba221c0a70c5a5182220c2b1218233ea158c8fb0e36021c51682b12a5a32ec3e28bd88657085c31685f88563021c51682170e3622741a6952d11f61b24158832b19e654b438d8087145a1f14531432b8aa634245f985890dae0a4422142b1842e44ac1588cf3066a31a2158c7090b121b5c32082b117d613a45e642b1842e0a4494b82b108861f04a838c590f2e5472158c2170e120a4494b84430f8231645518c90810f22741b28a7b113a0d94a96808714a906ae8958bb726ba2ef2043c1710b6222741b280870356472441587fd126e1b0c1a691bd0a1e0474a45892083574304597408782e254b49508937113a0d9447d8a7d0dba11041a6870b237a241c4a18b250c821b5c38286c30b62162436e91c90c4e06fc411882b105a1fcc3fe879b065621040e682b10d32134426988bf124224b48998145042606ac1848837047e1ec4043873a8563143c18c875709d60a3c15882f305ee372c93e494382e224dc8de850f113a0d9436185b1099e282c4a191c910561ff4827494396464e8c2a98b2690f721ac43d8822920f17643178907237924de44e836514e5241e1bd89068e3722741b2834d2a5a18bc47d86c90e160db48de831921ea40cc20985b1120e138c0269085132a25241d180f70e921814840871b026e418c93b828f14e6295450f8c9b14f524b664d8b828e371b2481988fb06da0c6431791bd21ea241c271804d082642144a48995074603dc3a486050b5e16c438d889d069a54b4385892d20ae418c93b828f126e0dbc5248a1b193628e249bca6d146e326c57a492d86da1c6ca96892d17c205cc5a7492d86da1b24819862f237a43d4483892786de2902483c4130632430c4d180f712de057c17c804f1329179608e8926888705a4221951081d703ac2f2930c919f0be446782030bbd228e60287ec90273cd490490228fdb49447c784d48dd30dbc451468b853e07122d7c19d033616bc4ca852d0af21a122d7c19d033625a44ca84bb25b1135614d83130199094668785b10126))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fc48490671056305c3fe93a30f3e30da1eacd7b0ead0f167c48f2102ee3d821dac0a71cf50cd60b48a7e866350d45424325864a154c2ab8b50864b2d7c2a78b56853f3bc477281791cb50a06a148a78849b190c2c88aea81730a44126406580ca02e4aa68ab4817300440328abb00ba0d3414088a701720a7c05384310ace124c29f91bd06322904294852b12b60e8c8ff819f01ee3a6a14fc06514490a060328a25002201741b2806501720a04539836d06d2296c55d8ac105220dfc9fa8a40850301740328365144a29cc02e806506d2296c02e838713de16c41b680b900ca004494b87c1102e0a0494c8aba8503017405c836d05221b241c386fb0a4a01940088cb727ea0dec5c940b98172019454440b981724e8c0328ab50aa62aca13ec4250caa11fa0d5c04d009e0be205cc065017221a456040b9a746019455a80651566154454e406580ba0da4032827d14ae09f405c805d06d20044364862d05021b0c1dc81ab014e0a7c8f18bec835702e40d586c905020ee43618493014e0ed414fc7e90fea165ca2a428184fa01741b48a6284fb02e414f81ab00ca01741b486c9023a09f40538493064a1bec9048280864b029c5c38280856701741b481cb25420c944f7427d8d920174032811d069a09f414880b903222a4214fc05d069a0194008827d052202e4364811d053e0644635429f802202e48338aee84fb04740d58065017201741b4836500221b248de90f524124a8413e9067014e30fc24982819cb64f4c797427d994a30520d5c06500ba0da41b281ab2a9a508c5df41abaa9a06aa113c0a70c42085c20c944502d2204440a87eb0f2e438421f94270cc623ba0d5c05d06d2298403280b900ba0d3436481672956315a0c8c5971241019602e83652746019453c806527462b4c03293a300ba0da41a686c902ce2982045c04f0406020a032c06500ba0da405c83650022299c3108a55042e297c0b781691b4e154c0458a6d0f8221a40c8889114b106461bf8a38811717c41b6873714d90196364805d06d201949048b870df501960d5801115b204740c881ab044e02e402e86c90c42019437b86fb1e6216c417e839511663bc43d5856f1ad1019618c850f00ba0d3405c8191023a06ac113863b0c4235ec148821706ca1b2400887950e0a10c427886dd13de3c4c2d8828109a2134c03287f3098a20dc19b808b0ab2108c3a987b90fa21dac0968ed90a023ca41ea83cd2266017c1844065823a248431d86210ee61e9c3fb884503460194334950d037a08d41fa827d032627742aa42818c760a4438286c711ea1d5c3978730844f01741b28a7683570c6402e834d023a1b240b384cf0d8e02e41b289ef0df616c428784eb0ff625d48e48a7a8323064402e8365150a29dc434855114e1064636480b900ba0d34008816703222b6487a82750b6222ec56a419195be0dfc52240b980ba0d9405c8a1e82e313fc17b40b981720174364834d1452059e14884cf02d2510c47a40b980ba0da450e406fa6be52c41e2405d8d921c9400880b9035601bc0c8805d02e233b467a849306b6029c401405daa9a1b240c8806f035602e402e8281044e1c9430190ad002205c46698cb119ea0d6c05384cd023a059c6169297098a23d20b3d0bf02ce2e7413a943882e31b240c8806f035602e402e8281044e1c9430190ad0566419c60f926b02ce07240b84191945201be498806f14f601bc14f80b9083206ac02e82270d921c9430c801105220d3c10b92970f821f0c3f587970eee029c0b486cb206a54f42219427087e365c24c930b0322050c0de80e508de198c4fd852080df0a7c0d580b9044e0acc14f81ab01720174140801100de419c611406f86b606fc037900125423eca037c6c90e4a17ec85685b100de16cc9048a7d02e23e3c2d6429f853e154c2ae8a2b2a9a289a14fca370d92551c39241ab83560a0450e41ab850206ac4a0833100220a040d58bed053e18ec5eb8beb01721b2487a837b0b622de413a9456853f0a040d586c90e4a17ec3998bf0835724c405c8281044e00440d58bdd1786085c58f8334835702e41408227119e06ac10b829f17b21ce419a429f85021b2439285fb0b0e0a7c19587330c7621ba14fc217099e1b0c1dc86610ff6225427341ab88320a043648bbf17822ee426786c3077206ac6a2806f0fd2143ca4040b9817246f20b8c35b037e53847a692e102ee47fc7b940b980ba0a0436490ad01722f246299209023a1f9c78d40b98d9242b405c829f02e2149449881690aba303a0b8c6c9215a0a04113817114ad0a7e04986c90e4a17ec856873302d2306205cc2810d921c942fd90ad0172024c3998bcf18de2cec60c8173034b047445540b98502089c36490ad017205c42a98bca81730a0436490ad0a4a14bc09480b90aba2ccc628835b023a3b7a02ec2810d921c9430c85fb0e4e42b40b29325237a143ca44934d034a231c2ba85250e660a7c02e8bc9017315745e3405d80ba2c745f58bd70772029c05c8e8a80bb0174257855d17cd12be361904928310a7e0498bf102e62c845fe8bcf2832166468d41a58d921c9c856854711f2069436487250bf61ccc39391bd269a42b4a44932502ca0a0430c85750a4a0a7c25788fb283204742cc857091f74b54437c09302e512be516835b014e394c08e8cad0aba330214fc4af053e) (ReplayFast.packedGroup 6 0xd1a443c42524b2221c23241b7836e09824dbcf9d1d3e05e47b649b598e631b24c9c993202126ce18f83a49363246c7bd44d189a22ca24d7c6a305ed26b606c80e51d751e7e3cf8a2c9317037406f8fda8197032c7c348cf9316241a2aac555119e3b921d6ca2106aa29ba1b9c4d506e60eb499147c79cba060c76c479b8f361f1a4d4c419007926960c381851cb5267e0a1813d1db10fce1fc83f3200d26660a181491e25264e2398ecc931f3db479a817d1d3d262e4ae818312b126260c18e8485530aa40184983802e0e924c0cf991d36060c797497d8cca402a213c4650c66118421383c092ef199476b497182ee06147af496b94d625a650e835714a924c62a489509243241c362892102ee24c24b1c54928211e6e070879a853f0a7c4b18d6c92cf05f40bf8e8e92cb3b8c0c48e6892c70a7c0bb88cf830639aa3f3cf451e7a19947a047ab8fce1eaa463c8cf118e3e124afc0f1008125767428ea10cca3a6a29cc06d00d214e24accf0b1e6e19947974957800a0b2437c4951a03e3f843329024928f504c2b74943a94e3e724a0c40f099124de008854c92633c2c3328f36925f31f46b8492d9f323cbc0bb8f688adf15bc7ce49218d8a241c0bb8f2e8bab1754041491b9e1605dc7aa49099e563a640be8f66920f41cc7bd41b1858a06c247fc465084a102c1e083a908f500663018018919f233c74681791eb9233e0bd88ce8d1705bc2b242d985ba1a2c16c48fb85360b7247cc2e303620bca47ac17f1e91165e03d80770a6d15be85b8ee102f2395a2b2c5970aca15bc72f8eda91df300c6998c8f1a5a05dc69848cf830e399a463ce7303023d2245fc81d05f122ee9c380b08ddb22ec3768eee917750940c381851cad1bb6a108e728dd716fc2dc8c688d0f1bac34386ec912b0a6c06641af835e072243ec61b0d6e4a1c95c486f943e0d4c51a480390063b9c77482b51dd520b6437882d1e2e0ae47d8486f905a0adc15a8ef6908b187495e883d8d820b0a416cfab1e1e0aec7f246b1806a00e40198e54838f071c0d886b0905320a457885b915d907d60fa81f303f63ee2414c5bf174d10ae022882887cb120423e842b07c91f9e07087e68f571f9c07287aa8d63163c3584829808e010c75441f59f5a07d47f6481d809e07fc041480398620adc15c8f728fa31f4457347ff9be637c435847f78fee40841f990148fef0ff41f7901a8fe73aec99e8fd68fd3251482a47c78f8e3abc0698e6c8fcf3de49108eb88fa316e496047c781b6035472247af8c3a1ad470947ab81ae3ac23d3c44f27bd1006028840101051e7e2df85b316d51e6e06b80dd1c850efe02483be8f2b03cc264476b820226623abc81d23411d4e202850102aa14e239cc3150da91b2e38585488cc717f4306845e8cc3040c93444839f8207ac7e443d389ee492424183d28be304ec8488c768bd30a8c4ab4599814e28ca2cbc565030e20f22b8c291069e22eca7388be8adf05fc0c08e4a8acb28145fc42ed89fe0bb22aac17902ee396a288c473105113b61f7846b1051139e80f8e9f08724032269cebb08da3f5a268c47108d63b2a24cc1f303ee3ea2119c233125d124e4aa8e8488df102426444238b720b4a1eac6c723c10f3e0ae80f70ac90b2e10b82ca876b00445734373800a52ca184c62b0bd10ace08291f4802b012c00a4251874e1f443ea9257079d047e09f80ff056e047a0dec1fb006a0514929419188ae48e20b3c3f528b6126a05cd275259501960af853280bb1c0ca4b401780fa464a008c01106fa1cdc008c01100ba0d9453b80650aba059c00b80110172047402e8365069a2cbc60c8c33014e0cc48ef4167802201741b28a8527460194008805d06ca155c53c406580ba0d94008806514e90046364805d002e02e4008831906d2059c0c886fa80231b24008912b0172005c08e86c708460c6403281bd16ae2cec266861f145a0ee427687fb13de25d443e41bd802202e400b8423063201741a681bd0d9244ac637822719f506f6148811d09262482008c06505662b4415980b90632004412889ee80230ed400b82b301720a4408e86c700ba0d3428887f70ffe13143d792971166068c0de836d0632019400886c90dba1bec8a590570a6601f409c815f06120e8c3d8828d0f8e09041b943b585662d8c2a78b5e8567059c00b80b900ba0da436491bd032348241ea41678172005c032805d069a1b240c8816716a1064605c8291002e047402e834d0d9206440328ac68173005c211805d06d20d941a686c901720acc5908bc517ea44ac5e7822717e10ace05c805d06d21b2415983b52256295a159c0170846019402e836906ca0d34159805d0846005c1b48365069a11bc2ae8bbc88df28741138a5e876b01741b48a6085672c6c5dd822717c502e60328642802f01741b48a5b144a01741b4846f10de108c18c806506ca0d3436481bf0172258c60e8499105a1e6c00b91bd21ea155c5c08413056630841bd912b0a5e30344ad83a323fe15d41da4499a392124e2d889ee817311bc21183190c361b244f785b1017111be02e836906ca05cc0328cad0aba2aca211c0111576108c008805d06d2299a211c4230d920044032805d06d20d348de920902ce335458183d5823a1b1c1488709099a1b641ea88f48847019402e836906ca00443648c2311fe30ac59590f50b62)) (q (ReplayFast.packedGroup 6 0x242078eab072e497c2128ed308a21524385801105be14ec00b865d0c2e095c85985db0019002600481bd0cbe0124719840f02c23b4c2c5858f00220da40e48e3f22ba1e7a024c65f009109462498f0a8013197c0048049809250ea0f8c209036106f62a4816081531094885404982c200442a440098cbe012420781611da600249ba932720ba472c006c829001a3e7a024c0490a8e0582024c0a9180a25640de84ed120e050c01a800902aa52643a9843109e214ec1f58a07120e15b49398fdb2042402c80a87ab03f201220dec0a9001230149a28ca3119d035e0be86c481531f9c054816108ae10c400484f109da281c483813d008a15b49398fdb2042402c3d581f907f200e402490c7202a1db42028833264e2562054c00912ba4d1465182ed269a233a039d50f16090026295800920d6058449b800909da035c280800900e613443fb847d0862255c4ac895d01523f8c75d85011fae37cc4c584d126aa1d7c0de82e71f9102a64c58053015200d49aa875f0eba1d64a4d827b0e022a720f7c83309de1db206bc00901ae143435083950df1035e3f38161001201cc4ab89590a5614a427880510276011401a80d71fb63f8c75d8471135a0ff4419876d0ec2431c9aa81e7266e257206bc13b008a10c401a80a901ae276c419895d0eda0efc0f89020815325dc76740738a5642aa004c52b0a52058432f84f1001213fc2808073120e07bc4ab865f120e3b4c218844d01521e6c7c682e51de23e7c7bd8f971f223acc0fc84730092046c3ec40a9920e00540f3865f13c2119c1728e751de23dec7cb8f910fb2037408d80a883df250425f80ed0c221534364923d13dd0126024874b00c61f4c3f081ee815301241f640738cbe058403980090a0202a44a084bf01da184417389ef0a9902a632f852902c201cc76989570012003c4ab800d01c211344ab86b10862140427883f303f202a40e980490e821d2c3eb87d303de3a540c18f2683df0e9c92b83d083a73ca40c18e96815313fc0a189991afe1bcc91e4073801214040b089570a5614a427885470fee25640a180350862233c22b897d00e63f6c4ec8fe31fae038c2b68251288101ce21880e100e6408480d856d08d63132039c7f703f2199480a804911fa49cc268400982c2255c294865f09e200244838f3b1da6151c22682e5008a39d47788f9f1ef63e4409d883303f203745d9400980e6058432f85470a523b4c4ab81ef0012003e4c48f0a801314a44ab84f10cbe3b4c004800d9d42060c79b400981c204f4022865f1da61134358843103f20b8c72d8f2707f21d343a587410f221d643e98767025e0024006800f01524cd41de82751dfe16cc7c781d31e050b8e09e80451066060c3b693831d2907be4ab87c680e7255c4ac80350fce04f402284f110661db43b385551fb63f8c07183fd0e8201cc0f781fb1f523efc7e482c705c515563f384f102c2255c4ac88330eda00d409e855501c2233c3f38045077e408499281f188ae403c9bf81f703e23fc47de82c725a50efe0fc8665077e431c80a83f912fa115c9af455582c2255c29485550cbe241c7698d8c8aab05844ab865f0a522484769855492af255c90442ed920e05e436241619c760bb40b0899f08264dca4cfc99f05da27dc9a2911a93ef058417693d913d3056c4a1499f85da05849ec815b292513b60778ca282c32544176840f0a76057c0b083a302b627e224bc10b23e911de213846485db0bb427f84970dde004471e904113ee49da176c47705da125c37a83a30a56067c07780e91c7a041c4c786ef13ba13f427649319e6a20cc7a1449788ee2542176c38b070e004423b84f112621bbc7ce8e3d1fde27a480f8fe1020e0bb44cf81f71e6a3d0c01a804510661db43b390c70ef6125c0cc4a11854e0bd2503cae709bb137455a45cf8b9e527c4788aae940b1ad484e47ad8c421eb21e5c55f0795280e09d926e93ff055c64f49978096265a4fed12b172106d635c81b493f71fd45f249e582b63e522ffc0e50bfd07060f981c088ef38ec295852908ee01344f280ed127227ea4f2c4770a022794295861105ce27ee602906b074627e68c3894288ef2794295906b08ee11e4286891d24e6524a23bc9e50a5213c423b4795867a0e8a23bc4670cbe38f47a181071e6a10b441980f3222a1e5422a876d201a065c3ed8477025640624fbc29b06d5279671e81070cbe2794294925b29250b9e173954093bb27740b749f582de263a3eccf970fb23e424f9c04900863b224f4c0e101c63f62308c6070c22121238cc7190d7e531a4dcc4cf1415242648484711371279620780f7098d1f7e20587de93c711c480f442d9d3e3cd476a8f43085a20ca4f0c0ed206d277e30686050901277638791aa8003000497c49db90661da43b687590ec2526c13a80ba92fb403c4be8fd491ff496447f49d99fb611ac7eb44278816109ca4444eda03e3cd476a90191fc23d0c06b84ec8b2b4a342ca49b5a0e201e40e246eb8dd626d24e4cca91392157c2ae8c889393324c2b08cd6938f42648478d58938716342c5860d0c0a552a134c5fb0c0609a24e0cb3504ea2e2247ac9c111ea3bbc0bd8ee091eb27040c288f493833c647c281771eb9221e8bd834a84fb09f444349bf82863c424dec61b0c4228b24ddc35906aa28d24dccea31c8e05f47564347a2f6) (ReplayFast.packedGroup 6 0x21e603d907086e7193c939908306e521be0538c5e907714dc2c1463d8c7a16e450448218d6a422a230c4b50c6211823fbcc0b06b62dd23f3cbd306b62d121e4c0df280d0cae20c832b06aa0f222b8c36d0ae108f63108275042608f23ecc5bf10f91ebe27587918dbe22ca2fac35105221b1c2fa422786aa089a3a6c6d111351a262c390e687931a241e4469788fa101c3a946959f0e3a3c0bc8f5e82eb00140ba43ab9d3e3ffc0c48f3480df0eac037468f8d6a1b8a0bac1750df5123e35f86b5184911a60e6925087931a5434786970bea1502064c0831292032210fc5890e06187435a85b90da60b0c3d7887510e620d440b880928be167c33394590dc607ac1e4848f08d205343a6881b0f22087410f81d08be3133402e44fb90fe1d0c8f243a78be20c0c27d87b1074e385a3ebc8090d76186c2df94db19b11f4e45192828fa303649df922285f7080417d47c78b7e4722384cffd09ea3cfa2fac7090be913ce36c8f4710ea21cc41a880909e51eae0f194d089e716d427988208f031ad4161887510e620d440485b90e9e13ce27986e28b4319042d084cd0f010176360805c8f471e04420479f980a033204ac09508b50bb617686808f373e3c44a4773814e39aa3b5d3191b691d7678d8f8702ee3d7a3acd0f71ef51c761ac861d0e3912fe25f8ffe8ea71804304867a8e973a1c786817d1ead1c8605a819788b2065a06bc95901ae257238acf431fde3f843b58f6c8e030d2c1b546f383562842137c0d304dd15367cd854d1ed51bb60f681f71f7d1b1656e8a7706a6297a358cd1f23862aea331c0b70766198a2aace53107639e2246c6b1091a1552358c48d1f3519b620493b88c3315ac7a54611869e25aa2e2c47b279a11f22d6c9af0df5168e206808a8aab15a47cc454d82f23a7211bce651eb608dc7a9434f90de0d3c1ae8a8285df0044503427d85de09f21dbc6c105220eda27bd0231e8613dc80c41ef89ee07ba25fcf9d030a3cd225ccb1f16560d6c5e140f381e648e2253c07b2a55124e0f182f888ff08ac5814477800a490a239c6bf0d7a1b045ec4451a5fe1bb2223c317062a020a221c6b70dc9105ea818b8486470a6c18994ef236105d6191817487e73e742b5902287db07e486343d18c02182434043bf9a1653ca172c64f094e0b947134373a4e602cc9e9809509010c86327874885db192c1339068813303b404c42e78c9e1212133c413081e1a0a12bc1d905f10636318818c8043004401085491c750086294852b0042099c12b800915c90b969d5847e84ff012c028847c84af117412b80210a5614a4133c393071206ac4a442578012086a115ca7f06de293210dc00d16050636936868082eb0c84041402188ba0634010852b04ae0b94010c2e7031a00bc0838011004215341de831f02ea2ad4a4482ad0dba13c47f0900d1e6a3fbc0fb814506161ec43eb876712621404176901882eb0084294818d077a5224002831f0df217342d880110a9a0b9c017852b00120d3413386bf04fe08ac0ba83731902186438a886d10162a3c10d944519d90dce38283731896157c62b43738d7e18a410d8715145a32646848875042e520a13fc005063e1be42d882ad020e14ac29486dd09e2470c7f0900d1e6a3fbc43a81f7028a0c2c41a87b10f6e1f5c3c587a306e629f4196921b04fe3f1c068808a86e71d3c176c5590255099e002831f0df216c401781070022143c1338c6516c230e4686821711ee0bb420b4267800a0c7c37c85cd0b620044017810705da154c1338c5c85db0db43f6426799f221ec67f422b8bb216c44ca89eb0436261a0bacc13043630d2010c18d0c6214ac29483bd000a0c7c37c85d90042430c25c801501160dec1334021831a0ef4002831f0df218c40178107002214ac29483730bb218c401784b90cda26546e69349004208ac30b844702ea263a173cac100220b9c5848363069a143c51b86bf226a21cc3fc87a915ea29b408e81bf09d61a640d142e58dde0b9212bc68320d6095a173c18d005e041c1a682e7077a0f441768c27169e32e462a8cc11e8e21d443b87eb088632d2176c005063e1be42d8834d07da0efc176837b0fd90efe3f6943506da0efa1f6cc19043631021e8c18d0a560ef4002831f0df2176429483d1097223821e8c18d077a00bc008863106e71a04083837312c50efe35f882521a6188c51643bd80220daa176cb8d04362eb2173c01116110b969ca84ff20810b8e8ff8e9e84af0c6496d418d831a00240dec00d15c906360048b0282c30a440c687730ef2131443c85c4801b154c56c40098012003432f8393072e383c0b0858b0cbe370ca798e2f0ada1f420b0c65f1c1e103c29d815504b500360b08257001a002432f839700220da41b281bd268a482432e82e302de251c3858633032e11da171c70b0e42151c21282630b4509ee2d689a084af00241cb82572826153471e81072925095e0b08009072e00342a48e3d11fe4f0c0838942837b1c6c00b853a82c300241c487370b9d010630e93a51a3d0036006804101f30d940b74041801200349e183970082056c2a4949280830024207804107120e4c07c88be808300240aa840f01f214ec0aa881d009a0e241c9804100931a8c179400d801a00241cb89e90012103c02480f9103a00241c9838905f101266028009001a0e5c4a1400d8cbe))) (q (q (ReplayFast.packedGroup 6 0x45444ef807b1342165a031c60f0d5a018c87d941327860e241c980cd0a861c02031c0430aea1ab42c781190746018c4f08091067a26d4066836a80c7010c30285fd24c2071c719811924e6277c2ba8567016e018c2a181d7189d018e93980b7076638542a5843104023e3c6e185b71aa6052403142018c1a1ab4066899e8233010c0e38e330c0a17f493087330aea1834355860f0b16163c2c6838724e6277c136820104b6046488d807b04f6165a12dc60f0d5a0d2c23f8db71ad605dc6cd41d7925e11c459340c18c1a02dc1d98dfd018253ca0e3c60d0c0a17f42c586810bb50306306858b197e257a059c1c7040d016e40182dc8087016c02185fd0d3e0454392404380b6010c591825a8087016c2fe869f0e4a010c02cc0f911dd010e2a1868d264a504c30680b500f201ec19c80590db649cc3b58567016e00e42c5858d111a38cc49789eb164e010c05982eb1bba148475e846707c636e46b781771b3902ce2fe869f0e4a02cc05a94130c0a1ab42c5858f070e030417d405b88be160c86d860f07d21ab402d811906921aac2c181510b16163c2c6936124e600944ef81370a0a0f8c04081c505c21844705405b87d2160c302873303761aac30786ad0a0e016c75b825d016e0ecc356838f05ba223487d81d680b7160c86d805a87d3160c08ac395072e223202dc6ab0a0e181439981bb0d5a162c2c6811500b6277c1f48d83079602dc1d98dfd18f5270e3758c6a82f7370c705817b1b51257e306858b1979096e602825b111b183430285fd0b161a042ed902c80c718342c586050bfa1a042ed8e3300b202dc01c80630fca128471746a58af2473211cc0b71c1638fc6a382391bb10aee7058d7d05763762220c2cd040d008629280208293050c0a48d66858f00842204207816e0ecc58641c78d561a9434f8207058e071a401c58f2455016602c8dbb01ca36c23b5c0b707ea0fdc71446db9b3238b2306c60d163e1b6c0af906b163e1b6c0af860d237218142fe86810db62c7c306858b0d3e463c85390f48db72c7c401888d0ed6223440186db163e44249a68b28911b2c7c401815b0db6103c30680210a65200e36d8803142e05fc9dd8e051b7e06146bb4803963e183401086050e6609323b5d34d10051b6e36d876b1ac62caa36dcb1f0c1a1aac2c5858d0db600842948a1702fe046428683e324e6277a36dcb1f0c1a181439986db03751dae58f860d0dea104c3b5815b0a662c7c30685fd111a008458d854916511dae58f86050e6606ec306876b142e008436d476b963e181439981bb08261834355869f0db600843c3852b02fe257c048876a8db7270c36d4b2ba4122c7a594cda31b7d2c9e6a68d4f02ee352a591c5fd0d3e45e2306cb231c75117e05b83b30c1a17f422f854a96472c7c29286050ae61ccc4e181bb07962a7c2ae8aa0963f1a7c4f3476b8c0a17f4340914920e105fe3b593191b1e05fc6b048039a76200c69981811b1d2c6e34f934d283e1bea264c06d00ce1322461c10b11852c6600f806902452c5e1aa836115052c560ac831d19c52c365aa915d14592b4e30285fd15a619f2576c06d00d60ce20c1cdc31afa05dc0c18da92786351a569cb670d0123de74e88f71e61126624c9330893b11b424e4a03a3f2280a197c66f065d1bb61b4854889071bb42414aa39ffa3cc40bf8f6a95270d6c5354a8fa2f64282537c1271285285614f905b142a47aa517c0f50519285e6f38d331b6a06246b042fb85f60bd23f3c7e706be0d8458b4a1386be0d8450e4a118806284a4c9c169150125c601493de8ebb1d744b889931de1105e6688a11082d285691d829e9427114c763496986be25a2508c36f0f660d7c52a49278d021a0c32585e08ecb249c539411f8eca047a4fbc9f71501218e07a94f482f33a847cf81791edd0b96a48842510c60b9234ac1870d2916662cc8a9694130d6c1a88b2c93f305bc14f49f782d22b6a4f7c0ef20f927ae6b28db102ee364a086c137005604349574957a68a328a3a5c9570e951b9e36892ab0dcd27a61ad91de91472fbc65988a316b92786a0091392649276e01a80391e4d2236364888d00421bea4ecd2ff1331061e0c394ff1e95061e0bd81871cd526fe7c08f5902f23a22203c6830d02101c32583e2935f4eec4cc49a5a74224fc37f499fa9e6456459f497192e205fc7a549998196269473a81891de1264e0bd8ee493133cd47b6817f1ffd261e09f8d36930b123488483f292fb35fc6d581771b89142686e850892ef150ca7c496b8a4a43ba4b2c1792279258e301898492c3193c64b868092af255c0c081891db9255e728817f1cc1251e4b2817f03023962093c129024e01dc9b74941928205244df49419efe051477749378dc24d62498ce7f1e02060c7bb400180020662490c50b00a225823e6c47124451e3e3c787cc800301143bd877d0ece00042a24907932611ac2388ec883c3162c0f045d58a5614a404145d38ba61752401cd3b1b690ad64018185030e394415a8e4c91ff0fec3a841318252049c90481308a3f0fec28f419781e2065a47ec6d3113523de0be8f6a8ae315c46ef48cf84ea010224ec3ef0939105e20b835f06b22dda43dc87b097d21be4378b5e8fef1fdc1b0835f164122fe983898e916725241ce45958c361652451ccf720ce316a43ed413053d21ee05995370169) (ReplayFast.packedGroup 6 0x26601c80988a4300e491e45198072247216fc03905bd041e01c81068a2f00e4a04450780722642279c0392179027e01c809e891f00e432d447f80724ea2234c0390b4d0b3e01c82ce84c700e4131446380724d0a22fc0391f29015601c8054888b00e48fb44418072118a1fcc03924f10fa601c927c87a700e442b43cd807242020c3c03911c5046601c86168003160c243854b094a12dc25984b508a600041e6816f053e04641e981870a9a26fc358855f10ea2aac55488170dc21874a8643d382de0a7c602896b0dfe16c40b7919d0e8e18ec2af8187108a29621e6c0010b06152c25984b7094a0efc1e1c55f0aba2a7a000c5830a96114c25984b7094a11341e184b3096e12942b3816f066200049738131053d000697384f10d2a3d2c7b58e6b053e3d8c168814b01b6301408c83f71ea23ce44df81f300010f0e97383bf85460dd422383a305e60bd4099881c876f1b4c31e43a182d229c21c3c6b50149011e404861d0d7e18e4a0e8905141e51642dc81eb008e145c1c3866684a7157c556421f826a24820e3c4df15b62b6453b88b1116a2acc55086d11402187431d81c706b20cb410f836d10ea21cc5228ad7102e20242ee90d927e20f7448b41d588e21e2c0ea8252870f039446a4349a3421c5c1ac8b24867b21b48138875106a4a3c19cd0b510820db423441838c624b42052d4cf1209004e00984df15b22b6c5598ac30306422c289887310124ae456a401383060cac2af92d50aba1afc566908b10ea21cc43689750f2e20d440b88091016409c84c836d00264ae45634013959a23b435f84cf0c76060c28c8517002633a40b480a514e9004e40488ad159a18ec30e81830be6107c2108855051e029453a835905aa0a6414b8a4300264fc43f08ac9079a0952052c8ad0862289c0528a43233629743eb8ac6814b18741b087ad04ea08f42e5866b014a501a195c55d15950c1e35a86bf19990b86845801b0d7e2f5a166c16906550b2e5098a9314690aee053874485631ad4279427b86c209ea155c3a307420c341b5427b86b2287a136cacf0aba2b7212ecad704e2291212dca9d154a288c8338a5884ab1b4c11c423b94960dbc53e42398c72319a0e3cd1f038e422a103c047120a2832100ca69157a16648e941d78db217c20e3c359091d06ee346869483071b4436c8acc82ff0c3447d417b807241020acc6a30df5052609e819882332c5491d411586a60eda066c13f060d0306222866c816f045c2b240b3835e0ac2048c5430cb101f638782aa80c71b0c11d405b881e27f202cc3f107a5010e31582ca807338ec01c80690086019c02c8575033d010e01c804300b5016601c91a30c1a2bb4028804f009a162c02c405b8c1a2bb4028804f009a1aac2c587870a72360c4e989cb139a273c2da932b1b5d010e306803915da0144027804d0d56162c3c380430ae601666c18c82808700e4355878700d201b4306883a8073016c01c804310c601f405980b70072010c30680912212016403140918c0a17f433d80cc80fb016c1cb805b072602cc05b80430c1a018e979814915cd016e2fe869f00c61c9402d80c1016e018c2fe858f022a4424048405b80c6030430686ad0b16176c02d838b072a01f2060c0630182442405985fd0b1e0242060c0430c1a17f430280b30cfe02dc9888d0b1c7d02de01c80430c1a1aac2989327080a301428640b380c618342c585db218217f48db8039008604c41264039816602dc08c803921f60e5c11c40b7823200e42c793d122120e5c05986050bfa19ec06040b3823200e4021860d206225ea02dc60d0b161a7c86885da807300e40bd805b0c0a17f433e80c080730464021815902f6183405b80390c0a1aac35685fd0d3e1ccc33e80b303761ffc6be8e3f1a8e37ec1fc83c31a1603740be81450ab2155c6d48f2d1bd2011c2a290c70ebe1db49aa88331ab6265c6c5417b8232010c30681c7231e3c520acc043072a03bc8848ca3111905266e1856b1c6d04660c18118812346dc0484119808604648848c8c823318142fe8681019b18341df8e2f0ada370a060ce3f0c1a02dc1d986ad0b162d5417082bb17ed01f612a82f280c7010c2a4405b8d5a163c02d81c880b30b3411c4043808617f434f807d0e4a018c02c86fd0ae6030497986050e6615cc3068c050a964bd425289c88183010c2fe869f00fa1c94031805902b2082c4bc854a80fb018c02c83931c3d018e02c80430dfa018c30292cd0aee504c64640598c1a010c2fe860500b2030433e84bb067201f4066952d02510336021805901821814a90854a818315dc306858b0bb64424060844107490306306858b0bb6442406082d1040d0306306858b0bb6163c0484059808615dc306860500c6548456984bd016a0e94021857700b2152a031c5730181010e30680b70c0a17f42c5804300c6198c06681491aaa19ec08c8e3e82931a7c33186050e6606ec2ba860d0bfa162c93085db1c662bfc0a487251c7e2d941d08073110a18ac1b691950e2634620a4d20906d2152a08cce2f1a8e221421c89c2819b018c0218575191902460e4820680c7010c2ba806301224d340bd40918086018c0488575278605fa048c063008615d430285fd24c20e94306858b0bb638cc34f87250c1e1ab440182e11c1640fc603406380861834355858b0b1a018c0ad8c0524e6)) (q (ReplayFast.packedGroup 6 0x58e0ce819b010504ce29281330bce1a848c186ff02c6060c29281330dfe082c2f386a123060c9c00089730c09060e29281330dfe0e6429281330dfe1a0c25d84bd0be624e20b1c683097612f449c41338022008c2a585250356060c2eb85d90b9a16bc8d38583097a25cc49c813302c506ae256857a82c714240b1940b07c5060e29285f280ef18c432785171c4d008e8608077096a060c318802f0046160c29282e502e901de03b845b00ee26ac29290c102e901de1e093a3096a008c2ec81ab0b0614949b28077005e117c37780f10a720e949ca858d1f1e07c417b41ab92a6160a011c5af035654841e084b50046116c2ba936d2821116e18c845a83570f042eb85d90a5e253c2d6852526ca0e440d545ada54e14be1e086ef0de216bc22dc04d009e16b21e0c4b529f61d4c297846108b616bc1e0460d80524d8222dc06900d601b46e743c1a9f612d429785850a5a1d4c230863108b60f04014911c8a5f14bc25a860c8a5f12d4318867b29f614bc29686850512008c6e783c124d91836a7d858307324482302c6ff073216122fec0010afd065e0cb94128beb421429c42d787de10e416b812a8bd3280c41942cf859e43ba1b1c0050bd20d8a2f9c04d21f90d8e1b1903e8b8b456c3a7459786ca53522bec021233913ce35a86d122c911d668990c308ea13ca295c0010af90d9e2df86d106ce0a741b688f3140114a62a184b52a42235ca0886830c964db420680290bc201e483844ef8c5e1c2c2a195210a2e235a236c97312921a021f4c529004214ac4594305827e4e1418243c385c22c0a1dfc6d30f010c5e002831f233a1be429589948557036423684ee815702a4055800102e3148c2938948815700042b989630152148c18b81b70e220fa42a595210c9602aca908607020e192c31b850f0e220aac1b6817105fa0c3424583c30dce0b168a18ada82e30e942c6836b058a06b40b8847681570a8c1ba83bf27ee428417d90a9227e042c05580308b1b0e9444a836a87d3389c2a543179b8e0a1c18a831712e60fa43419263000114c635a92c684d7258c13540a988ba02a21f4c28721860dec0f18268815306dc00087110b2e15cc2a585310e1e4714904858d2152446c054899906820fa40ba458da38a0dd41518887142914c62a585970a62056c830893b004a05d45a193cf223d14c60b7854b0b2e0a7c4be845924e605d42c68b430c161014907844489bf446c44343e99686325c2028444815302a48a6912704e20fa2195c55d14b90b8626f8aca836f0b84000852d0a5e117429285730a1e1c442e2832b16062b0454295130d7e1c741ac887510e61e5c3fc84eb022e047418c853114a629b426a81b7146d171618c8375272a209c1d191d7026e2074850802d01e24c8c00c854a86570cac000852d0a5e0c64298852525aa1afc845886d204e17cc2e28a748be7157436c8a4521320dbc53b45c5865a290a195c2e10002149419582e115b114c64ad909289bf157456c43e9aa9217121e1c331146e2b044128a8485c3000429783e90b9a0b84296868485c315cc25e84bb05c105d697383c302e90fa600085730a5a14bc4a486850dea0e8c1d2802f0a62268c1ba83e909be0a6c26a85f1835a0bda26fc71106d50f0e1e192e6896f251461e803085a7192434440a58b72029435782d2894716c4552950b1051114e31f88ce8693045c14f400188ba0002100c217094502de0088a328003000405b84df0402150c5468a29156654b452f906715a908062a18349096e54b40088453099e17c40b49445102220543f587790be60d442fa86d1040117ce20c8a1d1a8a298a2f8ca1f14aa419c53d434995820cc454d9419101e1fe4267952d0022485c2f8811d09d60d2440787a9165e2dcc3c885f48be354b4a0c88110fd610645908d4517f9137e00080b70a864b3c1b290d10d4654e44ec8694896f157c2c184ad150d12ce316870514c628e42c38d450c8e084c41f44538abe160c2568a9c8693029c4f441c78522047498241798b7e242a05bc0010a86160c1a4816f002202dc0bc8a96816f02dc5818ad900222bfc36881c706d22aec21fca7f1136299a0e3c16f08a502de0b78011087e18ec0bc80b715b505e6008845306d2442414f854d038e04a44df86e1287a05e2229d3d30d2902de008899327a602dc1a6836908a6506440a87790401114e61282cd169902de4c9816f016e2af4a0c880f0ff2243c578443f95be187c0b7848700220cc420c845327a61a541b492170966133ca0c8811101e1fac3fc87a9087e029c5978b21113604743d744b38ee62d3a229c011160d0d262c188e706920d941c6c9af0eb90d261b292ff247604a485f8982802705a4539400188ba004c0008adc8027160c00984b50a95071e14f8b870d2905d61e58aa08027160c00080130a96114c0ba84b3096e129456f84df077e0d244369027038d0b8649c86fe82eb12dc25981750262129449c93a10dfe25ac09985d307c642a414f40138002160c2b3854b096e12cc3818adf002624e437f85b115b2121c30e863b0cce211c3a1919d05c10d0e1c68393068516de3ca83a48003160c2a584a50002169e1298b08865f05a4541403980720cba172c03905c9163e01c89a6832f00e40cb458d80721c8223bc03908ed162e01c89dc8a7300e49a940b9807202e2298c03913c9) (ReplayFast.packedGroup 6 0x16e2bf806705660a04391884300b50aa61c282a8850301a403682808567019c0368d512a864e8c42184c283bf18940ef42ab80a2013427b42a991820ccc2474281973614da135c65104d505ae027804b2995044608882a902d509fe5508a87153a26e4552426f8da24ac4500425199862c02124cad915b616fc56a41ef8096014413f89d7099107861b0845283bf133c20c915e834710e41e4415381d203d4258864f00f201ec83483df0d4d045632e910480df07dc0fd86688037045452382ef15d2006c53c835900de187416a8aeb06fa006c53c82ef15d20d64037861d022a291c16a873715d504561778ae9003629e4037861d1456085c0a98a61050204520a9c06f05de2ba41bf8aeb1456006c53c863b00860db40a987ab15c5054e03782ef15d20dfc575863b1456006c53c8359061a010c1b68a070b22482c19e802111d5006e1778ae914561374573801b148e068c0a98a608347310c602939482a701bc9f18ae0803701bc1778ae91456466c530801b10ea25d40378ae1087609c4571414b8bea0c8a037cae529be281c5728ae1145601bc008814b14f2054c43a887312ea1fe43d48ab500222ba435e94e914c206fc8e4811d045a068c2d882fd0d3206c6a3986fe82a73d1c574414b940e052c0a9818589aa4674017810682a7281c51582ef15d218ac1aa8ae11f1e1af49288ddb06da2754571414b94c20bbc5158ae90c562b8412492808287207c0f04141a1b2078c2ee865703be08941ee897f054e04d48ed411f8c5226a2037c35b06c22984a968ae8801f4d1401090568017003c7bd806f1e7a050c7ee8141008a002c08f8f0b02ae27fca7a906b1d0a03440748fdb00663aec1fd814b1f9e0e547e48153024204947aa802d01fa09bc096893708ce134c3b68fe3269e120c3d24153855a0b4424c414b801e3dec005811f1e1653d44ff8e8503024f147aa411f82963f3c08f81891d09047e0a58fcf001e3dec00581431fba01bc79e89ef1f920adc07f812d060a1da4843811e8297003c7bd839500de3cf407f8fc9025a1dbc3dc87851f52003c7bd800b072a01bc1c5918f03620bd20a1c00f1ef601bc79e800b1be6057c0a18fc920d6067c8188fdb01d203bc75d8e8505be3c2c07f812d0eda1d8423893548287002c0078f7b0203057c81883190a7500fe36a85aa801f050c7aa803f1fba4d34080800e828700fc7ee8195001637cc0b2875912364184012887905bd04f60a7905b022713fc23b41019fc2002c8fa82b302263c2c0c28fcf011f162c38f8548807f065401f84f109ea3cf40a789b1001e054c2db88c2807f002c2b58ac50a1e37cc0478f3d007e0b3c503403f9fc206540058f0b1362003c9dd803f1fb5023e7f0819500160c9c6028ebb1362003c9dd8fdb0ad6052c1fd909b192a487a037c00b02a201bc8358fda810b0084032406f8cc23c2c0a8800b193e3a140378fc9072a06247e7406f82a2002c64f8e85122a03a475d808508be037c037875f017901be3308f0b05fa002c8c787b50f0a3ea40378fcf07163f8437688f880df05141a682fd056e0e74178830280b31044045400b9fc2002c79e856700b23f742ba8573180a3dec7ed8f0b01c6050c04783271d7601bc2808fd707de0aac48f408f80b23f742ba800b1e7a30142789339136101be7bd800b1e7a05540bb91d71ea901660058f3d009a143c000857700b213c4602800b1e7a321c7aa8fdb07f6159c785808f1d0a03bc9398ebb08e201ba047c00b1e7a321c4aa405980163cf4026850f000215dc7ed83fb0ace016407792731d7611c424b8f5500df1f4421880b480b3002c79e8059180a17ac128405980163cf4026850f00023a142bb898b00663f6c2b380531d7611c402c8251190e4d54785814708e20fec287875f0ec632542a287e50a3e146c9b8849f2a7e10c42e59173081a3f8a02cc3c10017002c7f080591fb615cc7ee84f5000217cc457405980de01640058fe116320002037c0591be6041a02cc00b1ef6003c785800b1ef601647ee81771eaa002c7f0806f09f23f5c20284f11ef637cc0c28fcf02de0d04992845921521112037c00b1ef6038c09e8567143220ca02ccf0b00163dec0718fe10a1e0fec93980011d7601447eb84d303dd002e2b382f71fb6002c7aa81011fc215d47ee84f507f64c04038876d0ec20164785953f02fa3a149b48457011e4d7c3f940599fc215d47ee84f500163d5408080710eda1d842b382f71fb6055c58c90db1d0a262c02c80e90f9a3aea02cc3fb0282011427a80710ece499c0f3876d0fba1a4403784391faa10048648fd71fc611ac2de805880df079c9a384a11fae172c49f8fe2805300a445d400b9fc24f74785800b1faa0bdc7ed85670aea3f7427a83fb00de3aec4d6851110663f5c3b6935f0fba10c49b8406fa7ba3c2c7ed927325be4e4c742865d08ce262c172843100dd0b961fd84f501fe04ec923849a80170ecc9ee800b2a7e15d47f0400ba7ba3c2c09d82f71fb6116c2b384ab001649cc742898b1fc215d41728fdc80170bdc7ed84ab08b60fd42b38ebb135a126c3f887ef0faa1d6c1dd800b017912ae233939308bf11c475d445b886210e4a758e848783301479e4327980a49cc00742f185e2120a17bc5771fc10b9627a8d10841f083c49f420b89561a5a0f8ce750ad63a720c1c5b51415)))) (q (q (q (ReplayFast.packedGroup 6 0x19a20f1c07d00160d9432f801706ea479c151903f278648fc91b810b05ea0e644cc408f812601f481c808e83931b4438285bf13f61f1209cc09306ca04e40e4853500fa023c04941c98ace027209cc01123161b32078c011152d01f603e88e5012606f4472918b0e1603ac2e7407d8272078c47381cf06ca4fa40e4807d012607a431790d108ea1a843519539046207bc559855f01e107be1b2862f08ea43443508231012607bc08e820b1446157c51442318c5e004438595070c9e12b441c88e9051211fcaa285e084170d6ca708e53014e2a420f7c62f08ea024c50e8a5f14ae106425941e99576299c577811d29c228c20f1c36511ce24f497f9325075504e615e81bd012501f6473836527d2024c008918b0e1609340e4856725aa0f2c0ba82e12a0e193c25683730b2e18bc868847505160a2423f867b253e073c351848108fa487430a820b009a24fc4a5807d0686058c08581390856077415a811d105a24c42aa8f831de607a40d1c3f5034507761958a5e83b71ae435d86b717b1073e9049307000102762a9801a811f1b441b2863b06ea479c81f808f137a2b5435b85bf255a0bf40e7923702164e3a047c36515aa16fc1ba86d104e6023c43293cb0885023e1b28ad50b7e1adc4de903f0422479c04e837525c6004431d872d0e0a25d440b841d0b26543421983b3090e270400c88e5223648dc9a2810b011d06b62dc85890e0a084c3d686211092211c8dd853d2055032608e8ee4813f1a841eb8504811f248412640858076192c064807905ed00ee32584bb007502064b182f11ce1016603485dd06f616ec93884fd07ba1a8c35482250359015e24582c2807f182c30180ed07a5003e9ca882706320dd4007803f00ae0e8c0ff83630dfe4ed4036867903c63ad202bc0f702a201646bc840f0af2021201fc00f104e0c641ba8535073a4ed40ff8340801f0c641ba808f007e067407a839d001e0c6437f882700ae00fc8a3837521ca023c2d4819d2742093201fd395011e05444138319007e43540ec8915190e019c4d2403f904e0c649ca8057011e0dd415194b9073a00fc04081db040635e40108c8707060d2c3058229018e0f940ba403fa72a023c0a8882706320dd4151809f069608c430581e505ca00fc6bc409f82a2245403386ff05ca214202bc31906ea4e5404782a3013e321c1919399104e0aa448a918f051603a402b885081e3096c543409f86960d141cb8962811f4e54413831906ea0e7c1d181ff070a023c6bc8021013e371c14586d50b82043204fc08f06ea0c641cf8d7900420e149ca91c520b6209c1d181ff013e019c07891d7053d027e1ba8319073e023c6bc8021104e0e8c0ff939520ae0a3499c90d4811f0e1418c8375073e4e54387808f00420fe409b408f86320dd41d18827070a07bc9ca81ff00221c3c2c1808f0b460a3486a825f03ba042c88d854908ca18d404f90a90061023e18c837507464e548e2839f20b603c414f858321ba023c653801a83df0a2c0f74385a72a05542c1848d00350d8e0aa8242868335e418c840f00b60e7a19ec4870af5044615b919c803b00740884141803a050219dc01d0bf9058e00e8162866700741b14327803a14aa055c01d01550c8e00e83e8862f007418b4305803a12da0b8c01d02e106de00e81b685ef007423640a9803a02a2000c01d00010bc600e83ce85cb00742e942d1803a1752064c01d01910b3e00e8446856700743f442ab803a12a2154c01d0b5d01f600e807c854f00746e04243803a24aa11cc01d10b907be00e8994835b007428340af803a02ba0d3c01d0d0905ae00e938a81630074153408d803a25e2041c01d12e501b600e896c80d7007426d4069803a256a033c01d12a5016e00e894c80a30074417404f803a2522026c01d128900c600e80308097007404140418d6a18748448873101221d440b88350b1218e42dc8905141e1b4ca0e9459008201bc333814d082a4f5440d878b0486069c0e840418c7216e411c92c30ccd007ea6881ad0f3d00760258051003a11f444f816b003b01a4033805b033e0104046805b099218cc0278793003e00742f988cb00120134395405b809e0104155805b0ae617ca027c06900d6019c036804f13a22382026c16d05650106034806b00ce01b402788e100820074025804d116e157c44f84a50162157458c854b0859013e168873680830234465808d00ce01b426382a903de0b442438069009e012c03588d911c2226430e863b06b20b54020844b111d07be04681ee8553023424382cf0552232c46c888f03c2222a167c06700da02342638487059e0d34046806900ce012c035806d11962364470888b0c760784020888f04e60452167c08d00ce01b426382cf05ba0b440348051003e012c09293bd22e90b761c684be85a3007c168801d12650b46168806900ce067c16882ab80a201342bc85770a160aaa159c01d263a0aca168c067003a41c415942ab855622ba167c06900ce067a15bc10705b90236737808c82d7014402584d0811b0234850816b011a0a8c19d8cde82d74754046d0c102d601a4033806b00da238444c82b7011a223a15bc32d114d0ace58c829e8503193408c416b82d623641b290d10d460dd466f416b82d6004446c416b91b205aca9690c11132223c44988d300d2019c035806d11ba23820b5c37b02d5) (ReplayFast.packedGroup 6 0xcec9fe80e7005a3fec1f0846b1ff1039e602805305b9038660280531f0e006c2b682dd1ff502ee70680e101b603547e78e8f1d7e47c4989844908aa098a029c66101763fec0818ffd0ad2006c05d8ffb01ce3afc23881030af6067402940e79e3649cc073808992ce3d7a029c1031ffa3c6c0a3803501763fec1fd8569011213c40a88e0d00a63afc06c810f1d1e053c0fe8399032e3f9c2fd8191293a23fc68881fb03da10c48008fc308d24d8a0c8c191036246447af41fd9fe63ff478d8147006a0fec2b4800b073a092c05f85ff0ebe400464a82a7293a146a0a7c1031ffa3c6c0a3803501763fec1fd8569011213c417483911fce002c0fb8751100e501ca4e94b7086225c49b4410f81763fec75f80d900a6040c7fe8f1b07f615a4044815102fe051c01a84f126aa1d7c64a85450a36079c08e804b2a8a2962073d2df0a6a449205ec4791ff102ee07381fc811307fc07381ff0ace040c7fe814f1e36051c01a92cb021e00946438f5f1c1a3fec1fd820500a63afc04480d908e202f43e8875f086215149b181b11d1e0ba429082eb1fe602ec7e14205829e3c6c6438f5f24e6259a0ffc1031ffa07f47fd8569003507f60a8906a818352740608409089a11bc260935f05cd040e08181f58aea3ffa081cc051e36383408184ff08ee14040a8891520d603a423e84d103e7296408e8a9c82074b2c6438f5f02063c6c27689668177093c00280bb0ebe1e3448192d31f6506c67f381f303623eca0f7cc050eb9072606a92731d7d06d62b68fff27763fea0d8cfe703da3e3c7e141af85420b6a08cc3f107ee3fe41d48ff681cf15dc7ff405b840a016a031c575194501060ff805a807b16c43ce403784c2213c3d640238aee000200cc0190232010200cc063007a0064198802302de197c21884b5035e150c277909f0a52235c7b3941101ce27c41c9866f072e049c8148ead006e25040fa8f4913e63d9406a849c835f018c01e84b5031e0064668833102de06bc1b58ede835f2b0408e8a6c8033024c01e8063008212d40d7819d033606c40da860b12c60064966840d009d06d60da8391072e40ea0dac4b5033a06c4341818d26da42a485041b1a71a2a3a0d7c03d00c6024c0209501096a2b0438784cf1062161c2c1850f29f202ac5ba8bb51d4a03ac313821309d632ac44887fa831f48249838582808300f403185491192173a011c023109a173a01ec1af031e0104008803d036245fc69341b1831e29b40d78ac1099e20c40d8403d94da06bc313804103de2b040da835d207a21d43cb9101042217dc109803d0f3228ea0dac18f002229b40d786270082349c5da863f036a345c0e48d2522d6505421d41c98b3619ca0dac18f00c64e8c0d78a6d03de2b0426788310362003c62441b1823a06fc697903d045a16c443982fd0ff206c20d7c18f03de003c597418f96062b04536804102322c1c2df818f176a34bc589418f8b7e063c5ba87f71ee9063e31f85bf0e0e133c30d8831124645f484e9535031e21d4439827904ee25d440b87f90f5220243eb8667036a24449bf87b706be1a4c0d784e50dbe0afa0d7c7190f0a1a1a08cc1ef0167024c5424041808201f419881ef188a018c02086330e1629b459781bf0166306c212865d023206bc0088c470b7e0dec09b85db02de3d3a09bd24f27e6124c40f943d0cea0f3409b40b383de2b045368041188a2cbc0598811285502ce4ba87c70022311a020c1ef150a2b040208b090c462abc20d90d50a6a05941a6803c8083003c32e8a6d158207f486a83811096176c0e485bf00822dd40df80b31d4a4bfc77e40418b7e1c1c47682071a5e01045b641c996e634a40e48d2e83fb2dc46938aff1a5e16d44258d2083df2b0453685e5146d078e2a18f6c83bf202c262944b027107267318d2282e7107c210873a829b133c1ea4139899e51ea031ca6d039205cc0318b3b0bca3062031c1c902e629b483381c902e60ee431284cf14da05340e48b2f14da04e40b980630e0e077c0088b7283bf18942d885bf0b6a2dc45b6862f0c96493c41c81fd16262d1c243821d05a5018e2d8806316c6077c2a88b47064a472c8b686c90b62472c5b685b316e2227401086f680c718940df81e300c6340c1da41e3837e189440280631a2d077e5a78b7512522d8a0e4ca6d01262a6c3128ac1099e0ee4833814da2c62dd209ccac11536133c53683b910d620ac3fe83d4811f15fc2c0850f090e077a03ec01106ca024c03e808f156604e40e48567213e239c5448bdf157a18ec36885bf0aba296c51288a5114206fc44485950fb2053417f84908393024c0478ab30022154c5034139956e023e008808f11ce2bc40478365002204e4672909f00fa228c4de80930c7607240498365002228cc0f18213149e466c85f8a6902ca26320f1c4190b0e1c14462883702ca208c8f788b914d107260088365213e2a5a047c07d01260d944de863b0cbe1b4435c81e30b7e023c00581c9250a4ab4147836d05fa45bc1cf8179a9720bca047c365012601f4008813919ca427c4de81e306ce161c047863b0e0a40e40f78a1b147228f43e3841902f208bc41141ef8b0e18ec382827514421eec20c9449048a1d520f1c07d145a078c13a90391491078e047809300fa1ae4368801106ca26f431d81e322de42fc1478165227615742af88470946)) (q (ReplayFast.packedGroup 6 0x12242ab890081ff003c068801106d6036a07ec00f147600445be8b0b06ae02fa068c02f0632467414d82b70afa03f2036c0ed00d9014618c8039074a0aa4007801119460344308805081db00bc18f80ed000a43d42be82410b9a03f618f8005005e0a6c0c285f50be103b614d811081bf05a40ef40d981be0b5a01fc613007d008e2b9802281a70e74013839e819b1fd43eb40c1884a09f204fc0991211021616889a480a70d440b04039851600e41c4805300db003c034c01101b5014e0178005062e052a01cc7d30632009c1cf800f0779006600c8af4804f03d401394f51946463c818806d072e014c1cc8391271e23ec8f589e7010a42b4868803900d2504c25c80d3092614540c488291e6d021601380f5073201b41c8839729ea23ec8f5861100a501b60a88027237101a600893d6809f2a040088a82807708e4036857a80730e5c8688a2e804f00e401d8027007203041cb9413213e036a01dc06907320e441548a2f2972083471c82f2807301a41cc8391054605e41cb903f0c060e44151819b07320a2404294c105e5009e0cd80c102520e5c066804f01da05bc01d839701820e4403485750732016c30890d10d461a84144819b009e138c086809f04620bcc0f2802703660e5c1cc874b0aea030430880d30e16427c217803901b100ee01d862f01b503b606680c1072e535406dc61100b503360608069072e0e641c880cd01b61c9c351817881b70e5c1cc80690182066c094857502de1d2c517820d00b6034c06cc9470dc22a8a066c19b0252117402984171d22062479140c1872e0e641c888ea80d3066c034828307320e5c06040cb962e28d2034c2870506066c1cb80f50732033484f801123fe032c034807d02de04a43a580d311ee1b844a3893f0bba176a06ad1ff0755034e5048a6880d3066c1cb80cd00d203d41c8852300c6463439485fb0c0224640ba40cd872e032c29a861081970e5c02d40c185b2048c01593d1035d02fe1b5805a817b0da409340bb8da20dbc27d94a4813349cc0194029875200a2019cf6d136e00cc4c780e906f642ec0634097866a2b62044ca1f02d228a2019c98f136e3a7c0c080d500660ab41648c05072e1c52019c18101aa00cc0ab80e920b60494a7a8f43004a03f41cb8395008a031c0058fef03ee037409f812d0eda431c1f5825702c501c601086fa80cb104c0454061865e2b7202dc05100a6036c7c3405380a2016c75f80d31d1e03647fd91091ffd01460208ffd00a2014c2b48ffa80a7019475f80510ace01047fe80531e7e035478d80ff0276022404b8ff90e1215ac0388f871ffe1db43b880f7018228443e785e91d1e018428e87a505fe41f47f3409780ca3afc0208ffd00a63cfc06a8f1b07e21442044c46700ca3afc0208ffd00a63cfc06a8f1b01fe1c240388fff0eda1d849aa91091d1d0196028856700823ff470685691ff601941f583f1017a0262032c0411ffa01442b48ffb01da15ac7c380530e123cfc06a8f1b01fe04ec01a80450112119c23c8ff9012e04ac7fb80650175025e02080530e123ff479f80d51e3603fc3f0877100e1022606a8f1b272648d404440658812019202dc05b003b025c96f816f215200748b7405b9ebe49cc02d8e8e80cb079c0d8815d0095016e06a817d1e350146029805100821c22028c0411ffa014c79f80d51e3603fc0309301017e0194030805b0fe201047fe80531e7e035478d80ff293a3ffc3489087000215dc7fd80cb00a23afa065c0411ffa035478d80531e7e14449b893b71ff101469328050817f01840208ffd00a63cfc06a8f1b01fe04ec01a804501771d043b3807080cb01840298f3f01aa3c6c07f80351fce06c44c3406180823ff406a83fb07ee0ffc08c8ffb1fee40049ef87a7089a0eaa02dc0531e7e03549148f1a80a340040fc83991f9d010602d8061008201447c380bb0ace014c79f80d51e3604ec16e80cb0eba3fec0cc877b0efe1d6c3b387dd106613c403291f1230a3afc0058471017e09dc24f40658ace10c424d846708ba05d202dc04100a23e1c05d856700a63cfc06a8f1b027600d402282dd1ff6016c2a2877d0291016e1f783f51ff23fdc1d4805101aa032c9a084be80a307d4020c10300a63cfc06a8f1b0082102c2028ff918ee3fdc7fd80531e7e1db43ed93508083040c7fd80531e7e035478d80ff027604240af80650a7613c436e812f0ede1db43dc80511fce016c0668fc30082002c0fb830a80a3014c79f80d51e3604ec01a804500a21bd4005900101ca0ff41f6405b855a014c79f80d51e3604ec01a80451fce387402d800b01ca07dc86383fd25424002084c1091ebe3e1c06a80cb036a006a084cf8701aa05dc78d410381aa473416e40e7821211da071c57720d5035606a8e0d24d2042423b930681c3216c2a440d59f0e383406a85670ada15ac7fd8ffd081e0b7a06ac1030676006a029c05301c102ee07180bb1ff5014e06a8053267207ba06ac0531f0e039c7fe856b01a9036e06d81c91d1d039e70680531f0e03542b68ffb027a0b7206ac01b021e3c6c02980d50b0613fc28080e71c1a2664939847708fa07ca087c0d500a6160c081ce0d020d0356029833b0ae63ffa05dc0db01aa02ec74788711d7d0386029833b01c1039e602805305ba039c07080531ff6160c23585011ff1039e070846700a6) (ReplayFast.packedGroup 6 0x2b6c1668a80811b0ab422e8b07011a2b6a078c30d05360deca2340e3834e080c13540d7a412073c983857e80db1524004c07d01260bbc478800901260036396824c8013038c826816f001a197c00882ef0012050c09880f1004e00748c790310716178c036815112de13a406b40f1930a0a7a006c09305de154c00688f10072389c0788a8c81c7038c17785530125038e8268a5f01c629da06dc37501a502ce2df863b0d7606fc19e85948127036c059845d01262a1456f8a37044e2b0206dc0db08ba2c0c07e80b301a2117401184310126013ca96862f00721a04a9386370c960cc40848b5f15662fc4437820082130b345908b6d11fa2d3a07ec2ef0166159c078c4310a8e0342059c45d0165038e1a8805a81672a6c0598adf0126038c0b4816f03c5038e0598adf01c6013ca939215158229b426790870522047406f89ec81c72b04a9683690022013c84384cf0d72281c0bf811709d61ff44338673133a2c0a06dc45d016502de5f681a516b5013e00880db009e427c57385c3016e117468240b7960e21a42a88aaa809f036c03e8011252a1c444fb80e30a862b9c05b804f042e2b6c1a68a6905220cdc3e187770f7e1fe455e86c7023a133c45e40e381b601f494a801113ee29a407e811d016e2a044558af081b701f406d8711009d036e05b80f10022036c5348abd20ce2bc206dc35506d2016a064c16914f5031e013800a815b0d5402d404b861e0c4402540a999b6160400d409b87ce194c0ba409180fa02440b7855f0742078a046c09d14d202340b789f714d23db40e780c91579023603e8b050abe46642ae8a33155621d4439886d159a202c813808d149e191c0a18af9015a1624109919910ea205c3cb862b10da21cc555835f0d82159c46688d10e0e1dd441b8a970a7a213442a8aff05260a540f087ad02e60ff48aa87ef0935023631586c106522334468870704824354425816515f202b42c48641216a0dc43e587c9011a21542a08293052a108420f873c811b1c1c26c84d70a7a206c10c82150e7d020e53d8a6315e21d3455b401d82ba0072040c2a5299101b690882f480d3119c1f1890680a328fc2af8a44803b01449c6801d004e02041c78051072a40ec0b7401d80a205bc034801d00a204841ca807d207e4ef402d87e70756038c268406980da03dc0288121072a009c046809b00d2020a04dc08d072a12e402d408d872a023402d807d16dd02361ca806d01ee014409080270632020e02d84a7015101b618a8051004e012c49f840302420e5408480a9039607a200ec051072a0072028c05101de0e541c7834701b601444f7839500a2427c8ff4051872a016c1ca91d506320c54013806d21821844a6a862f21a2038c02882ed0d421a0c190820f0a0a05d2036d23b072a47543088315032a020c83580e3011a01b2041c315072a47540e584b90632020c01380d7094e083c04d406d80da0eb204dc47d001608cc2688a2281070e548ea8319062a0e3c01380e9033e042404d8611213e04a406394bb044a49c408680830ca21d22086c611004e065425c85db01ae251c071806d0dd5031e308870b05560c8425c81370bb6035a04dc0e9033e04241ca91d5004e031c8fe80250136049408695070c21043618a82ab23aa0c6425c80d7041e176c32a847a82130e5402d41058aea06da07cc10d153502a64ae818912b100e6054828700724f0404c4039820a430401c8289051603e40ad86d5048611f42e740f981f202a40139492820b03e401c80a905120a2c013858126fa524a07cc28b22f6504c83884290c6203e4054802706e653e42e740f98e1a0a0201cc0a90072009c2bf83f3140d02a605490c101f204240938365020a009c4fc40f9824e0414013897701f221f2093c105004e049c03e909f28261a2a093c105004e049c9e18998824f041401390c10aca04261b985ce820b042401392090002006c2468027218204249048001003604141439109276a049c39a85ce824f009c01c81f10a9a1a542cc861907262592084d52d015315241448039004e00040b880a902122b3a082c027269a00043658027269a000400d8027269a123433b8671020a061a091c26d1611043e0689517260e2a24a50810f260e03440888579023202542328a56812b47fc9b0863301290466213860d2645044603e80fd0af652a4a47844f13e9043e07e801114d2255c8439022821b2a2c2ae8a8c80570094015821e80ef01dc922410995ba04242ad8aac82132b7455f84cd0212194c2ae8b0882132bcc2878b0515f64bc42da873514162a62083caad2a5a01f4081ca9d14b2226c53840ff858a2c1a07ec07d156605bc0098f6c81a310c4a8b806d032a03440368195292601b40ca89b72a2e4bfa07ad51701ea114446340f5aa2e21ea068d32514dd02fea8b92090b0901b60368f9d017e0284a8b88be811301f404440bf9f3a01b4053951702422894a508a1c80db10c41718f9c80a301ec03c80f701ea249a017c0d1005e02fc01c800f0632004402886ff0b620dac1d2806d05522e8c5878ba51a5e2dea028c0d1001e00441b5805081a300bc00292b301a100be017800f063200441bd80d306d6467408387ec817f004400780bf01da0dac03640bf8072430432f800f002203fc2e6864b1ac654a407e810314760d4c05f410397562ed45888b951716))) (q (q (ReplayFast.packedGroup 6 0x23e0178aab153a039c3c48aa480b300e4a8084b5153a015e51f832d14e253a41ba82a303e6063c0478d0080ab015431d80430da21ad4845886d204e425c1b680e080ab0ccc14d800514fe2b6455d855f037a2aa41868057065a025c526869b06f6197454a907b00aa447a02bc16f012e36aa028c5250086143c05980c90d7201440348059013e0a6c02b8103016e09bc5d4836d0385016602880690a4a010c06486b9017a1b4429385230a1e0a4402c8103016e1b8c2c4885f10a6034202bc50f249e16ec2d8836d04dd0146396824101961494021802d0da203e407b805100d202f421b809e80a3076c36885250a1e459402b887310121b8c2d885b90476050c082836f00a1041653b855f29c903e629280430da2143c07c86b5020a459431d82c306da21d44399391106a2024089850109fe108c371860722e208ea082ca4d017629fa07cc52500861b4428780d100d202cc064810b017a191ca5286b90bda220c13780730286024c24a80e681ef293453f94dd14cd03be163904281d32914520811f14790386a68829b061a0bd4602879a819f469c06040a786320dec06987d3014d0306002919d06260a6c01082b701c238f2056c3890015007e872830d0536007c9c840a1843a0dbc32387308087010c57f408f819e44fc1a5407b820a279a01dc16f06623db2016c02d00f62b7a016c02d0a4a2b04293850f02862bf40478b07017e2b7c5078b030c9e133c2c0803b02a605ac54d818315e9023e2928b0702862bf405f850f0aea283c0558b0280f700b4292807b0aea2b0426780bf060e143c04784eb0ff221cc89a8a36811f2abc5608117023a29b4002808f08e211ac056923513320a7c050816f067e24d42c740ad89a23574056408f800a38c4496898102de48d414e858f09a101ee557802d009f1604027807c805b2b7c0168aaf0af215cc29280bf060e2b04287807b160653e454d808f15e901ee267908b1f3a21cc43687f9101613ac0bb942a805b149458380bf0a1e050c2568afd141e2c0a012c02d004a04d43794009801203a407780f700f6415c2ba8519260e11040ba83af0182139c07c40099946018c3528e3d001104b6164801c8257263c8ff894282530ab415c801d1fdd033e11180ce819709ec0654127920602363c783708003000404641238002048a092c0010595018600080608197000406541218002094208cc001137504460008252821f0004362410d80021842085c0010f6504260008cc280e70004039410780020d3a081c0012a1d03f600090fe81eb000456740e780022ab206bc001160903460008adc8193000455f40bf80022c2205ec001150502de0008afa8167000458040a780020daa04fc00114d502560008a988127000451a409180022bca044c0010d9d020e000854a80fb278c76a407982be0192034c00114a100a6000854b1c7a00e42c0857b0d060674027850f0a4616c40b1827f0ba2241c03490a90052002404f404fa7260262004c18f01ce49a2000c001001100f69f2816d02162482009c45d16050046859803d2395000603c80010022024c044804f00fa1b440b78091012a029c2ae80830166004c55d92d50b7e050c2ed8f6e816710fc2df80b3023a226c79b8a750286176a059ca5716d22952053c07900fa000402780930da2157c08140958126013c03c87110c5e00e46a486d10abe041a048c0790122024a044c0d70002073c98380be8003546ca8b8095000247fc0ca807900fa024c013952d06d205bc05e80b700fa02f402780b3014e022406484350669029ea0c8811102a1fac3bc80d1014e0aec272818a81a328b4a078a308167034405980bc81a328b40648236817b0eb402d40b7957629cc512863b059902ce26784af290a0cd204ad5170aea546c1b4809503761d7204ad325012902b6002829b0b1d02860e98f96812b4d344cc407980fa29dc56a80930022025403c836d06de28a452294f114be04242b89501049101e60498095009e035c07e8079015a01f40b7856f0aca150c1b4810880f3035c008804f012a024c07e807d02de03d405e80b700f2028406883c5166a02cc5ad40f5a13e03d4346807881fb03f45ac40b780fa05bc00880d7015a01e4a8b88f501a20f145f68bc901670e24294407980fa004406b8543000202d4a098ab300f202cc05b836902fd02ce31782ec815b02fc0e7952d15b102863138355042e1adc0df8291252e1f043df87970f5208fc16080a10691025606b80ad0aea046404a8465021d02b6059836d009e01f4049838b021a427c55980ad15aa042454687bb2a5a025a086c36d00fa0e2c6168b25213e2acc60887bb20ce30bca968bbc815b0db41c5909f15660434a9680ad145a2cd43dd8b5a821b06540568b1d06a2071a059d4f11452009c049804f0022043452f8ad50212150c059410d821214a456c41099566549452f40b799ea30bc04b80b681af008c03e816f2a2e035c4a18579022100ee2c0857b07a21d4c0af803a81fb143c1934037a55a00dc15781ac811b169c56e40438086117458340438086170c5734043811a29a4a74845d160e18ec0468a6901fa2c1430e80fd15022c141ac8b0705aa293c519804301e22be42c4830d06da085c56d816f13ee15742af85f91b563db45668aab152e11dc011907b084a1974281847a81fb546c5198a9711ce) (ReplayFast.packedGroup 6 0x19040348057103e02da03ec291020e0cda03cd4e9013d01de06c804080eb085c049405382220342010c0390092014a009c0210025015632f805480e7197c07040298052004a017c02f002500e601c801280cf4aec009406586e6004a031c3d10025016632f807280a75484009405181d6004a027d2450025012e6a480128093193c00940458cbe176a021c4ad002500d6341801280671afc43984cf0dae1c142c4885510da409c85a8875102e20d430e8d59108207ac0d4808d03a100b6016804280272aec019821b002500ce56c80590025007e00f83a48027006c059803314fe0d640098aff08ba2c0c05d8a4d006a299c02a80f115962bdc1588aee806b29fc0098aff08ba2c0c368889b15b1004e0598a7f06b2004c5338291023a00d4565845d1606417c053822a806b02cc292833b032a025c0294013a34e0b840094033801e0de45818aff29d2299c51880b306be465c43987f90b8e2b2c43a897515b2157c02b814315ee35d4577401f803e034a016c03301ad007e1ba83890196016a005c04905f201c42fa4009833a012c03381e70dba007c2ba802d1c7a00242bc8027008a002c7f78f35028a00d44a880790dde08247e380b91f7606847a18129124a09d40e04035808a15d47f780091e6a051401a8579203e14b42b388592032026c43483c2809700b400485750af2159c013804502be14dc49d841308162544005901f1fde3cd480c89db03ee018a016c01f009615d42bc802702de1494287845d008600b4005901f1eda014436880970c3a1994298401f8aea012c0b780990af2009c4b0804f003d012e025852302c6079c013819d0aea15e42b3804502be143c1ba82a329d20bcc17a80650a02002c4a88813203e3fbc80c803500c7051442c404b80960e2c0ce82a309be012c1c580450012009c1bc819d0aea15e40af898f190e0be4032868312a20f0a025c0db008b04042ba819d071e0e5400e831d0096148c004804525c607143f1404582de2622020c45d017d0086010802f0052157c05484ad00ad00860108027005e00a402086010c123524a9080570abe430454d404180c600842308041005e0084022802900b60e2c39b8a9b0abe06ac02b4063808a15ec25a80f30d1a04aa022c021004e099c2bc868307a2058c104806324e6258402240639f76002c2308e9f046a2882022c07d00ad0086017802900c6011401385790d06099c0af834d0862002c0ce838b0042058c045900304123f1c7dd8247024e05a407440638862035421880630d1a3a7a031c05b03024f747b64045805e00a481180270016065432f834d23b221d443b87eb0eee266ca988063022e30147a1812d240e064c02280751fde03749064063805e00a48ec88750fd6408c79a857b090e12b49d7805709ca157c22e8ac080672c1c0198acd0aba00a2019c13315b62c1c01c803300461a0c1e88af10b6245f42af887500ae20d432781430b8a2be2019c1331c7a03fc32784ad035601dc2c087df152e067405a84e6805300a456d80d100c62acc561878915a900a603180d115b61ad4014814321d22acc56b887512ea271456a402995660344031915710ea1fac2188029006628a2031c0d1151a11744268adf00c602aca7c406380ae12d43188063004e54840c68651246a291455984d1065a101c53b8089076205ea031c063004e5482031c057096a194432591fd20fe1342020c361144100ce24384ad20a2015a010c28704ce1a0ca8090c3033606748ff816300c601e4071826900660ddc0b7401780fe0084020801706a2003c05e402181ce01fc01080f5003611742ab80be802f021c04f80c700d203b400b81210159005e04f80f7002e26ca07bc09f018e01a407680270242002a00bc27301ce1174063806901da02cc00d808706da01fc05f8093002e1c6c31085331ac616c44e385590dae015c00880b681cf01fc22e80bf0a4a036607a855d01a1031e1bd8086811f0a140618114810f117403f831901a60084091407f88ba02fc043807f06da023c18c86ff02b2003c085802f05e644b48a381d90109023e07a8319233a027c37f85b102b201fc1b6845d017e021c05b86d70b121c1400789e705e602f406486b3039a0a442d0407f9af2031c20685b100fe117405f8087016e1b5c2c48705001e0c648ce89e7017a027c064869d0d660a44231811d011e3c7478f804909c207343d140c788ba02fc04380b70dae00bc0078319233a35e405e8159013e177c101831b011f0dec034845d121a02fa043c00f0122467404f845d017e02f418c89e70126021c1b68675021501662a8886900af015c2e78379003f007c1bf80570b9d007e0738a71147e007c55783091445007e0738a9d21822aa43c1886d098a29c451f821d003e296421e8aa0803f0df400f4057953a2a8402b8a9f0aba11745574057899e039c02c8aa90c3a49fc43987f90d7e117455780e114b207cc0a684eb0a1e039c02c845d155e03840988a5906be07cc02d94f709e22aa430e927f10ee1ddc43a8817106a159c04780231e5e0cec0ca8027018e0e2c0c980570cca3c8c0a080d90e5e167c55340e1a34e0152047c1f302623cd202cc0e7153a023c54f8059150e455c436880b1542020c34d944502ca29c409594e90261016607390c100b22aba047c0e721822abc54e808f150e12d4a80803900ad)) (q (ReplayFast.packedGroup 6 0x4640484f110c251a4008401795660004279836d0da20a8c00b8ac3077e144c2668861280a2b5c2d882fd0b39005e151800102860e1c56b40158012001c52f4013800e002452f800106be015c2b0800d000a00b40038001156618ec368861d0e0620f4279887510e60db441a8817076e004c44b829113f62b1c522814115ad004e0068005005a1b440038001156620f44398809060218ec53b8001107a21d441a861d00ae205c1db87a10f2e22d4514825d0f5a09d41308213047a172c2e4866b037207549334007801a00140168009000e002e2af8056800f18ec368800110421574436902721320db40058013000e29740a18a64800f18ec000855d0da22084436902721320db400584cf10e6119c38180cd0946133c00087030da2208443980cd10120c0447688770eee1fe443a88170c76187435a800d0ace281429886670dca143c24380e505fe0c9c0ca835f029a04740c981a30872001c0b34013800223b426786d1104221b4813909910ea205c439861d0b1216e4482941d008e01741238032801700044108873101221d441a86b51562050c0528ab880130034002802d0012002a007c00d00260002004c00d000200241a6800f0052157c02b80210027020c009400f80021ad41618873101220043fc86d109e6003403994e9055a003c1df8561002a2ae40788764802b47044308513099a244ca02811b0b9617241d3400f80021ad4161887310ea205c4368a7511522ac4050804700690026a7486d1055a0004006817f022e0024039800f104221d4439886d106a1fe481391c1213229d41b6836f29a2523401a400982fe53a4186800d000200a400f805b0aba00249348359005629d2007d4e914e60034000807315622894184835714820efc00a400b800253a4542835929d22a141868ac100022b7c26788db11be0ab40068567238621d4436816f286a00ec51b8797102e202c09c946d282e037c6d58f590046020c31582170bde108420f805705320a5c0288f690e7601bc8aa87b10fde0c0c02f849a800b003c0068001002e0014005807b0075002e00b816f000a0ab40058001005e006c56a8a77156645f4196887510da00c441a90270b660ce200dc55d001a000453a816900f63db200bc00b000200bc30e80170032006c0008ad514ee2acc561858703ad006e0138001005e15740128a7515620b0c14880df10d9005e0ee8a6c801700348d38525000225a419d805b0336067400e838b010a01c437f82030d3a002a006c45d001a2b0422e800d007200f457e801b15be005c583854f01822b4201ec45d001a2b7c2cd8673003500e6006845d0033006456f403594ba290c0788ac88063297c56b80f1148900960008a7506a6297200ac0f11571003600694e9002a027453b40158036000400a81190aa6291405d82d500622b6a00ac00106b20054017837b001a0c3400d872d007200f4321802529a2020401a403d800202748f28ada807300340788038806b21d441a81cd0e5a190436b85a5078e173c159804d04ca0314035803c802b003400d80150aae154c0678ac2802b0034000872d00aa0932006c001006a1b04006809d002a043c53b87170dd221d45228975249e28a42d891c915a900c630e802e802b006c01c8001006a1b04006810d0e2e21b4813855900ae42d41b68875106a21cc36b86410b120274396870314ee28a43218291245a18ac10b8855148a206c265865d082a00f411082250062005423d4031878e0f6c2d280b1006207340514015890e190436b803d0cba000401a86c1003614149de850d0a1e055448c825901861d5c00a82cf032a03bc1cd403d8cba00f428284850a1a11ec0aa8919002a0764057403d8cba0f1c1ec85a5039a02ba01cc09d15ad00de1af8000801b1cb42e78001006a006c8cc887310121cb404e8a2905460dd4006814315ae00dc366838700ca2acc098806d1a7e013c5464037800200d48cc8a2910ea25d4017843b15a900d600d855314bd009e2398000802f006c00080fb15e90046949800188ba00040138069006a53a403b8125008201fc00b80d70da200440a180b7013e1aec04982a3212e0db406893f705f604d40268039007a01243108059021200da01ec07d2836120404a84870a7e010a01cc135007217ac85040398c1608a401f8304804f00d4a748077008201fc00b80d70da2004403e8131212e0db486a808f27ee42a401380c50bd601ac01e850d0de6149c39c4027811e435488d865d220a506c0138083292500d622e8001006a01dc020801701ae1b4403f8011212e042c40f806102de01640228f6e806b010400b80d70da201fc0089097021601f41b6803901a20444021804b006a018c134894b00cd004600880bd00f2014c4418975012600e403a80350b624724048407d81fa010203ac04101fa014c22e80430001014e00880bd054622044048883106a005c06b8053070209c405b945f039a0bcc17e94e928b21aec04f40539106205c03b8017008201a404987ad0b6201648e580528023220c40b80410652034403e807500d2042c2af8057012601dc00b87ad0022016203ec0d1010e21fc40680410abe015c06480412832154c04a8021003501d603a8087065221fc3de8883106a005c06b804106f601f404f80f129a202dc0e694c30121021e194806080ff01dc02086470c8a) (ReplayFast.packedGroup 2 0x22e800d000a00040148003000e008400540078002003c00140018002000e00480188003000430e800d000a00b435a85670da218ec003801308ce005401b883d10ea21cc41a8817100220245598301002e29dc44b8291148a00442b18ac31032050c56b85b928b2507412a86670d1e0bfc07283f10005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29184 : (runProg 6 (evenMask 217) (s29184,get4 s29184 0) p29184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z284 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h114 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29184 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R Z7768 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z4683 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5409,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6546,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R (R Z4976 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2027 u111 111),(R Z5717 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2909 u128 128),Z6821,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4165 u86 86) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1410,(R (R Z5052 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2224,(R Z5831 u109 109),Z2224,Z2224⟩,⟨Z3105,Z7097,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z660 14),(R Z4481 u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1590 91),(R Z5225 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6178,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3486,(R (R Z7443 u64 64) u128 128),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7842 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R Z5544 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),Z6634,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R (R Z4081 u15 15) u79 79) u106 106),Z228,Z228⟩,⟨(R u121 Z1271 121),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5742 u114 114),Z2056,Z2056⟩,⟨(R u121 Z2933 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4222 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1435,(R Z5087 u86 86),Z1435,Z1435⟩,⟨Z2268,Z5865,Z2268,Z2268⟩,⟨Z3204,(R Z7141 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z814 1),Z4526,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5291 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2635,Z6274,Z2635,Z2635⟩,⟨Z3540,(R (R Z7500 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1129,Z1129⟩,⟨(R Z1949 u46 46),(R Z5576 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z310,(R (R (R Z4100 u15 15) u79 79) u114 114),Z310,Z310⟩,⟨Z1313,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1313,Z1313⟩,⟨Z2078,(R (R Z5778 u106 106) u114 114),Z2078,Z2078⟩,⟨(R u57 Z2953 57),Z7009,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4284 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R (R Z5140 u86 86) u109 109),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z6006,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3327,(R (R Z7282 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z885,(R Z4577 u106 106),Z885,Z885⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5334 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2678,Z6342,Z2678,Z2678⟩,⟨Z3594,(R (R Z7587 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,(R (R Z4945 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1974,(R Z5687 u114 114),Z1974,Z1974⟩,⟨Z2865,Z6768,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4120 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1339,Z1339⟩,⟨Z2138,Z5801,Z2138,Z2138⟩,⟨Z3072,(R Z7064 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z592 68),(R Z4382 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1520 14),(R Z5176 u86 86),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u47 Z2418 47),Z6110,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3386,(R Z7366 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z958 91),(R Z4637 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R Z5381 u106 106),Z1813,Z1813⟩,⟨(R Z2716 u114 114),Z6418,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3651,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7806,(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z4702,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z5416,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2032,Z5722,Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4177 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5056 u15 15) u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2239 u123 123),(R Z5838 u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7116,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4489 u114 114),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1634 96),(R Z5250 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6226,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3496,(R Z7457 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4913 u15 15) u79 79) u86 86) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),Z6654,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,(R (R Z4085 u15 15) u79 79),Z251,Z251⟩,⟨(R u121 Z1279 121),(R (R Z5008 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5751,Z2061,Z2061⟩,⟨(R u121 Z2941 121),Z6904,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4246,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,(R (R Z5109 u86 86) u114 114),Z1447,Z1447⟩,⟨Z2276,Z5872,Z2276,Z2276⟩,⟨(R Z3208 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z825 1),Z4550,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R Z5299 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6290 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3566,(R (R Z7511 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1135,Z1135⟩,⟨Z1954,Z5586,Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6732,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4106 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1326,(R (R Z5024 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2082,(R Z5783 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2973 121),(R Z7018 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4290 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6028 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3341,(R Z7303 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z4586 u106 106),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1771,(R Z5355 u109 109),Z1771,Z1771⟩,⟨Z2683,Z6354,Z2683,Z2683⟩,⟨Z3608,(R (R Z7642 u64 64) u128 128),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R (R Z4949 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1978,(R Z5693 u114 114),Z1978,Z1978⟩,⟨(R Z2881 u64 64),Z6777,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4133 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1373 91),(R (R Z5040 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2158 u46 46),Z5815,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3076,Z7071,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z609 14),Z4394,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1539 96),(R Z5183 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2459 47),Z6130,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3424,(R (R Z7387 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z973 4),(R Z4646 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5390 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,(R (R Z7711 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7819 u46 46),(R u1 Z17 1)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z5524 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4058 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R (R Z5726 u109 109) u114 114),Z2042,Z2042⟩,⟨(R u57 Z2921 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4187 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1423 91),(R Z5071 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2243,Z5843,Z2243,Z2243⟩,⟨Z3158,(R Z7124 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4498,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 Z1640 96),Z5267,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2576,Z6238,Z2576,Z2576⟩,⟨Z3505,(R (R Z7467 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1082,Z1082⟩,⟨Z1924,(R Z5564 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4089 u15 15) u79 79) u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1291,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨Z2066,(R (R (R Z5762 u106 106) u109 109) u114 114),Z2066,Z2066⟩,⟨(R (R u121 Z2945 121) u123 123),Z6940,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z523,Z4265,Z523,Z523⟩,⟨Z1469,(R (R Z5128 u86 86) u106 106),Z1469,Z1469⟩,⟨(R Z2289 u106 106),Z5966,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3233 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4558 u106 106) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6302,Z2666,Z2666⟩,⟨Z3581,Z7525,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z4935 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1964,(R Z5663 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2836 117),Z6737,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,(R (R Z4111 u15 15) u79 79),Z334,Z334⟩,⟨Z1331,(R (R Z5028 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u57 Z2091 57),(R Z5789 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3000 57),(R Z7027 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4301,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1506 14),(R (R Z5157 u86 86) u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u47 Z2403 47),Z6046,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3355,(R (R Z7319 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z938 u27 27),Z4609,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R Z5363 u106 106),Z1789,Z1789⟩,⟨Z2699,Z6372,Z2699,Z2699⟩,⟨Z3620,(R Z7663 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R (R Z4968 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u47 Z1986 47),Z5698,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2895,Z6785,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),(R Z4144 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2189,(R Z5822 u109 109),Z2189,Z2189⟩,⟨Z3093,(R (R Z7081 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4409,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5189 u86 86),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6146,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩,⟨⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5396 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,(R (R Z7732 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1033 53),Z4732,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),Z5531,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6623,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4068 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),(R (R Z5000 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2050,(R Z5732 u114 114),Z2050,Z2050⟩,⟨(R u57 Z2928 57),(R Z6870 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4198,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5078 u86 86) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2258,(R Z5853 u114 114),Z2258,Z2258⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7133 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4510,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5283,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,Z6254,Z2585,Z2585⟩,⟨Z3533,(R (R Z7478 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z4921 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z284,(R (R Z4094 u15 15) u79 79),Z284,Z284⟩,⟨Z1302,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2072,(R Z5773 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2949 57),Z6976,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z546,(R Z4274 u106 106),Z546,Z546⟩,⟨Z1473,(R Z5133 u86 86),Z1473,Z1473⟩,⟨Z2293,Z5986,Z2293,Z2293⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7187 u64 64) u128 128),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z869,(R (R Z4566 u106 106) u114 114),Z869,Z869⟩,⟨Z1729,(R Z5330 u106 106),Z1729,Z1729⟩,⟨Z2671,Z6322,Z2671,Z2671⟩,⟨Z3586,(R Z7562 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,(R (R Z4941 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1970,(R (R Z5681 u109 109) u114 114),Z1970,Z1970⟩,⟨(R u117 Z2846 117),Z6746,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4116 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1335,Z1335⟩,⟨(R u57 Z2102 57),(R Z5794 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4373,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),(R (R (R Z5166 u86 86) u109 109) u114 114),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u47 Z2409 47),Z6094,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3373,(R (R Z7352 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z948 91),(R Z4622 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R (R Z5376 u106 106) u114 114),Z1796,Z1796⟩,⟨Z2710,(R (R Z6398 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3644,(R Z7674 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1192,(R (R Z4972 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2010,Z5704,Z2010,Z2010⟩,⟨Z2904,Z6796,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R Z4154 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5048 u15 15) u79 79),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u47 Z2207 47),(R (R Z5826 u109 109) u114 114),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7090,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4418,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1583 96),(R Z5200 u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2498,Z6162,Z2498,Z2498⟩,⟨Z3458,Z7428,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z989 4),(R Z4678 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5404 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z6526,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R (R Z7753 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),(R Z4690 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z5411,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6550,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2028 u111 111),Z5718,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2910 u128 128),Z6827,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4166 u86 86) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5053 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2230,(R Z5834 u109 109),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7106 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4482 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u91 Z1592 91),(R Z5229 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6206,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3489,Z7445,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R Z5547 u106 106),Z1893,Z1893⟩,⟨(R u53 Z2758 53),(R Z6638 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z230 14),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5005 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2057,Z5744,Z2057,Z2057⟩,⟨(R u121 Z2934 121),(R Z6897 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4230 u114 114),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1436,(R Z5103 u86 86),Z1436,Z1436⟩,⟨Z2273,Z5867,Z2273,Z2273⟩,⟨(R Z3205 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4532 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5292 u114 114),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2637,(R Z6278 u46 46),Z2637,Z2637⟩,⟨Z3548,Z7502,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1130,(R (R Z4928 u15 15) u79 79),Z1130,Z1130⟩,⟨(R Z1950 u46 46),Z5582,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2818 53),Z6716,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,(R (R Z4101 u15 15) u79 79),Z317,Z317⟩,⟨Z1314,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1314,Z1314⟩,⟨Z2079,(R Z5779 u106 106),Z2079,Z2079⟩,⟨(R u57 Z2954 57),Z7010,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4285,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z5142 u86 86) u114 114),Z1495,Z1495⟩,⟨Z2388,Z6010,Z2388,Z2388⟩,⟨Z3331,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z888,(R Z4578 u106 106),Z888,Z888⟩,⟨(R (R Z1763 u106 106) u114 114),Z5336,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2679,(R (R Z6346 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3595,(R (R Z7596 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1165,Z1165⟩,⟨Z1975,Z5689,Z1975,Z1975⟩,⟨Z2869,Z6769,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z352 4),(R Z4122 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,(R (R Z5037 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2145,(R Z5806 u114 114),Z2145,Z2145⟩,⟨(R Z3073 u64 64),Z7066,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z595,(R Z4384 u106 106),Z595,Z595⟩,⟨(R u96 Z1527 96),(R Z5177 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 (R Z2423 u15 15) 47),Z6114,(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3390,(R (R Z7376 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z961 91),(R Z4638 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,(R Z5382 u109 109),Z1814,Z1814⟩,⟨Z2717,Z6422,Z2717,Z2717⟩,⟨Z3665,(R (R Z7687 u64 64) u128 128),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R (R Z7807 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z4706,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5417,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1228 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2033,Z5723,Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z6840,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4178 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R Z5057 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5839 u114 114),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4490 u114 114),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 Z1635 96),Z5256,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7460 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4914 u15 15) u79 79) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1909 117),Z5555,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R Z6658 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z258,(R (R Z4086 u15 15) u79 79),Z258,Z258⟩,⟨(R u121 Z1280 121),(R (R Z5009 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,Z5752,Z2062,Z2062⟩,⟨(R u121 Z2942 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1448,(R Z5111 u86 86),Z1448,Z1448⟩,⟨Z2278,Z5954,Z2278,Z2278⟩,⟨Z3209,(R Z7159 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z833,Z4551,Z833,Z833⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u123 123),(R (R Z6292 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z4932 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1959,Z5656,Z1959,Z1959⟩,⟨(R u117 Z2833 117),Z6733,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z330,(R (R Z4108 u15 15) u79 79),Z330,Z330⟩,⟨Z1327,(R (R Z5025 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2083,(R Z5785 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2976 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4291 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R (R Z5152 u86 86) u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6030,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3351,(R (R Z7306 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z4596,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1782,Z5356,Z1782,Z1782⟩,⟨Z2684,Z6358,Z2684,Z2684⟩,⟨Z3609,Z7644,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R (R Z4950 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u47 Z1982 47),(R Z5694 u114 114),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2883 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4134 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1375 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2159 u46 46),Z5816,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3077 u64 64),Z7072,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4397 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5184 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 Z2461 47),Z6134,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3425,(R (R Z7391 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z976 4),(R Z4650 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R Z5391 u109 109) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R Z7723 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7821,(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z4718,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z6602,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4060 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1244 57),(R (R Z4997 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,(R Z5729 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z6861,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4188 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1424 91),(R Z5072 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2245,Z5846,Z2245,Z2245⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4501,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 Z1643 96),(R Z5270 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,Z6246,Z2581,Z2581⟩,⟨Z3527,Z7468,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1087,Z1087⟩,⟨Z1925,(R Z5565 u109 109),Z1925,Z1925⟩,⟨(R u117 Z2787 117),(R Z6674 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4090 u15 15) u79 79) u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1296,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1296,Z1296⟩,⟨Z2067,(R (R Z5765 u106 106) u109 109),Z2067,Z2067⟩,⟨Z2946,(R (R Z6945 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z529 91),Z4266,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1470,(R Z5129 u86 86),Z1470,Z1470⟩,⟨(R Z2290 u106 106),Z5970,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7168 u46 46),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4561 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨Z2667,Z6306,Z2667,Z2667⟩,⟨Z3582,(R (R Z7530 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1152,(R (R Z4936 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1965,(R (R Z5664 u106 106) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z6738,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4112 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1332,(R (R (R Z5029 u15 15) u79 79) u109 109),Z1332,Z1332⟩,⟨(R u57 Z2093 57),(R (R Z5790 u109 109) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3001 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4302,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5158 u86 86),Z1507,Z1507⟩,⟨(R u47 Z2404 47),Z6050,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3357,Z7338,Z3357,Z3357⟩⟩,⟨⟨Z940,Z4612,Z940,Z940⟩,⟨Z1790,Z5371,Z1790,Z1790⟩,⟨Z2700,Z6374,Z2700,Z2700⟩,⟨Z3633,Z7665,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨(R u47 Z1995 47),Z5699,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2897,(R Z6789 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z373 68),(R Z4146 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5045 u15 15) u79 79) u114 114),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u47 Z2194 47),(R (R Z5823 u109 109) u114 114),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3094,Z7085,Z3094,Z3094⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4410,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5191 u86 86),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3451,Z7401,Z3451,Z3451⟩⟩,⟨⟨(R u4 Z984 4),(R Z4674 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5397 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3692,(R (R Z7740 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7832 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1885 53),Z5541,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4074 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5001 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2052,Z5737,Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4206,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1429 91),(R Z5079 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2264,(R Z5856 u114 114),Z2264,Z2264⟩,⟨(R Z3183 u46 46),(R (R Z7136 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4514 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1653 96),Z5284,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2613,Z6258,Z2613,Z2613⟩,⟨Z3534,(R (R Z7482 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3805,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R (R Z4923 u15 15) u79 79),Z1098,Z1098⟩,⟨(R Z1945 u46 46),Z5571,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4096 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1305,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1305,Z1305⟩,⟨Z2073,(R (R Z5774 u106 106) u114 114),Z2073,Z2073⟩,⟨(R u57 Z2950 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4275 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1475,(R Z5137 u86 86),Z1475,Z1475⟩,⟨(R Z2294 u106 106),Z5990,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3317,(R (R Z7201 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z873,(R Z4570 u106 106),Z873,Z873⟩,⟨Z1734,Z5331,Z1734,Z1734⟩,⟨Z2674,Z6326,Z2674,Z2674⟩,⟨Z3589,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1160,Z1160⟩,⟨Z1971,(R Z5684 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4117 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1336,Z1336⟩,⟨(R u121 Z2123 121),(R Z5795 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7053,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4374,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1517 14),(R (R Z5168 u86 86) u109 109),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u47 Z2412 47),(R (R Z6098 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3382,Z7357,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4625 u109 109) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1802,(R Z5377 u106 106),Z1802,Z1802⟩,⟨(R Z2713 u114 114),(R (R Z6400 u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3645,(R (R Z7677 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1195,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1195,Z1195⟩,⟨(R Z2024 u111 111),(R Z5708 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2906 u128 128),(R Z6802 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4157 u86 86) u109 109),Z384,Z384⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5049 u15 15) u79 79),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2213,(R (R Z5827 u109 109) u114 114),Z2213,Z2213⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7091 u46 46),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z655 14),Z4470,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5201,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6165 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3469,(R (R Z7433 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z990 4),(R Z4679 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z5405 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,(R (R Z7758 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,Z7797,(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4692 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5412,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6554 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2029 u111 111),(R Z5719 u114 114),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2911 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4170 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5054 u15 15) u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5836 u109 109),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7108,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4486,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1594,Z5233,Z1594,Z1594⟩,⟨(R Z2506 u128 128),Z6214,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3493,(R Z7449 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z5548 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z242 14),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2058,Z5746,Z2058,Z2058⟩,⟨(R u121 Z2939 121),Z6899,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4238,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1438 96),(R (R Z5107 u86 86) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z5868,Z2274,Z2274⟩,⟨(R Z3206 u128 128),Z7150,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4542,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5296,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2639,Z6286,Z2639,Z2639⟩,⟨Z3550,(R Z7508 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1131,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1131,Z1131⟩,⟨Z1951,Z5583,Z1951,Z1951⟩,⟨(R u53 Z2820 53),Z6719,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z323,(R (R Z4102 u15 15) u79 79),Z323,Z323⟩,⟨Z1319,(R (R Z5022 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2080,(R Z5780 u106 106),Z2080,Z2080⟩,⟨(R u57 Z2955 57),Z7014,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4286,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5146 u86 86),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u109 109),Z6022,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3333,(R (R Z7292 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4579 u106 106),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5339,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2680,(R (R Z6348 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3596,Z7610,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3862,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1167,(R (R Z4947 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1976,Z5691,Z1976,Z1976⟩,⟨Z2878,Z6774,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R Z4125 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1368 91),(R (R Z5038 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨(R Z3074 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z599,(R Z4389 u109 109),Z599,Z599⟩,⟨(R u96 Z1530 96),(R (R Z5179 u86 86) u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 (R Z2425 u15 15) 47),Z6122,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3413,(R Z7379 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z966,(R Z4642 u109 109),Z966,Z966⟩,⟨Z1815,Z5383,Z1815,Z1815⟩,⟨(R Z2718 u114 114),(R Z6434 u46 46),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3668,Z7691,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),Z4707,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z5522 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z199,(R (R Z4054 u15 15) u79 79),Z199,Z199⟩,⟨(R Z1231 u86 86),(R (R (R Z4994 u15 15) u79 79) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2038,Z5724,Z2038,Z2038⟩,⟨(R u57 Z2918 57),(R Z6844 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5063 u86 86) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5841 u114 114),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7118,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4494,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1637 96),Z5257,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6232 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7461,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),Z1077,Z1077⟩,⟨(R u117 Z1913 117),(R (R Z5560 u109 109) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z6666,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4087 u15 15) u79 79),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1288,(R (R Z5010 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2064,(R (R Z5755 u106 106) u114 114),Z2064,Z2064⟩,⟨(R u121 Z2943 121),(R Z6928 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4257,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1450,(R Z5112 u86 86),Z1450,Z1450⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),(R Z4554 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5302 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u123 123),Z6294,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3569,(R Z7518 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,(R (R Z4933 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1961,(R Z5657 u114 114),Z1961,Z1961⟩,⟨(R u117 Z2834 117),Z6734,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4109 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1328,(R (R Z5026 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u57 Z2086 57),(R Z5787 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),(R Z7023 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4294,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R (R Z5154 u86 86) u106 106),Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),Z6038,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,Z7310,Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4600 u114 114),Z917,Z917⟩,⟨Z1787,(R Z5357 u114 114),Z1787,Z1787⟩,⟨Z2697,Z6362,Z2697,Z2697⟩,⟨Z3610,Z7650,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R (R Z4951 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1984,(R Z5695 u114 114),Z1984,Z1984⟩,⟨Z2891,Z6781,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),(R Z4141 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2161 u46 46),(R (R Z5817 u109 109) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3078 u64 64),Z7074,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4398 u114 114),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1553,(R Z5186 u86 86),Z1553,Z1553⟩,⟨(R u47 Z2463 47),Z6140,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3427,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z978 4),(R Z4652 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5393 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6453,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,(R Z7728 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R (R Z7822 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u53 Z1030 53),Z4726,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R Z5526 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z6606,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4065 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1245 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2046,(R Z5730 u109 109),Z2046,Z2046⟩,⟨(R u57 Z2926 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,Z4190,Z436,Z436⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5076 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2254,Z5849,Z2254,Z2254⟩,⟨(R Z3180 u64 64),Z7129,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z5275 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,Z6250,Z2582,Z2582⟩,⟨Z3530,Z7472,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1088,Z1088⟩,⟨Z1928,(R Z5566 u114 114),Z1928,Z1928⟩,⟨(R (R Z2805 u86 86) u114 114),Z6682,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4091 u15 15) u79 79) u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1299,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨Z2070,(R (R Z5767 u106 106) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2947 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4270,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1471,(R (R Z5130 u86 86) u109 109),Z1471,Z1471⟩,⟨(R Z2291 u106 106),Z5974,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z859,(R Z4562 u106 106),Z859,Z859⟩,⟨Z1720,Z5312,Z1720,Z1720⟩,⟨Z2668,Z6310,Z2668,Z2668⟩,⟨Z3583,(R (R Z7538 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,(R (R Z4938 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1966,(R Z5671 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z6740,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4113 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1333,(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114),Z1333,Z1333⟩,⟨(R u57 Z2095 57),(R Z5792 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4306,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R (R Z5159 u86 86) u114 114),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u47 Z2406 47),Z6062,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3359,(R (R Z7342 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z941 u27 27),Z4616,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1791,(R Z5373 u106 106),Z1791,Z1791⟩,⟨Z2701,(R Z6386 u46 46),Z2701,Z2701⟩,⟨Z3635,(R (R Z7666 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,(R (R Z4970 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2007,Z5701,Z2007,Z2007⟩,⟨Z2898,(R (R Z6792 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4149 u86 86) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5046 u15 15) u79 79) u114 114),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u47 Z2196 47),(R (R Z5824 u109 109) u114 114),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3098,Z7087,Z3098,Z3098⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4414,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5192 u86 86),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2493,(R Z6153 u46 46),Z2493,Z2493⟩,⟨Z3454,(R (R Z7410 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z986 4),(R Z4676 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,Z7746,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7836 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1887 53),(R Z5542 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4078 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z5739 u114 114),Z2053,Z2053⟩,⟨(R u121 Z2931 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4214 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1431 96),(R (R Z5080 u86 86) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2266,(R Z5861 u114 114),Z2266,Z2266⟩,⟨(R (R Z3184 u46 46) u64 64),Z7137,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4520,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5286 u109 109) u114 114),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2623,Z6266,Z2623,Z2623⟩,⟨Z3536,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z4925 u15 15) u79 79),Z1100,Z1100⟩,⟨(R Z1946 u46 46),(R Z5572 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2809 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1310,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1310,Z1310⟩,⟨Z2076,(R (R Z5775 u106 106) u114 114),Z2076,Z2076⟩,⟨(R u57 Z2951 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4281 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,(R (R Z5138 u86 86) u106 106),Z1476,Z1476⟩,⟨(R u47 Z2306 47),Z6000,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3319,(R (R Z7237 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z875,(R Z4573 u106 106),Z875,Z875⟩,⟨Z1735,(R Z5332 u109 109),Z1735,Z1735⟩,⟨Z2675,Z6330,Z2675,Z2675⟩,⟨Z3591,(R (R Z7566 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,(R (R Z4943 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1972,(R Z5685 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2848 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4118 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1337,Z1337⟩,⟨(R u121 Z2125 121),(R Z5796 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z7057,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),Z4377,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1518,(R (R Z5169 u86 86) u109 109),Z1518,Z1518⟩,⟨(R u47 Z2413 47),(R (R Z6100 u64 64) u128 128),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3384,(R Z7358 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4627 u109 109) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R Z5378 u106 106),Z1805,Z1805⟩,⟨(R Z2714 u114 114),Z6402,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3647,(R (R Z7681 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1198,(R (R Z4974 u15 15) u79 79),Z1198,Z1198⟩,⟨(R Z2025 u111 111),(R Z5713 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2907 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4158 u86 86) u109 109),Z387,Z387⟩,⟨Z1394,(R (R Z5050 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2217,(R Z5829 u109 109),Z2217,Z2217⟩,⟨(R Z3102 u123 123),Z7093,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4473 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5206,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2502 u111 111),(R (R Z6166 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3471,Z7434,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z999 68),(R Z4681 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5407 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R (R Z7762 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R (R Z7802 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z5413,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6562,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4049 u15 15) u79 79) u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),(R (R Z4991 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6829,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4174 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),(R (R Z5055 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5837 u109 109),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4488,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1633 96),Z5234,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R (R Z7452 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5550 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5007 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2059,Z5749,Z2059,Z2059⟩,⟨(R u121 Z2940 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4242,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1439 96),(R Z5108 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z5871,Z2275,Z2275⟩,⟨(R Z3207 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4546,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5298 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R (R Z6289 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z4930 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1952,Z5585,Z1952,Z1952⟩,⟨(R u53 Z2821 53),(R Z6727 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4104 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1325,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1325,Z1325⟩,⟨Z2081,(R Z5782 u106 106),Z2081,Z2081⟩,⟨(R u57 Z2956 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4289 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5147 u86 86),Z1497,Z1497⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6026 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3337,Z7297,Z3337,Z3337⟩⟩,⟨⟨(R Z914 u114 114),(R Z4582 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1765,Z5354,Z1765,Z1765⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3606,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R (R Z4948 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1977,Z5692,Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z6775 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4126 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1370 91),(R (R Z5039 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2157 u46 46),Z5813,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3075 u64 64),Z7068,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z607 14),Z4393,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1533,(R (R Z5182 u86 86) u114 114),Z1533,Z1533⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨Z3422,(R Z7384 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z970,(R Z4644 u109 109),Z970,Z970⟩,⟨Z1816,(R Z5384 u114 114),Z1816,Z1816⟩,⟨(R u53 Z2722 53),Z6442,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3671,(R (R Z7696 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R (R Z7817 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z4708,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5523,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6594,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4056 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z4995 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2040,(R Z5725 u109 109),Z2040,Z2040⟩,⟨(R u57 Z2920 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4186 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1422 91),(R Z5066 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2242,(R Z5842 u114 114),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7122,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4497,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1638 96),Z5266,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7466,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1079,Z1079⟩,⟨(R Z1919 u109 109),(R Z5562 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2781 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4088 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1290,(R (R Z5011 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2065,(R Z5760 u106 106),Z2065,Z2065⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4258,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1459,(R Z5114 u86 86),Z1459,Z1459⟩,⟨Z2287,Z5962,Z2287,Z2287⟩,⟨(R u47 Z3230 47),(R (R Z7162 u64 64) u128 128),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4557 u106 106) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u123 123),Z6298,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3570,(R (R Z7521 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R Z4934 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1963,Z5659,Z1963,Z1963⟩,⟨(R u117 Z2835 117),Z6736,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4110 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1330,(R (R Z5027 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u57 Z2089 57),(R Z5788 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2998 u106 106) u114 114),(R (R Z7026 u64 64) u128 128),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z574 68),Z4298,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R (R Z5156 u86 86) u106 106),Z1505,Z1505⟩,⟨(R u47 Z2402 47),Z6042,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3353,Z7318,Z3353,Z3353⟩⟩,⟨⟨Z930,Z4604,Z930,Z930⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨Z2698,Z6370,Z2698,Z2698⟩,⟨Z3613,(R (R Z7651 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R Z4967 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u47 Z1985 47),(R Z5697 u114 114),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2892,Z6783,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),(R Z4142 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2162 u46 46),(R Z5821 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3092,(R Z7078 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4406,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1568,(R Z5188 u86 86),Z1568,Z1568⟩,⟨Z2472,Z6142,Z2472,Z2472⟩,⟨Z3428,(R (R Z7397 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z980 4),Z4666,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5394 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3689,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R (R Z7826 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z4730,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5528,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z6622,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4066 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),(R (R Z4999 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,(R Z5731 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2927 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4197,Z440,Z440⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5077 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2256,Z5852,Z2256,Z2256⟩,⟨(R (R Z3181 u46 46) u64 64),Z7131,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4506,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u96 Z1646 96),(R Z5276 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2583,Z6253,Z2583,Z2583⟩,⟨Z3531,(R (R Z7473 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1090,Z1090⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨Z2806,(R (R Z6686 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z281,(R (R (R Z4092 u15 15) u79 79) u109 109),Z281,Z281⟩,⟨Z1300,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1300,Z1300⟩,⟨Z2071,(R Z5770 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2948 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4273 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1472,(R (R Z5132 u86 86) u114 114),Z1472,Z1472⟩,⟨(R Z2292 u106 106),Z5978,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z7172 u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z864,(R (R Z4565 u106 106) u114 114),Z864,Z864⟩,⟨Z1726,Z5328,Z1726,Z1726⟩,⟨Z2670,Z6314,Z2670,Z2670⟩,⟨Z3585,(R (R Z7545 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1156,(R (R Z4940 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1968,(R Z5680 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R Z6744 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4114 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1334,Z1334⟩,⟨(R u57 Z2100 57),(R Z5793 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R Z5164 u86 86),Z1509,Z1509⟩,⟨(R u47 Z2407 47),Z6078,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3368,Z7343,Z3368,Z3368⟩⟩,⟨⟨(R Z942 u27 27),Z4619,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1793,(R (R Z5374 u106 106) u109 109),Z1793,Z1793⟩,⟨Z2709,Z6394,Z2709,Z2709⟩,⟨Z3642,(R (R Z7672 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1189,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1189,Z1189⟩,⟨Z2009,Z5702,Z2009,Z2009⟩,⟨Z2901,Z6794,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4150 u86 86) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5047 u15 15) u79 79),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2198,(R (R Z5825 u109 109) u114 114),Z2198,Z2198⟩,⟨(R (R Z3099 u123 123) u128 128),Z7089,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z4417,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1581 96),Z5194,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2495,(R Z6154 u46 46),Z2495,Z2495⟩,⟨Z3456,Z7413,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z987 4),(R Z4677 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5403 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3707,(R (R Z7747 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1888 53),(R (R Z5543 u106 106) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6630,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4080 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R (R Z5003 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5740 u114 114),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,Z4220,Z464,Z464⟩,⟨(R u96 Z1433 96),(R Z5084 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,(R Z5862 u114 114),Z2267,Z2267⟩,⟨Z3203,Z7140,Z3203,Z3203⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4522 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5290 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2634,Z6270,Z2634,Z2634⟩,⟨Z3538,(R (R Z7488 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R Z4926 u15 15) u79 79),Z1101,Z1101⟩,⟨(R Z1948 u46 46),(R Z5573 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1311,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1311,Z1311⟩,⟨Z2077,(R (R Z5776 u106 106) u114 114),Z2077,Z2077⟩,⟨(R u57 Z2952 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4282 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z5139 u86 86),Z1479,Z1479⟩,⟨(R u47 Z2310 47),Z6002,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3321,(R (R Z7256 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z882,(R Z4574 u106 106),Z882,Z882⟩,⟨(R Z1760 u106 106),Z5333,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,(R Z6334 u46 46),Z2677,Z2677⟩,⟨Z3593,(R (R Z7577 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1162,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1162,Z1162⟩,⟨Z1973,(R Z5686 u109 109),Z1973,Z1973⟩,⟨Z2859,Z6764,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4119 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,(R (R (R Z5035 u15 15) u79 79) u109 109),Z1338,Z1338⟩,⟨(R (R Z2131 u106 106) u109 109),Z5800,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3062,Z7058,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z590 68),(R Z4381 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1519 14),(R (R Z5171 u86 86) u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u47 Z2415 47),Z6106,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3385,(R (R Z7361 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z956,(R Z4633 u109 109),Z956,Z956⟩,⟨Z1808,(R Z5379 u106 106),Z1808,Z1808⟩,⟨(R Z2715 u114 114),Z6410,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3649,(R Z7683 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,(R Z5716 u106 106),Z2026,Z2026⟩,⟨Z2908,Z6808,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1409,(R (R Z5051 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2219,(R Z5830 u109 109),Z2219,Z2219⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4474 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1588 96),Z5207,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6168 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3472,(R Z7440 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4682 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z5408,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6542,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3715,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29184 ok29184)

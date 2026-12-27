import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 7010438366023221690382) (lf 90117)) (node (lf 15369281699) (lf 1135020364855738446) (lf 118759872987196) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 112161863598126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 1022399588180606988) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3408225) (lf 6936696429023057936404) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1035922479140667420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920480632667160590) (lf 138546787336246) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 1130507970409906202) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 229381) (lf 990895282181341206) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1135030259721961500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 131955220676686) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1022435875017654328) (lf 8523800679) (lf 8523800679))) (node (node (lf 12483518602) (lf 9060384822) (lf 96767761055776) (lf 12483518602)) (node (lf 9224218816401005428890) (lf 1135020364117164062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401054597152) (lf 1080977167783460942) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3178821) (lf 7010483402019495477262) (lf 1204359)) (node (lf 2751782949) (lf 1026938369496236039) (lf 14765719640) (lf 2751782949)) (node (lf 14027399367) (lf 8412643134799017001006) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1022398488803180558) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 101165002326036) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1080966172666970140) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 131953878499386) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367650955440) (lf 1022424878290599968) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182728842672787832836) (lf 138547525812252) (lf 7231844337501482516506) (lf 10182728842672787832836)) (node (lf 12685090965) (lf 1144008871808172062) (lf 12685090965) (lf 12685090965)) (node (lf 9076770979996205891734) (lf 126458199326806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 1022431477373730878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478020865789331144716) (lf 1116994971095728186) (lf 7969885240535582031904) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 131948912263198) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 131948912263252) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 7969687071156861091852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3408207) (lf 103363622961166) (lf 1613957)) (node (lf 15637749925) (lf 1035953267547095140) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1135009369000722486) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1022408384810631188) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 3539315) (lf 127553281785876) (lf 96216999387275)) (node (lf 105015240155279) (lf 1008918473160097820) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595529) (lf 1080966172667183162) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 1022435873675477028) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 125353386082334) (lf 101165404979226) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 139646432886814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930329) (lf 138553498501216) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121530463204868280) (lf 1022435876628267088) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1318945) (lf 15033475168) (lf 96768163708966) (lf 1318945)) (node (lf 13356277955) (lf 1135043453861691422) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 1135039055815114836) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326231) (lf 7674638245168773726220) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3424599) (lf 7969669061156398088212) (lf 1187975)) (node (lf 11745452171) (lf 245788) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 963883575726948406) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1022421579084578838) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 3539325) (lf 7231844335302459260950) (lf 3288604689)) (node (lf 26941189365801) (lf 131948912214044) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 113263388508236) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 15235072038) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 1035922481221517356) (lf 114359544709146) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 15435874334) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553499295948) (lf 139654889193596) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664395965) (lf 15571116136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 17046683653) (lf 990906279042613296) (lf 2617548835)) (node (lf 125907840344261) (lf 138550008840236) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 1117018059967332442) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260709) (lf 118756651761676) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3227961) (lf 990874390923231246) (lf 548871)) (node (lf 8412490009117514285188) (lf 123154362794068) (lf 990906279982137406) (lf 8412490009117514285188)) (node (lf 1646665) (lf 11677679662) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1022408384273760268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3514795) (lf 7969714097152671875092) (lf 10403029131)) (node (lf 103915460059301) (lf 442396) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 1117019159478976566) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695761) (lf 124809334964250) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 112159246352412) (lf 990896381692985366) (lf 3422740499)) (node (lf 3959873587) (lf 1135032458745249820) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 14362001492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798647) (lf 16845832248) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 136348368306230) (lf 101165807632416) (lf 18143888236557)) (node (lf 68723570860077) (lf 131948912214046) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305049) (lf 9150548944137946316878) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 81373255860236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3342661) (lf 990879888481452046) (lf 1597579)) (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 963865983809404974) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1022407284896333838) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 3457387) (lf 7231979442191768993812) (lf 112711552835723)) (node (lf 34637770711055) (lf 688156) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 918836584202731578) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 124809335013408) (lf 958563) (lf 958563))) (node (node (lf 10268876947) (lf 3624124423) (lf 990879889286758426) (lf 10268876947)) (node (lf 12684927125) (lf 95663149137950) (lf 12684927125) (lf 12684927125)) (node (lf 66526963769431) (lf 139652339056726) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 16845881406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636831121435) (lf 13825064965) (lf 114359947362336) (lf 34636831121435)) (node (lf 34638307647519) (lf 1080987063388209182) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 1026943867054456916) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 6493974566855176880140) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3211601) (lf 107761669537806) (lf 581639)) (node (lf 1400875) (lf 1117018059967332359) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 14362001462) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 1022421578950361108) (lf 7584194661) (lf 7584194661))) (node (node (lf 927820697673220230) (lf 3424633) (lf 6936669408524805292054) (lf 927820697673220230)) (node (lf 96218744414351) (lf 963883575726948380) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 9298122885732774887482) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 16845668388) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 138547525812254) (lf 103364428267546) (lf 5972893719)) (node (lf 66524279136297) (lf 102260621656094) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117012018962432152) (lf 136354743648356) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007707) (lf 15235416144) (lf 1007707) (lf 1007707))) (node (node (lf 53328528793625) (lf 15301927012) (lf 990896382766727206) (lf 53328528793625)) (node (lf 14161600707) (lf 7895990184446622285868) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1080981565830021206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440925) (lf 101164465455116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1187973) (lf 3211609) (lf 6493947549655459119124) (lf 1187973)) (node (lf 1417261) (lf 117653515780124) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1144027563506122806) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 124809334931478) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 3441023) (lf 990879889018322966) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1026938369496236060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 123158993305676) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 1022421580829409328) (lf 7852564565) (lf 7852564565))) (node (node (lf 14564139161) (lf 11677319173) (lf 14765211674) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 17046683678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 1135019264605585484) (lf 17114603735) (lf 17114603735)) (node (lf 1139548161054572732) (lf 7010402336126691033100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11476967587) (lf 927853682484691020) (lf 127555160834096) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1116987273641623596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 1135043453861691482) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260711) (lf 5534689832924518449166) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7010456380421731205134) (lf 286739)) (node (lf 88859811084653856798556166) (lf 126452897726548) (lf 127556100358206) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 136351119769646) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 1022421578413490188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3457381) (lf 7231862348601457147924) (lf 11476787339)) (node (lf 97318390243469) (lf 136347495350300) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 112162668904506) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992432) (lf 16845586458) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 117656670355484) (lf 114359276273686) (lf 14161191059)) (node (lf 1466515) (lf 1135039055815114780) (lf 1466515) (lf 1466515)) (node (lf 16577667287) (lf 15435874388) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 1022431477239513148) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 12482723845) (lf 7231979448788838760480) (lf 33537051025421)) (node (lf 12685107373) (lf 117653784674334) (lf 12685107373) (lf 12685107373)) (node (lf 15101272225) (lf 8412724217184495861838) (lf 15101272225) (lf 15101272225)) (node (lf 3227913) (lf 82472767504396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 91268994875406) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 126452763508826) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 9371972905825460846638) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 1022431474152505358) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 990899680093700116) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 15301640220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 7896134307331279798330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 15235022880) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 245767) (lf 6789149501329412243482) (lf 84022336846697872777953286)) (node (lf 1098979476094877844) (lf 1135002771930857502) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103971162662587912732344344) (lf 16107044954) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 15235317828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 17044242358287) (lf 1106004) (lf 127554087092256) (lf 17044242358287)) (node (lf 140200551866543) (lf 1080989262411497502) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1080989262411497556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 7674566187574735667212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3342673) (lf 114358739402766) (lf 1630343)) (node (lf 3020251147) (lf 1135033558861054054) (lf 3020251147) (lf 3020251147)) (node (lf 12248998395249496195084) (lf 15435874358) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 124809334915092) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3187075) (lf 7969687076654419230742) (lf 1187857)) (node (lf 131404458745999) (lf 1080977167783411740) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353737) (lf 1116994970223067194) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 1130506871703568422) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 837764097616855084) (lf 990896381961420826) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 1144016568389681182) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558312547387064346) (lf 136354877866086) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056379) (lf 1044959922616074328) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884619280) (lf 16107044869) (lf 14765309990) (lf 10625756950164884619280)) (node (lf 55531042021443) (lf 112161729380396) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 8486529212276024311894) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490079) (lf 990896381021896716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253521) (lf 3359067) (lf 7305604288900155785236) (lf 1253521)) (node (lf 26941055082509) (lf 126450682544156) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 139646433132598) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175194343) (lf 1022405086678351898) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 1105925) (lf 7305658333195195957270) (lf 11879456909)) (node (lf 97318524526737) (lf 1135024762163740700) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610181) (lf 138552156323916) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549861) (lf 1022435874480783408) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 1135002772535476270) (lf 6789149504627947126816) (lf 50031738724379)) (node (lf 103916399648939) (lf 1026932871938015262) (lf 103916399648939) (lf 103916399648939)) (node (lf 15034138830) (lf 1117004865827717196) (lf 15034138830) (lf 15034138830)) (node (lf 1720444884832141374) (lf 78074720927756) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 1035940073407561804) (lf 114361557975096) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 11677384750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 9372026978707803340900) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457325) (lf 7010429358823966933006) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 990876589946519566) (lf 1138821)) (node (lf 1035920284480454790) (lf 138547525812308) (lf 127556637229126) (lf 1035920284480454790)) (node (lf 5973352521) (lf 9371864819434403758126) (lf 5973352521) (lf 5973352521)) (node (lf 9150634525732254580904) (lf 124809334849548) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 91269397528596) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 927843783054671900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893165199) (lf 12482986042) (lf 13893165199) (lf 13893165199)) (node (lf 132507191877809) (lf 1022418281220735008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 125353386082332) (lf 6125039693076896153626) (lf 12013756563)) (node (lf 12416606373) (lf 963864884028997662) (lf 12416606373) (lf 12416606373)) (node (lf 14430134423) (lf 17046683732) (lf 14430134423) (lf 14430134423)) (node (lf 1144050661371723990) (lf 1044959920737026108) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 33537050976269) (lf 927843786745823290) (lf 8560145022098342395936) (lf 33537050976269)) (node (lf 138551150198956) (lf 1144031961552699422) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890896033) (lf 1117010363385823316) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 6936669403027247153164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3440973) (lf 96766553096206) (lf 565253)) (node (lf 12416524455) (lf 138547525812314) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 963872580610506806) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 15234875406) (lf 1958091) (lf 1958091))) (node (node (lf 43433863667727) (lf 3359091) (lf 114359142055956) (lf 43433863667727)) (node (lf 97318524510351) (lf 16912449564) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858317001) (lf 9298086856935755857978) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 1022418281489170468) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 9060384798) (lf 7010555466210603302938) (lf 963853893275631750)) (node (lf 34638441930791) (lf 117653515976734) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 125359358771296) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 124809335324742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551816850933027127318) (lf 1089626) (lf 990896382632509476) (lf 10551816850933027127318)) (node (lf 139650796044462) (lf 1117019159478976542) (lf 139650796044462) (lf 139650796044462)) (node (lf 1099005867797004484) (lf 1117019159478976596) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211543) (lf 7010501415318493364236) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3473749) (lf 127552879132686) (lf 335897)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 17046683702) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1022405086409916438) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 3416479) (lf 6493974572352735019030) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 6040485916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906966672) (lf 9298185936127558189114) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 1022425978204897318) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 918828890909671468) (lf 990900780007997466) (lf 10805780631)) (node (lf 16711622809) (lf 14362001438) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 138554572243056) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756220) (lf 127558584336488) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15033704600) (lf 16644087928) (lf 990896383437815856) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 11543461932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 1026943867054456922) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244321) (lf 990900779068473356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3490139) (lf 8559982885914686996500) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 139646432690204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139655) (lf 1135024762163740726) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718439) (lf 1022413882771505178) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 9059942428) (lf 990888685111476246) (lf 14027202705)) (node (lf 132503030833321) (lf 136347495645212) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623764) (lf 13825163342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523817079) (lf 16845766704) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590831888008332066826) (lf 1105974) (lf 7231916398394055458848) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 113255335444510) (lf 105015911211163) (lf 105015911211163)) (node (lf 17047404750) (lf 9150611993433217990732) (lf 17047404750) (lf 17047404750)) (node (lf 17114783935) (lf 6493920523659648335884) (lf 17114783935) (lf 17114783935))) (node (node (lf 10773348921001831055364) (lf 1144026464598868044) (lf 104466221613116) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 1080959575597170734) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404901) (lf 9298276032309361573990) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522863) (lf 5682272792713718054926) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 7231799294908138962958) (lf 286725)) (node (lf 11611218085) (lf 1144027564110495822) (lf 1044956072446328892) (lf 11611218085)) (node (lf 8486466154191170060422) (lf 113261375242286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1022401787203895308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812045835) (lf 3440993) (lf 7010483405318030360596) (lf 1812045835)) (node (lf 97318390292645) (lf 1080958476085461020) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 139646433181750) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 1022425977399590938) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 1089564) (lf 103364159832086) (lf 3422724115)) (node (lf 1080961229026295952) (lf 1035953265466703900) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 136353267253326) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 124809335210040) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 8926216246) (lf 7010591498306157215776) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 117653516222494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769312) (lf 1117005965339295822) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7231844330904412749838) (lf 1597575)) (node (lf 3288670247) (lf 1035945571099918422) (lf 15571058792) (lf 3288670247)) (node (lf 14564270279) (lf 9371873826633658515502) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 1022399588314824718) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 7010609506107596963860) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 1116994970222805020) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 136351925076026) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124760752) (lf 1022425977802244128) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83418980732527781374738436) (lf 139647037456412) (lf 7305631313796454940698) (lf 83418980732527781374738436)) (node (lf 12416491669) (lf 95661135872030) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 131955757547606) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 1022435875420307518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478020867438799912972) (lf 1135009369605242938) (lf 108862389141536) (lf 10478020867438799912972)) (node (lf 34638576082975) (lf 136347495645214) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 136347495645268) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 990876589812301836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3440975) (lf 7969849201842958352398) (lf 122887)) (node (lf 12416589993) (lf 1035953267681312868) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 13690830902) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1022413882368851988) (lf 2056363) (lf 2056363))) (node (node (lf 113811198713999) (lf 3252619) (lf 5903651740395191353366) (lf 113811198713999)) (node (lf 131404458762415) (lf 1026932871938015260) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 1116994970223018042) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 124809335046180) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 126452897726494) (lf 7010609509406131847194) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 12482723870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 139653010145376) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 124809335406672) (lf 2056315) (lf 2056315))) (node (node (lf 18144022470681) (lf 15033491552) (lf 101166210285606) (lf 18144022470681)) (node (lf 13624713411) (lf 1144050653250650142) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1135043453861691476) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 990888684440387596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3473751) (lf 990874391325884436) (lf 1253511)) (node (lf 12550758563) (lf 112155286552604) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 113255738097718) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 1022425977131155478) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 3359103) (lf 7305631311597431685142) (lf 5436088337)) (node (lf 62125695688749) (lf 136347495596060) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 13690896460) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 16845684774) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877013) (lf 1135001673023848492) (lf 990910675612794906) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 16107044894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913244364) (lf 8412643151291691417676) (lf 16913244364) (lf 16913244364)) (node (lf 139105000128732) (lf 16846225512) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2885984291) (lf 17046741118) (lf 114361021104176) (lf 2885984291)) (node (lf 918844288368394372) (lf 139649520484396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498665) (lf 1135032458745249882) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309861) (lf 1044956069225103372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 82472901722126) (lf 155659)) (node (lf 1368103) (lf 125353251864660) (lf 990910678028714046) (lf 1368103)) (node (lf 4899528773) (lf 123156980039726) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1022413881831981068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3375461) (lf 990879888884105236) (lf 11476770955)) (node (lf 95119232770189) (lf 113254932594716) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 1135033558256894006) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 138003474497562) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 113258623778844) (lf 104463671476246) (lf 10134659219)) (node (lf 11289668611578869858322) (lf 1080990361923141660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14564384979) (lf 737364) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 1022424880169648188) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477275) (lf 136347495350279) (lf 7010609512704666730528) (lf 33537319477275)) (node (lf 68723570860061) (lf 136347495596062) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305041) (lf 1080977167783510094) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 6124994649384040972300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3162439) (lf 87970459942926) (lf 1335443)) (node (lf 3825541157) (lf 1144031962157006934) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 8855401021365870575662) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 1022408384407977998) (lf 909355) (lf 909355))) (node (node (lf 112711552868493) (lf 3539307) (lf 990896381558767636) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 14362001436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 918836584605384762) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 138003474546720) (lf 958547) (lf 958547))) (node (node (lf 83572884127876) (lf 102263507337246) (lf 87971265249306) (lf 83572884127876)) (node (lf 846777896962130068) (lf 1026916379263352862) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332287332425) (lf 15033172058) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456441) (lf 1022425980218163268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18144022421519) (lf 13825515598) (lf 118757993938976) (lf 18144022421519)) (node (lf 69823216672815) (lf 1135030259721961502) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 1080987063388209236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 6936696424625011425292) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171591) (lf 3244369) (lf 990900779202691086) (lf 1171591)) (node (lf 3154485291) (lf 1144039658604183652) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 737334) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1022425976996937748) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 7010456384819777716246) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 113255738097692) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353741) (lf 1008908577555562554) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 1022413883576811558) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 139647037456414) (lf 7231979445490303877146) (lf 2214797333)) (node (lf 66524279136281) (lf 1008908577555300382) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843141784) (lf 138553766936676) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 13959651408) (lf 1007675) (lf 1007675))) (node (node (lf 53328528793617) (lf 15435874309) (lf 104464745218086) (lf 53328528793617)) (node (lf 14161633475) (lf 11543167020) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 1117010363385856086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490077) (lf 990895281510252556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3227993) (lf 6789095454835348815892) (lf 1253509)) (node (lf 26941055131685) (lf 6040043548) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 123151745450038) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 1044959918186889238) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 3473791) (lf 87970996813846) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1035945568885194780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 126457528238156) (lf 117661905731730) (lf 117661905731730)) (node (lf 16980582645) (lf 1022424879364341808) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 11678031918) (lf 127553684439066) (lf 1269787)) (node (lf 105016045559987) (lf 927853678659469342) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603727) (lf 8486466156383682871372) (lf 17114603727) (lf 17114603727)) (node (lf 2089087) (lf 7674485122781442850828) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 112159112200268) (lf 103366441533496) (lf 11476983971)) (node (lf 1026932878649892996) (lf 1035922479141044268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642341) (lf 8486529217773582450784) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 5682263785514463297550) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 7231817309306648477710) (lf 548883)) (node (lf 88859811120682653817520134) (lf 136348368306260) (lf 14765555780) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 138550143057966) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 1022425976460066828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3506533) (lf 990882087907393556) (lf 13624270987)) (node (lf 103915728511117) (lf 138546787041308) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 113262180548666) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 1022407286104293408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 117656804573212) (lf 118757322850326) (lf 10403111059)) (node (lf 12550824099) (lf 94561624227870) (lf 12550824099) (lf 12550824099)) (node (lf 14564384919) (lf 16107044948) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 1022435875286089788) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 12483338298) (lf 7674701306558673305632) (lf 18143888187405)) (node (lf 16980091067) (lf 1080981565829988382) (lf 16980091067) (lf 16980091067)) (node (lf 15101206689) (lf 8855446074954330406990) (lf 15101206689) (lf 15101206689)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3293511) (lf 7010555459613533536270) (lf 106501)) (node (lf 7046897705) (lf 126452897726554) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 8855473078959908634670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133264657432618) (lf 1022435872199081998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 3441009) (lf 990900779605344276) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 15435874332) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 927843783860142138) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 16845635616) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 1105950) (lf 7010510430214329516058) (lf 84023517438318590189256710)) (node (lf 1098981675118133396) (lf 442398) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103972048106303450790821912) (lf 16643981402) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 16845930564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696870935) (lf 14362001413) (lf 7010510435711887654948) (lf 34636696870935)) (node (lf 12819316910) (lf 1117018059967332382) (lf 12819316910) (lf 12819316910)) (node (lf 134705812644037) (lf 1117018059967332436) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293461) (lf 7969714092754625363980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3375445) (lf 990910674807488526) (lf 204817)) (node (lf 3959808043) (lf 1135033558995271782) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 16107044918) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 1044959918052671508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 3219847) (lf 990876590483390486) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1117005965339246620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353681) (lf 1135009369000984634) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 1022421580158320678) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 11543085061) (lf 104463939911706) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 13690830878) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558312547386998810) (lf 138553901154406) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072701) (lf 14496325720) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164750401552) (lf 16107217008) (lf 127554489745446) (lf 10625756950164750401552)) (node (lf 55530505183301) (lf 113261241024556) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 9150621006130030886998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 8560145011103226118156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384593) (lf 3391835) (lf 7674539170375017906196) (lf 1384593)) (node (lf 33538393350157) (lf 131948911771676) (lf 33538393350157) (lf 33538393350157)) (node (lf 990904631520952460) (lf 117653784674358) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 1022407285701640218) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940557) (lf 2013495301) (lf 990883187553255446) (lf 14026940557)) (node (lf 132503030849709) (lf 123151745499164) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 139651667968076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072821) (lf 124809335144496) (lf 2072821) (lf 2072821))) (node (node (lf 50029859659787) (lf 1144009971790233646) (lf 7010510433512864399392) (lf 50029859659787)) (node (lf 103916399648923) (lf 1080976068271767582) (lf 103916399648923) (lf 103916399648923)) (node (lf 17047486678) (lf 1135019264605634636) (lf 17047486678) (lf 17047486678)) (node (lf 1720444884832075838) (lf 5682263784414951669772) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528357437477) (lf 1035940073541779532) (lf 118759604551736) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 918829986595913774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 9298276031209849946212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408175) (lf 7969660050658608447502) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 84671925010446) (lf 1204357)) (node (lf 1035923583082487942) (lf 139646903238740) (lf 118761215164496) (lf 1035923583082487942)) (node (lf 7047094345) (lf 927837186387722286) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579047833768) (lf 1044959917515800588) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3457383) (lf 990888684977258516) (lf 1155085)) (node (lf 846773498580123788) (lf 963872580610506780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714383) (lf 123157785346106) (lf 16040714383) (lf 16040714383)) (node (lf 132506789224625) (lf 1022420480244023328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 126452897726492) (lf 6493974574551758274586) (lf 14161240211)) (node (lf 12685041829) (lf 1008900880973791262) (lf 12685041829) (lf 12685041829)) (node (lf 16577650887) (lf 14362034262) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 1130531062436134972) (lf 2039929) (lf 2039929))) (node (node (lf 10477894764999764770828) (lf 102263507550266) (lf 104464342564896) (lf 10477894764999764770828)) (node (lf 1564735) (lf 123151745499166) (lf 1564735) (lf 1564735)) (node (lf 1013430876934635680) (lf 1135024762163740756) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3457357) (lf 101164599672846) (lf 1155205)) (node (lf 15637749927) (lf 139647037456474) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 102260621656118) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 16845488142) (lf 1958059) (lf 1958059))) (node (node (lf 81604190059559036492267526) (lf 3391859) (lf 118757188632596) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 17046683676) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573325) (lf 963872580610719802) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 1022420480512458788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 9060433950) (lf 990888685379911706) (lf 963853893275631750)) (node (lf 34638441930775) (lf 6040240158) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 126458870415456) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 1044959921408114758) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551816850933027127310) (lf 737287) (lf 114360215797796) (lf 10551816850933027127310)) (node (lf 17047216302) (lf 1144040757645852702) (lf 17047216302) (lf 17047216302)) (node (lf 1099005867797004452) (lf 1135033558256894036) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227927) (lf 90169349013516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3490133) (lf 5682272796012252938260) (lf 598057)) (node (lf 11611234443) (lf 95660598870044) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 1117004865827602486) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1022408384944848918) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 3441021) (lf 6789122477532624715798) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 123151745450012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906933904) (lf 9371972912422530613306) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 1022431475763118118) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 927836090164428844) (lf 108861986488346) (lf 12416393367)) (node (lf 136351858360472) (lf 737310) (lf 136351858360472) (lf 136351858360472)) (node (lf 138553499295948) (lf 139654083887216) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 1802339) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15033704592) (lf 16912449541) (lf 104465416306736) (lf 15033704592)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1135030259721961562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 108861046964236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3539291) (lf 84672327663636) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 11543085084) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 126450683035702) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1022418280818081818) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 8925921308) (lf 96767089967126) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 1026943867054456860) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 123159127523406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 1022420481854636088) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 112159246352438) (lf 7305703374689027883040) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 113255738097694) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (node (lf 17114718399) (lf 6789068428839538032652) (lf 17114718399) (lf 17114718399))) (node (node (lf 10773348923201055662084) (lf 113258758045774) (lf 107764756545596) (lf 10773348923201055662084)) (node (lf 118211393151171) (lf 1116988373153005614) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 9372063008604333998182) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211569) (lf 5903633721598635327502) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 7305586271203111387150) (lf 90119)) (node (lf 125905692598437) (lf 8926216276) (lf 14765490236) (lf 125905692598437)) (node (lf 8486466157489772093574) (lf 11677630510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915945) (lf 1022405085738827788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812062219) (lf 3473761) (lf 7231844334202947633172) (lf 1812062219)) (node (lf 103915728511147) (lf 11677319196) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1117018059967332406) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 1022431474957811738) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 229383) (lf 7674701301061115166742) (lf 5570207763)) (node (lf 1080961228892078224) (lf 1080989262411497500) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419557713788950) (lf 138552290541646) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800631) (lf 1044959920468590648) (lf 8523800631) (lf 8523800631))) (node (node (lf 102264984453258) (lf 9060433974) (lf 7305739403486046912544) (lf 102264984453258)) (node (lf 1548349) (lf 6040485918) (lf 1548349) (lf 1548349)) (node (lf 193520556703776) (lf 1135020364117213262) (lf 193520556703776) (lf 193520556703776)) (node (lf 3449251) (lf 990873291277369356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7674566188674247294990) (lf 1204363)) (node (lf 3825541159) (lf 1080981567373705302) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1080959575597416494) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 1022401787338113038) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 990895282047123476) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 13690830876) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 138550948364346) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506722107568) (lf 1022431475360464928) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10182981044251920580612) (lf 94567060045854) (lf 7674566195271317061658) (lf 10182981044251920580612)) (node (lf 16443187365) (lf 837765192095219742) (lf 16443187365) (lf 16443187365)) (node (lf 53332287348821) (lf 136353804124246) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 1044959920871243838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18144022454295) (lf 13690830853) (lf 7969930276531855818784) (lf 18144022454295)) (node (lf 69823216705583) (lf 139646433181726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 138546787336276) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 8559982881516640485388) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3457359) (lf 990896381156114446) (lf 188423)) (node (lf 15637815465) (lf 1080989262411497479) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 13825065014) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1022418280415428628) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 3375481) (lf 6125012669280108625942) (lf 113811198697611)) (node (lf 131403519221903) (lf 1080976068271767580) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 963872580879171642) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 1044959919126413348) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 138546786844677) (lf 7969840201240773361690) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 102260219002910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 126459138850916) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 1044959922079203408) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470673) (lf 15301640197) (lf 103365233573926) (lf 18144022470673)) (node (lf 14161584323) (lf 1144052852273938462) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1144050653250650196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375389) (lf 96766418878476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3490135) (lf 82473304375316) (lf 1384583)) (node (lf 12550758539) (lf 113254932398108) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1117005965339246646) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1022431474689376278) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 3383707) (lf 7674566193072293806102) (lf 5436219409)) (node (lf 62125695688745) (lf 117653784674332) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 117661435084876) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 1022418282294476848) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 118757591285786) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 16643981342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295948) (lf 9298086866831360507980) (lf 138553499295948) (lf 138553499295948)) (node (lf 139105000128700) (lf 5903597691702104670220) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 3422855203) (lf 17046683655) (lf 118759067680816) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 918828887621337132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1080990361923141722) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 14765096972) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 5903651735997144842254) (lf 286731)) (node (lf 56628540203047) (lf 125351037140999) (lf 118760007204926) (lf 56628540203047)) (node (lf 5436416071) (lf 126455514972206) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 1022418279878557708) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3391845) (lf 87970862596116) (lf 13624254603)) (node (lf 103915460059277) (lf 6040240156) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1135039055815114806) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1044959918455324698) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 113258757996572) (lf 107762206408726) (lf 10403094675)) (node (lf 1532083) (lf 1117019159478976540) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 15033172052) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 1022425979681292348) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 139646903238710) (lf 990895282852429856) (lf 15944730714125)) (node (lf 68723570745373) (lf 138546787287070) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 1117005965339344974) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 7010438364923710062604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3211591) (lf 90169483231246) (lf 1597587)) (node (lf 7046766629) (lf 123154362794074) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 1080959575597465646) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 1022413881966198798) (lf 811083) (lf 811083))) (node (node (lf 774698310208405636) (lf 3285391) (lf 8560145015501272629268) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 737308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 9298077849736501100602) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 1044959918857977888) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 245765) (lf 7010501423015074758682) (lf 1237015)) (node (lf 1098981675520901284) (lf 1080959575597105182) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526963769429) (lf 15301640282) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 1022431477776384068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636831121431) (lf 688133) (lf 1044956070567280672) (lf 34636831121431)) (node (lf 69823216672799) (lf 1144037459110920222) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280644) (lf 1144037459110920276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 7010483400919983849484) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3260753) (lf 108861181181966) (lf 1237127)) (node (lf 3020251171) (lf 1144039658738401380) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 15033172022) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 1022431474555158548) (lf 7584194605) (lf 7584194605))) (node (node (lf 927837190414786694) (lf 3473785) (lf 7231817313704694988822) (lf 927837190414786694)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556881) (lf 1026922976333479994) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 1022418281623388198) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 783720902088310828) (lf 7674701303260138422298) (lf 3825410069)) (node (lf 1405154423445192728) (lf 1080966172666970142) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117015867454455960) (lf 139653278580836) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072827) (lf 16846028880) (lf 2072827) (lf 2072827))) (node (node (lf 10625473221738958618640) (lf 15436128358) (lf 114360350015526) (lf 10625473221738958618640)) (node (lf 8338874188302428700867) (lf 102266124582956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1144031961552732246) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522845) (lf 103363488743436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384581) (lf 3277145) (lf 6936669407425293664276) (lf 1384581)) (node (lf 24741897609229) (lf 123151745007644) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769924) (lf 131948912214070) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523735087) (lf 15234940950) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 3506559) (lf 6789149499130388987926) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 1080981565829988380) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 131955086458956) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 1022425978875985968) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 11678048302) (lf 7010501426313609642016) (lf 32437673631771)) (node (lf 105016045559979) (lf 112155823800350) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114521807) (lf 1008918473160212556) (lf 17114521807) (lf 17114521807)) (node (lf 1720444884832141422) (lf 7969633027961332547596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 112159246467148) (lf 990896383974686776) (lf 12013854883)) (node (lf 1630279) (lf 1080958476085837868) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 8855473106447699329120) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375405) (lf 5903624714399380570126) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 7674539167076483022862) (lf 548899)) (node (lf 783718705347707014) (lf 136347495596039) (lf 114362497499206) (lf 783718705347707014)) (node (lf 5973286981) (lf 139649654702126) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063144) (lf 1022431474018287628) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3359079) (lf 6789149498030877360148) (lf 11476885643)) (node (lf 103915460010125) (lf 139646432886812) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 12482936890) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074449) (lf 1022408385615937568) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 9060433948) (lf 14765178902) (lf 12013723795)) (node (lf 12550824083) (lf 837764092583575582) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 16643981396) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 124809335242812) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477269) (lf 12483354682) (lf 7969849211738563002400) (lf 33537319477269)) (node (lf 139100906021037) (lf 1117010363385823262) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961617) (lf 117653784674388) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 6493947545257412608012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3342663) (lf 7674638246268285353998) (lf 172037)) (node (lf 11342766245) (lf 136348368306266) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 12482723894) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 124809334865934) (lf 1958115) (lf 1958115))) (node (node (lf 918828891648401540) (lf 3457393) (lf 108861583835156) (lf 918828891648401540)) (node (lf 97318524510375) (lf 16107044892) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 8855364999165921312826) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 1022408385884373028) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 112159246352414) (lf 990883187821690906) (lf 84023517546404981246148614)) (node (lf 1098981675520786580) (lf 113254932594718) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048137830297584074776) (lf 16912449626) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 1022431477910601798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696870927) (lf 14362386518) (lf 96768029491236) (lf 34636696870927)) (node (lf 139650796044462) (lf 1135032458745249822) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 1144039658134208596) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 990879888347234316) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3391829) (lf 118756785979406) (lf 335889)) (node (lf 11745468587) (lf 1144040758250029158) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 16643981366) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 15234924564) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3375485) (lf 84672461881366) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1135020364117164060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966728) (lf 1144016568389943354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 1130507971215212582) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 11543814188) (lf 990899680496353306) (lf 5973155865)) (node (lf 1405189058262794264) (lf 13825064990) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388194831515674) (lf 139653412798566) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 15235481688) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805772432) (lf 16107233392) (lf 101166881374256) (lf 10805772432)) (node (lf 55531042054213) (lf 11543412780) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 9298239994716249522262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 104463000387596) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3440987) (lf 7969687075554907602964) (lf 1646737)) (node (lf 33538124849165) (lf 136347495153692) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989720716) (lf 1080981565829988406) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175194319) (lf 1022408385213284378) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 8925724700) (lf 91269531746326) (lf 11879587985)) (node (lf 132503030849705) (lf 125351037190172) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486623812) (lf 13825114190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007269) (lf 1044959919931719728) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 1144009971924451374) (lf 91270202834976) (lf 50031738740763)) (node (lf 103916399583387) (lf 1117004865827602462) (lf 103916399583387) (lf 103916399583387)) (node (lf 17047486670) (lf 8412724216084984234060) (lf 17047486670) (lf 17047486670)) (node (lf 14093884496544902529086) (lf 5903624713299868942348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773096719422698307588) (lf 1135019265209892940) (lf 14765457464) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 927837185984872494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 9372063007504822370404) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440943) (lf 990873291411587086) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6493974567954688507918) (lf 1335429)) (node (lf 1035923583015338118) (lf 139647037456468) (lf 14765654096) (lf 1035923583015338118)) (node (lf 7047159881) (lf 7896134300734210031662) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052578913616040) (lf 15234859020) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42333143965709) (lf 3506535) (lf 96766955749396) (lf 42333143965709)) (node (lf 846771849111306380) (lf 102260621656092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781587041621250719886) (lf 125356808634426) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507124957392) (lf 1022421579755667488) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7748434236364146507923) (lf 136347495137287) (lf 6936696432321592819738) (lf 7748434236364146507923)) (node (lf 12685041813) (lf 1080958476085461022) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 123159664394326) (lf 14430036119) (lf 14430036119)) (node (lf 66527500640313) (lf 15235252284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020867438799962132) (lf 102263507599418) (lf 107762877497376) (lf 10478020867438799962132)) (node (lf 34638576148527) (lf 125351037190174) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 1144031961552699476) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 7305604284502109274124) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3490125) (lf 7010609502809062080526) (lf 1220741)) (node (lf 11879653541) (lf 1026943869403299936) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 1080966172666970166) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1022401787740766228) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 3424627) (lf 1044956069761974292) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 927853678659469340) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 102260621869114) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 1022425978070679588) (lf 2023669) (lf 2023669))) (node (node (lf 117657945956486) (lf 123151745007623) (lf 96767358402586) (lf 117657945956486)) (node (lf 31339772698647) (lf 136347495350302) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 131956428636256) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 15235334214) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551816850933027094542) (lf 1106010) (lf 118758262374436) (lf 10551816850933027094542)) (node (lf 1597507) (lf 1135039055815114782) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 1144040757645852756) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277079) (lf 7010510422517748121612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3359063) (lf 5903633724897170210836) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 3624124444) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1135019264605519926) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 1022413882503069718) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 3473789) (lf 6936696430122569564182) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 125351037141020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609772716176) (lf 9298239979323086733370) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 1022435873809694758) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 94566926155820) (lf 7969930273233320935450) (lf 14563877015)) (node (lf 1531963) (lf 15033171998) (lf 1531963) (lf 1531963)) (node (lf 15034196172) (lf 138555109113976) (lf 15034196172) (lf 15034196172)) (node (lf 14020088513050675347516) (lf 1859804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 16912523388) (lf 107763951239216) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 125355869110316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1035953265466703962) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 990906276626694156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767374980) (lf 3318163) (lf 6493974571253223391252) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 94563637493788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551622) (lf 131948912263222) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 1022420479841370138) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 9060139036) (lf 101165136543766) (lf 1204243)) (node (lf 797232803100295312) (lf 1035951066443415580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486509076) (lf 125358150811726) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 1022425979412856888) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403070090) (lf 113258757996598) (lf 7674638256163890004000) (lf 10403070090)) (node (lf 9224227824150620029082) (lf 1008919572671741982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 9298194953222417596492) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678910) (lf 6936642381429482881036) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11611185315) (lf 963883579015348302) (lf 108864268189756) (lf 11611185315)) (node (lf 127008023109831) (lf 102266258800686) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1022395190134030348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 6124994650483552600078) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 7969669057857863204878) (lf 155655)) (node (lf 15369347237) (lf 9060434004) (lf 127555966140476) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 117659421818926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1022407284762116108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3490145) (lf 7674566191972782178324) (lf 9597722763)) (node (lf 97318390292621) (lf 102258474139676) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 1144039658134208566) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 1022435873004388378) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 1105948) (lf 7969849206241004863510) (lf 1812127763)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 139651802185806) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 15235219512) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 125353251864630) (lf 7674674284960909033504) (lf 18143888236565)) (node (lf 33539064438813) (lf 123151745450014) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401054597152) (lf 8486466157483194499150) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7969714093854136991758) (lf 1335435)) (node (lf 7046766631) (lf 1117010363385823237) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 1144009971320127534) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1022405085873045518) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3391851) (lf 103364025614356) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 13825064988) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 139650460008506) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 1022435873407041568) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 3624124421) (lf 7969714100451206758426) (lf 10182981046451145187332)) (node (lf 16443187349) (lf 11677319198) (lf 16443187349) (lf 16443187349)) (node (lf 66526426882133) (lf 138552827412566) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496542763149099064) (lf 15235268670) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18144022454287) (lf 13691297868) (lf 990906277968871456) (lf 18144022454287)) (node (lf 69823216705567) (lf 1026943867054456862) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 139646433181780) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 84671790792716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3490127) (lf 104463134605326) (lf 319495)) (node (lf 15637881001) (lf 1080989263955099748) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 688182) (lf 13893197963) (lf 13893197963)) (node (lf 1126030763894587562) (lf 1022420479438716948) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 783705509597364358) (lf 3408249) (lf 6493947550754970746902) (lf 783705509597364358)) (node (lf 105015105904807) (lf 113255335444508) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085556937) (lf 8855401027962940342330) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 15235055652) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 138546786844679) (lf 990895282449776666) (lf 3825410071)) (node (lf 1515577) (lf 963872580610506782) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 131956697071716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1040507) (lf 13959454800) (lf 1040507) (lf 1040507))) (node (node (lf 53328528793629) (lf 15301910628) (lf 7231979452087373643814) (lf 53328528793629)) (node (lf 13624729795) (lf 95669054717996) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1035945568885227606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391773) (lf 7010591487311040937996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646727) (lf 3178841) (lf 5903651739295679725588) (lf 1646727)) (node (lf 6862972516324592599178) (lf 5637390364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1135020364117164086) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1022435872735952918) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 3408255) (lf 7969714098252183502870) (lf 9731956877)) (node (lf 62125695672361) (lf 1008923970718318620) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 13690945612) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 1022420481317765168) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 95666571755566) (lf 1044956070164627482) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 16912449566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 1117004865827668044) (lf 15101255887) (lf 15101255887)) (node (lf 139104999932092) (lf 6493893502061884063756) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 11208532131) (lf 17046757502) (lf 14765391920) (lf 11208532131)) (node (lf 1026930679425286276) (lf 7896134299634698403884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 1117019159478976602) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 127552744914956) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 6493947546356924235790) (lf 548875)) (node (lf 88858040197222780681601030) (lf 126452763508820) (lf 14765506622) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 131953073193006) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 1022420478901846028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403045515) (lf 3424613) (lf 7010501419716539875348) (lf 10403045515)) (node (lf 103915728511141) (lf 131948911968284) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1135043453861691446) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992464) (lf 15234973722) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 9060384796) (lf 108861718052886) (lf 12013707411)) (node (lf 1466531) (lf 1117024657037197340) (lf 1466531) (lf 1466531)) (node (lf 14564384967) (lf 15301640276) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 1130512370738184252) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 139647037456438) (lf 103364830920736) (lf 33537051025429)) (node (lf 1423171021246398492) (lf 139646433132574) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15101272273) (lf 1135020364117262414) (lf 15101272273) (lf 15101272273)) (node (lf 3211529) (lf 990874390789013516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3227975) (lf 990883187016384526) (lf 1597603)) (node (lf 3825606697) (lf 125353386082394) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8855446057362144362542) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1022425976594284558) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 3375473) (lf 104463537258516) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 15033171996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 927843783457488954) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 10738229280) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 1089566) (lf 90170288537626) (lf 47832447049751)) (node (lf 1098981675520901268) (lf 1116988373152940062) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 66526426865737) (lf 15435874394) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641238745) (lf 1044959921273897028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636831121423) (lf 1089620) (lf 14765260832) (lf 34636831121423)) (node (lf 69823216607263) (lf 1035953265466703902) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 1035953265466703956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 7231844329804901122060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3293521) (lf 990906276760911886) (lf 1368199)) (node (lf 3959791659) (lf 1080990363466727526) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 15301640246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 1022435872601735188) (lf 8389501029) (lf 8389501029))) (node (node (lf 927837190347636870) (lf 3506553) (lf 7674539171474529533974) (lf 927837190347636870)) (node (lf 131403384938639) (lf 1035941170838618140) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579089) (lf 1080966172667232314) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 1022420480646676518) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 94566925910060) (lf 7969849208440028119066) (lf 5972893717)) (node (lf 1405189058262908952) (lf 1135009369000722462) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1558312547387064394) (lf 131956831289446) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089211) (lf 124809335472216) (lf 2089211) (lf 2089211))) (node (node (lf 87046200935750735069642768) (lf 15436144742) (lf 118758396592166) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 8264979109117012951084) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 8855446079352376918102) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359007) (lf 7231979437793722482700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646725) (lf 3342681) (lf 7010456383720266088468) (lf 1646725)) (node (lf 33538393350181) (lf 125351036698652) (lf 33538393350181) (lf 33538393350181)) (node (lf 936861435992506508) (lf 136347495596086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449731119) (lf 16845553686) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3539327) (lf 7010510428015306260502) (lf 10805715085)) (node (lf 97318524526761) (lf 1117010363385823260) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369429) (lf 136353133035596) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 1022431476434206768) (lf 2040053) (lf 2040053))) (node (node (lf 50029859676187) (lf 963865986829303854) (lf 90170691190816) (lf 50029859676187)) (node (lf 105016045559963) (lf 1008918473160097822) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010866382) (lf 1035940071327088716) (lf 139653010866382) (lf 139653010866382)) (node (lf 14093884496544902529086) (lf 990869992742436876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1026932874152804428) (lf 104465953177656) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 9298167914032467279916) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 9371981942711529554020) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440941) (lf 6493920524759159963662) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7969687072256372719630) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 138547391594580) (lf 14765572166) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 7600977388355065577518) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1022435872064864268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 3408231) (lf 990883187419037716) (lf 13624369291)) (node (lf 846773498580123812) (lf 12482723868) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893197967) (lf 117660227125306) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074417) (lf 1022413883174158368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 123154362794012) (lf 127553416003606) (lf 14161207443)) (node (lf 12685090995) (lf 11543085086) (lf 12685090995) (lf 12685090995)) (node (lf 14430134471) (lf 16912449620) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 138003474776124) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 918836587491065914) (lf 990896382364074016) (lf 33537319477261)) (node (lf 16980091053) (lf 1135024762163740702) (lf 16980091053) (lf 16980091053)) (node (lf 123709890961569) (lf 1080981565829988436) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 6789095450437302304780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3375437) (lf 990888684574605326) (lf 303109)) (node (lf 11879653543) (lf 138547391594586) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 927843783054671926) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 1044959917650018318) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3482023) (lf 990906277163565076) (lf 1171471)) (node (lf 105015240155307) (lf 16643981340) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 9150512904345811009594) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 1022413883442593828) (lf 811059) (lf 811059))) (node (node (lf 83573018345606) (lf 113258757996574) (lf 91269800181786) (lf 83573018345606)) (node (lf 31339772796951) (lf 5637586974) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048137830297449857048) (lf 17046683738) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933528) (lf 1022435875957178438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 34636696838159) (lf 737285) (lf 103365099356196) (lf 34636696838159)) (node (lf 17047216314) (lf 1080990361923141662) (lf 17047216314) (lf 17047216314)) (node (lf 128108474179749) (lf 1080990361923141716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 87970325725196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3424597) (lf 14765113358) (lf 598033)) (node (lf 11611234467) (lf 1144050653720461432) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 16912449590) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 16845537300) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3391869) (lf 6125039690877872898070) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 117653516222492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8265082710607389065360) (lf 9298167921729048674362) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 1022424878693253158) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 11543830572) (lf 107762474844186) (lf 10268893333)) (node (lf 16711622825) (lf 688158) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388194831515674) (lf 136355548954736) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 16846094424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 16643981317) (lf 103365904662576) (lf 123156108083344)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 9298276023513268551766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 990899679556829196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3473755) (lf 990876590349172756) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 138546786844700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 1117010363385823286) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 792718203456716826) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 2013495303) (lf 7010555464011580047382) (lf 14027071633)) (node (lf 132503030849681) (lf 131948912263196) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544182333624451366932) (lf 117661569302606) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 15235153968) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 1089590) (lf 7010555469509138186272) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 1135019264605519902) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010866382) (lf 8486529206778466173004) (lf 139653010866382) (lf 139653010866382)) (node (lf 17114783983) (lf 6051198665889813790732) (lf 17114783983) (lf 17114783983))) (node (node (lf 88255274378863047984037892) (lf 1144026464464650316) (lf 990896384243122236) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 95663551856686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205353373736) (lf 9372026979807314968678) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 81373390077966) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 6789122473134578204686) (lf 1138823)) (node (lf 1384489) (lf 1008923973335646294) (lf 127557308317776) (lf 1384489)) (node (lf 13490512069) (lf 8265069182209072152622) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 16845471756) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3211625) (lf 7231952420594004721684) (lf 42334217805837)) (node (lf 846773498580074636) (lf 1008908577555300380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 126456320278586) (lf 1712209) (lf 1712209)) (node (lf 132507124957360) (lf 1130507970812559392) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1220629) (lf 136348502523932) (lf 7010483408616565243930) (lf 1220629)) (node (lf 12685090981) (lf 1116987273641295902) (lf 12685090981) (lf 12685090981)) (node (lf 16577650839) (lf 125358687682646) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164312) (lf 16845865020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020867438799962124) (lf 1026922978548154426) (lf 7674737335355692335136) (lf 10478020867438799962124)) (node (lf 34638576148511) (lf 126450683035678) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 126450683035732) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 7674539165976971395084) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3539277) (lf 990895281644470286) (lf 1351813)) (node (lf 12416524453) (lf 1035951068658057312) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1116994970222805046) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1022405086275698708) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 3506547) (lf 14765162516) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 112156226453532) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858316945) (lf 1008908577555513402) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056437) (lf 1022431475628900388) (lf 2056437) (lf 2056437))) (node (node (lf 117657878806662) (lf 123154362794014) (lf 7010591495007622332442) (lf 117657878806662)) (node (lf 34638307581975) (lf 138546787041310) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 136354475212896) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 16845946950) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551816850382935736334) (lf 15033171973) (lf 990888686185218086) (lf 10551816850382935736334)) (node (lf 4765294659) (lf 1144046255204073502) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1117024657037197396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293463) (lf 990883186882166796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1106053) (lf 3408215) (lf 6789077440436839301140) (lf 1106053)) (node (lf 12550791339) (lf 102258473943068) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 1144026463994478646) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523751535) (lf 1022420479572934678) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 3506557) (lf 7010483406417541988374) (lf 5435957261)) (node (lf 1450033) (lf 126450682986524) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1044959919260631078) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780629) (lf 94566926204972) (lf 990906277566218266) (lf 10805780629)) (node (lf 34638710399003) (lf 15301640222) (lf 34638710399003) (lf 34638710399003)) (node (lf 16913268957) (lf 139654620758136) (lf 16913268957) (lf 16913268957)) (node (lf 1711436585663037500) (lf 2056412) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 123156108083344) (lf 16912539772) (lf 108863462883376) (lf 123156108083344)) (node (lf 125907840311491) (lf 136350985551916) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1080989262411497562) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 114358605185036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3375457) (lf 6789122476433113088020) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1008900880973791260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 136347495645238) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718415) (lf 1022421579353014298) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 102263507337244) (lf 7010609507207108591638) (lf 1543675923)) (node (lf 1080961229026328744) (lf 1080987063388209180) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 126457662455886) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1022431476971077688) (lf 8121147447) (lf 8121147447))) (node (node (lf 12483518610) (lf 8926167094) (lf 990888685782564896) (lf 12483518610)) (node (lf 9224227824150619963546) (lf 1080977167783411742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556769360) (lf 963883575726997582) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 1135020364721520718) (lf 114361826410556) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 8855274920576303972398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 1022398488668962828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 6493929531958414721038) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p35801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec03e489f8e9e3534471932c8fbf3d343208041007611bc7998e1f089a27ba0fdc6c70c6e1afc342871b0d3e1a7439b824301f210b40b48f6326ca09a4149828f1c3e3b24019822d26ce17dc44f88d30fbe07ea9b3c411082e3cfc7998051008201f29b2c75107314d8e3218637252a01f402582dc9497292c526807ca6c303b403e535f82d201f29aecde30ea2336458481711d2206063a8817f830200940bf535b85260e629accd4b0cae2f729abc6cf0d8e1bbc3038739063e16ea9aac2f30cee0b629a9d22f0dce188c3aa455786ca4d342ab5351862a0c4c97152f58e9e1a0497a534f8e920c240ba923f0aa24d3640c881f10f54d2e3a787130cf21df29a4c74b07424c1a9a3c58524a7494c43853298e164ca298bd3170ef921864658860908f2224423534582d2090c9a1c0f900f9499e3a5817124cd4d0640f8818a67f201499ec8b711354aee3a583a125754cee1fe85d48edf238c40787470ede1acc1b053399102160a99bd25711a94cd6272854ea66701ec182533187de3cf2997c8d911014afe2cf92bea65b1c04332876ca65703ac0645329825e0d12993c3ef0b8d4b5e44392d6a64b12f424e5323887e11b2977c42b00f9229e43988a725dd4c8624f85dd0d3905de0bb87c38faa23443e1531f8fb64c763c9805c9013230c404480d90fa203298dc4e50a091e2e3c587eca633197c98753178d9a0dea98ac65f0ed94c4e45486328f071e0c46b52cb8e9210e432a92caa623097c323530f8e92221c96b88710eda1e2c35388d50ea94c364728870a5af1d242a985510c524b5a3b9c7470ee54c2e03a807903ad4c263358772a60f1c143b848878e8a238c473878b0f06235443993068f0f1e1c44352b180ba4ac41aa53078aa6154431186ab0ea94c16089813ea5ef197c382876c8a8f149428245438cae4bdc3b643018a8601e42a342ff860201cc17f50ef825e0ea410690eea60719b43a3870507561dba980c447088a00c297fc7f925fb1d1c38086650edd172e2cf85caa5f7168c33d83fd0e2e176a97cc43f25351d7e373875ea5ef1fe43ad52f587621df2979c23b046a16ea978c5a30b4e085a977c54f0d6a18ca452c78b114a18ca913c75d0c66235447288a490f321e49139260a5db4a7c14b82f3042d4bae3c38878a5d31d1c9738755248b23543c5887111c64912973c43b0cd61d1c35386ab0eda13642a752e591b221ca971c443088200c2970c76d09b3136443952df805a05f296ec0970796046c01852db85760c0a96cc5df0b914b5e358876ca5ab16942d38030a5a71c0c3b6483b916e20ea968c64d094610dc04f8452a59f1a44458c8d711b222c2966d229115d4b2e473878310e6238c3c588d50eaa1aac2a752c98cbe4b1e3a3876ea58b168437885baa587168494d47f9a56a238a3c4c7890ff11fd62e487f511962262960c25305594afe1f785caa57b226c45b8862a5770c241b052b9825e06fa3b6c7470ed920de43888e5106d4ade43892b591ca23523fbc8b70fed04e606780cd004a01c409c52b3842a19f410c435386a60174958c80b0f2722b43c943358782100215fc04f0b9e0afc10b432b86561b1419a52af81ea077a956c04f046e0aec10a40ad80760a4c05652ab91a61f5a954c0db0399043e088810f0db54a9e186837aa34b164c35151a18a16144436d519fa33e468420691a4a33f103c20c919ea54b00f40b0807ca52317442129290a547079c10452a180a20f1c21f83fea53f08dc11a8296892b12541e383fea53b07ac1335225a44a4a74202840309120f04236529d883e10842365225892a489294dc75104b2191a94cc67b252f10fc323528b84aa4a2a948c04f25214a56027823900f94a4e1d98681076d1fee117834c85d31fec1745291843200bc20145178a36145c36d528f82ca0752946c4210912136a945c67d05ad4a26028842500f94a1e8d8868d23514a161498304a5071d441db52818b461d3c38986daa4ff0a5493b527d86b61bbc199527b852e49da93cc36f02f549de01d80ac8ff71fec93ac8d30fbd49be027926ea4e308d4938527382ca0772938c04f03ce0862937c219003a01f2000c00f000a000402e83f10f1a20ae468882a898f131c03e526d8e8a49a42a9836310e21ab4935c78b11aa1d72934c745101e205c3c5878711aa21e42a885530d56188c3ae526786ce1ae42aa526581e202ba931c74d0de21d92930c7470e0a0eb43ba525f885e01f241cc8390eba23543c5880f11720d8431786ba9073188431286bb06c21fbe45e88cb10251e161eb86e9013e16742d8888f0f0a1fbc41c925da46e18c422a525b80e2151292cc4e10a4a140a92bc8e5101d495691d876ea47b48f42bf525391ca21fa26cc78311cd135626a807509b149463a38811102e1e0c3c388e710f21db43148552a46f196491b524f861a0cca926c5250afd492e2d085b8a4931eec46187a6a48f07c416f8278a48b1d1c335843b0eda1ac42a752438e8e0e9c0b68387049e0d92920c4290e6d48fe0ba8368a47b48a443f523b91ce48e646c8810a46f027c13f52358856186a919c74710e221cc3c5878311aa239c3aa861f0ed948c61848366a45f1d24916c4e30a9d48ae3a4817506c948a647288e2a44f1e1c47641db813e067a0ecc1d900e2076a912c3c7080d185603880770609184e309807b0c29) (ReplayFast.packedGroup 6 0x42540c391709e7f0a143234f3394a2082c16f82ac9dc74234764cfb7031a44aa52cc67509861a8a528c5fd146f19c434f4997807a00ec01f8996943713942a8476f8eae4ad43b74845916e211250bc03d0076285c2d590ad1fa6064c8cc4a17807a00ec02090a92322064c7e74a0f940a3eac0c6911c940b061c0c98f9893ff00f401d8041210a3ebc0c6912093fb0d844fbd26b101d27d63a292ff0ead27c6279938693d700f401d8e491c22064c74e49a780d200f401f830d251e0cc24d1c74b04a60e741b04997a11e45b40c98fb892e31c341db4965807600fc4b1c2f304aa0a624afc5c924aa0d824aec63b0d45256e3fb88148fdf1fbc35d47f58cd21c2410687f5056125661108ede92af4e1402e48a985720b041c148a78ce61df244cc6710bad1d0e43888e510fe15fa369c7110a721cda29bc5a10a6d150e44c88cb108514de37686070b7107ee29b803b007e255c2fe85dd03f61d3c3a186430c6e1d444d3849f0d360a642a184bd0da6229c4ac8964914f193c4ac895b25d2257a369c59d146e29644d18a5112c627fc12787010cca194c21d88a711b2210444b88e708fe17243ba80b70552082c16b89708a8717f42ce874f0e861d442a186510da628dc52c89a314a2258c21c824f0cca18cc45488b710ee48b450b46d38ca217742ce874f0e861d4437286d312b9256601d803f12b1224645b889092b33be476482711c3d150e4fb89f1132e27d44ac87010cca0e242a149a78a6e00ec020864108de269a4aec99b12ba27ac50d8a0f140a0e2412786650872489a369c6e50c9e00f401f859d0e861b4c35f83d70b5a223c46588db0eba0e1419949a7807601044d38f4d1e66113470f49798e9e1d4416083b892df2d0c4b3c3ad18691e46461879100b91e8e25a86c7a6b2017229bc9fd0d7e1b1c9bb89570c2218dc4b386a303f625e44b7938d0bfa17743a186d30d0a3acc29b87350f4601f40b18e568fbf01743ef81f49caf1b94327859d06620cbc0f883850b5e1d5c435c88f1196236a3d1cf0902a23d3407180f101d60bdc70f8e3b0102010c43580bd0f4623443ea937103a121ae3a78751035e4a5229bcf4d0d7e1b1c9c68eb301c61c6c39d8f570832054c2be84b51096230c43585370a6a13fc7718403005a0f0479984f31cae05840954ee389fe1d3c32086371e7e1404737815b00fa03ac24e857893fb1afc363937712ae184431b89670d4607ec4bc896f271a17f4342871b08ee3d3475980e3271e1cec7ab81530afa3b8c7a68f57083211dc36886c709fe14d443588c3109612dc93289fd0a4203ac0ad807ca4cb112c200833500523ccc22692651c3d4e3e9c7853d00fa03ac28789fca71f11dc3a7840513fa03ac03e85410add4e3676a897d0e754dae43387b791a21eda771c74f0af13b462a0807c930b4cf443b497d82ca3b424b7c6370c9e19040258051093a25bc39a897d13fa261245dc8d911761aea4fecf4d1e7e11ec71d49858da2013402886c70a4227f47ab85011e7d25f60268e6e92df1904025863700a21274026874f12de39bc4be833d1e1125f60278ee292df26144be92e9131d259e4ab937726d61b1c35f89670e761a6c308896f06b201f2175c05d0f22230c3fe82eaa717073c9b1d3630f7525be7ab8ef90da21b1c3218637009a012c02780511cde38ec77182d71e7e1484152850112dd4e1e9c38123271321a43d6c8d30f594dae26984cf26d54e1e20a8536a70b3c3c3c7538390d6230c9c0c7d903a5259e4b384d3098a4df63a7857492cf1cd434d86110b1e4dac25e937d0c6e012c321804f05ae01347848ef91cde38ec771833d054a259a9bfc0ff02654df63a7807d0a7a15ba955c15d026d1e6e955879aa6f71504794c4d300f925e6794874f0ea225e46b048039196200a794cf2925071d3c94148bd919622f435d5379918621aa9b9c7d526db23443d1536391861f629aec3b705a94a561da8f2892f325e46525255a67a205278dc7070a064af42e3484990923c3e469879a9dab059c768c0f500f925e61d08c5692af07ec9bb86cf0d8e18dc35f869f0d3a1ce49ae824301f2255c768807d252a01442eb897914a5255e4ab8ed1807e01047b18ec90b563cca4abc0f90d7e1b1c39c935d12ad25e67b18ee30b8a3cfa4abc6370d9e1b1c94a85d7048601f43a787430ea2279c4ca89cf0cca1c0476882f326c6255c1cd824f071225e492a92ba9da31d3c4f38751132a25b41d283b512f2083476a41fba6ee1b3c36386370ea21afc0fd936d26e6181c34f869d0b721ce42dd824301f2010403e929500a2175c4ef8995139e3b441c4820712ad3b4678d8ed10b8a3c3a9bbc6c70c6e1afc307869d26eb10b439b537383f63c7c9b9875119394dce6a5838b15614db60fd86d30d8e1afc1ac873b02c60cba9aec6c70d7e1cdc0b4873883f71afc36381fb0e72183c39d936d26e614e49ae53738a8a16247af53718af64d729b7c79b11a61ee29b6c6bf0d8e07ec39d854126b94dae2ad8f5ea6bb157c7af535780ba07dc3efd2750f1d07ee0fd87350c1e4d5c3ef86370d463d5c6878f5f0642395c2798f33008211941f5489f8a6e1e4e02e879310d91f7e9ab81fb0d361f7c9ae8385113d4d669ac8790a6d312dc9b3c86b26b3230c425489f8bfa183c12387431392351444f88e511aa1d6c9ac835913df)) (q (ReplayFast.packedGroup 6 0x1d2c91843f380920fca1fac04907e90fc602483f087ef01241fb47718e8e1dc22e4c59f0b911f1e46c87c690ab236442a488991b222323cac8e50f2921764728894909b239442e47cf91ca1f3a413c8ad104d1fa645687e88fc322b43f0479f915a1e7a3d4c8ad0f5120c6456884c905f22b4418477f91861dfa412c8c310491f9e46187e68f77230c3dd47af91861eba40fc8c3105d201e40f88068fa7207c3e947cd903e1f32432c88910c9216e444885a907b222441e47d191121f423e5c8890f95228e45b9312914322dc45a488f9196232242bc8cb10ad20a6465888e903b2074414487d903a228a437c81d10dd214640e8850906b207441a430b90fa0c2a411c87d11411ffe43e87fe8fd721f43f547e390fa1f8a400c8d310451f9646887e48d77230435d4797917e1aea3cac8b90d7518ce455863286172004185405d8f2e01723c7c79500b91e363c7805c8f031e3402e40178f02005a3bfc77f002d4e1e1eb86510dd2115404d829d03e216c240cc819103e23bc96352d98cba167c96c4873874e05d41b186b90e8e0d9431886b30c564b1c47388d910e61552984c74726110d863a5836086d31d2c1b443638e960d8a1b3c74b06cd1d563a287548eb71d143ad45538e92154a2a7c7490a9d15463a485508aab1d242aa45af8b3a16ba2d8c59d0b610f1e02883c689070144241519980964662955c04d2555238e3a788e2914f1d3c453532b80964caa44cc5a3113107ee3a681faa6ab09549aa42bf846e0afa959c04f256502b607880aca5e71684979433580a20cd2982c04d26094a9e3a892a6892b014424a52a3846a4a8a948c23b25214bc6044927e842b013c10a4217809e085a10cc04f04310876027821c88070144201440780a2101a200c05108010ffe02883fe880b0144202477d8e9e1df210dc04f0435082601f820887071d441c140b3807602ca057c03b015d07be2d381ee879b16941e6412b807a04aa065c04b0195033e02580ce8bb7168c2ed413b809a04ea09fc04d027d04f6026813c819b012c06640c78096031a064c04b019102c601d80b0816b00ec05a4137809a04da2ddc5a10b7516fe2d085be8bb3168c2ec45d78b46175a2eac5a30ba90f9602083e487c701041f143e980820fa21f3c04107cd0fae02083ea86f71d441bd437d8ea20df21bfc75106fd0e063a883808b7b16842de45c18b4217023b4c74d0ed11d9e3a687668ecb1d343b247638e9a1d8a913c04b244d45563a291549f77013c9784273871205d4934922a84df09cc1378fbaa70b031c04893778126191a9b8d13722ea069c81853598a52444a99dcd5918260b8c5f0532f880616941e486daa4d71b6c08e926aa5ff18fc13282630db64ad627384e900614a568c791ff0afa4802935c63f24d527c60a7803913e149ae31e809925a949961e5844924ab0094275522d890a162c26b522781da121c8cc51c784aa03b407982d724e20a62241c483078f0f1c20051b38d821b2439b5199812603228b6c04b009e0b5a8aac7490e96334a898c6ed0c0e1cda870c7110cea168c2fe933aa163411c15291ca8b731bb492085b8a15b132c2244741a27a06247e2473f8e7e1af43a050a99da2166a84acfd12156064c8cb508f82ce077a768c53f1da142160c381931f45408e0ae815b0e753f5e29e85209fa7408c87081b122413eae89490e9036240a27ccc01f004205f250bd0b122aa06347eb49fd96ce35044fbc1c7157127ae33a84bd0d45269e33a84c50d45265e33a860f09821a724b0c74513ed25364a7894d073a2542407c59f0cd21c24407495f92c2253c4a689510b3e19a4384820d04a6257a3b7c64f0dca094c1d2876e91af4cbc46b480f841a17223b7c66d0e8a1dba3c5c78b101d21c6372864f0eaf1d143ab475d8b463e6202fc9dd0e8a010429b81fb00be25944e389550c9e1b944bb875d1326093c1c4887111c6278c4fb92ba91c71c344534871861225944aa8389049e010429b89c70dca193c3a2839b13f91d764bb80410a6e271c372864f0cee1d147e78fb913c60e143ae88d511ca21c44718fab132e0eb4497499784be0c341c18903007e1bbc01e833113d63f4c39589a7142e265a7e9c16b1fa626e24f5c9a713d53eae7e789e3125e498433289cd0b461c3c7d54fd38c8e1b6c21a84df0aa93f3e38692f48fe322dc3f84fab8cee17f42eb82bb14a11dd6265847480bf27743a280410a6e00f401f87750d82168c36b805f138e25ac4c989cd0c9e1b94199833112ee0e141a3839d06120834384875d0682200c46d489b887648ba02fc05f00da1dd497885a300d200ec01f896b139a3ee41c8897705fa25541068ecb1c1209c475a4811831a39c23bac9dd008214dc01e805f003a00fc03681fb1f561dac3ba89c712d6264c2ce866d04a60e9410a8977076a3e643828309139a08348e391b30b56172444b889b11b222dc408880525760d041c2834706551dd67d58745008214dc4e3896b0c9e1b943368fb912ee0e1438283ab0ee93ee601e803f0dde493a7d5cfab00be01b400e82151f321d140208537007a00fc4e3896b13c627342ce864f0dca1c3433988a70cd21bbc1868333070a0e441b689550c8e092c21a92269f5f446c83e818d1f511dd63ae88d511ca238c3ba4fab93c61c341d988a68eb31d143ac4f998bfa1c3c44c4f4da262) (q (ReplayFast.packedGroup 6 0x314ca338ca106120e7c6ac94a71569519ea3394711a0215b469184e5296352c42a85471887652c42a9546790ea218462994670ada15aca38546790f61f4c43a886118a63404a3385691a2651cc55a8d2302de04bc385850929320fbc6ab8d4f1f9e4d2c1cd94b2a8cf314c2b8871525ea303c55a816f28cd517ea2f8764a98f1bac39d54c584aa0a6aa61c2550c8d53060ba83669b0336040ba8cc1113632d2a5fc4e30aa152f61eb85b0a977081c19954b9861a4bfc95354b7887619bc24054719a7a344ca388d229b0315442a984e308763602a5ac3730db5519e69e8d01295e519aa59cc0f1a4604bc0df80b91a0152c60b78ab4a95f071c55a548f86120e7ca4754ada602191aa55c0b9086e0acc3c486328ffb1ff44048354a76f1bd49db54a98eaa1fe43b854a7871605c4a3554a5a5fe0e02a51c6f524955286316854ea93f195c3aa47f581721fd2a4ec70f0bb5526e3359260a93304bc2938504a92f149c27a5495817206faa49c12f07de1422a48c30d0701523e43d92eb268223b4465862b24c121e60ba8a050aa218ac43c548d840e16ea99fd33f0681522e3829416a9130c341be52318cde48c2a43c26506fd519e1d49466855f02e433782aea20f06940d49106a90b04fc982811506f9520e3128754a9031b7c3738dbea8ff1e5446a531fa63e0732a3ec7910f4d51ee03b854c8a8f04bc38584e10a8d51e69a68552a8ef1b7c9ce5475825e4c6aa39c4e509c6365aa38c12f0e16149498d546f825e1c2c98d447f887602e4337847ea8db071c895546ba4d20d8aa34c15d0279519e21d80b90aa606ec3e9887aa8cb10fc2b854638472086aa30c07300ee075aa2fc6bd0d8a1df431d837aa8bb1a0412f88d2a8b701d40ee5459a56e154aa2bc16506b5515603884dca8a705b41b15451861a0cbaa27c36f02fd51360ac8136a8971eb43c65449840e1702a23c6e7273a511695b895ea887093c1b254418d06191aa1fc4e109e950f61b783b6a87709641bd5439861a1b6aa1bc25f077550d620d82330d8f1b1c25954338df21b7ca0f543191ce50be3c18754a85b193c3728754a8570244067542984b24a9aa13c08b24ed50960fe8296a82f138ca0b54238f96067aa10d41b0b05507e919854f0c4618a43aa87f90ed9505e373897d2466153c4739416a83b14a42c1541b910221fc3c192290eaa187c3b65419a452153ca0bc6290ed950562ee873683b705bc0ed54138bba0fb42ea5411a5d61542a07c0b9208d50363fc8756a8171d5ca04c85b11bd501e1e083fea70b4e1446f54058eae4cdc1b1539782da4e5a432c8650f2d4f8e36f86fd2796149c91783ed10ea4f8c2ea54038dc2139429393b8a80315643b153ff8cf21c4c21184310ba94ff633c87130bb6175411d861c8c0714fc3018736a7f7069488540c184c2030416c53f9a352468c23d902aa7ef08ec10a53f591be1d529f9c1ed04294fc6373939ca7df0f6440e805ca7db1bc43b153eb8846109439b53e9a38e12729f3c8d90e3e4f9642e88c4a7c7223c9f0c5dd0e3d4f7e8d591a30a0243aa305c78310bd16e630585b887c30f8492553b987ae4ee29eec08f018d4f6e375934f08621cea9ecc783118d4f5e1c983b2a7ab4f3c39b53d382264f460ad8136a79f091c30b53398a4a22764be9338908f10ec2728897113a4b9442388650aaa12040d88508a79b0b6416d825d04314f2e2728527245e140c9e4c86110e94f1e3118756a78b089c3c853c384be0dea9e0d3b30aa54efe1d3881910e54ef604780cea77746c48d5871d23114a163289284a7734c5c4af53b7840e0cb29dac8e725ca257a9d9d2b70ead4ec632b8756a74b071c0b793a492fb4b943c1897ca75f04d49d6c7b70f014eae378924aa5db1c4403b853d0e7e4bb439d53a9811e4caa9d3c08f0191076e0e381daa74b15449d1d2530b054e862d684f510b6224a9cfc55d0ec54e7632a8754a72f094c9cb539b8dbe4dfe32a937f27334adc3aa539787161d5c99b8364a72b03b40665393908a21da9c8c52d0afd4e3e07b81d6a70b1e1c2bf537f89ca4dee21c854ea6a740ac0d6900aa69f1bac39c5335848a185a993c43b0a9d4c5e27a885710e94c4e0898136a60f1b8c296871e8fff1e3c3ff82eca5db1bb430b528587ae16b293cc5290e3d499e122861a9087210c4308502a47f03ac06652318496228a916c3c108054896293871e92bf10e4917494d929a257a72bc7451cad155e3a5855690731d1441c4273849e09ca8e3c04b27090bc617891c6a15b12148564f1b8b3e3c6a7ebc4d126f5286e21c9266940b0e7c9a7497d8e8a4d4a472c04f25d916e62d085b88feb167c3fa48d98e0e4c9a469c74f262d234602892248f0b19643c248cb8e9648fa464c45b245922a63a888a89187065450248c1808a4dfa45fc24312f922e63a38a1a916f1c447eb48b58e924cd209cc04d027122b63a393069157022493c489581e24a121b2c74b06c916b62ce85ac824300d409045c78b3e171a0fbc03703ed07e601b81f883eb00dc0fa43db80720f6a1ecc03907b10f7601c83dc814b00cc05240a180660282051c0330145029e01980a6826b011409a4133808a04ca098c0450261049601a81248177010c05d40bf808602fa05ec0430179084602382108427011c109420f808e083a093c035024d048e01a8122911b) (ReplayFast.packedGroup 6 0x14741924515904e21b2192c515008e40c4024904d252241642e99055064a01e403d841f027641240858ff70dde13cc50a871d06b640ea192c5d320aa0124826804720624a4482c813f0a2a00b40858ff70dde1bd41f3904909e62854506871d0b5640ec192902c8ba70124826851502ba108c37785488a2b011c8188049209a38ec71c8a2102ba1454211813b005a577c2e9840294432884024851d209958f63eb96398f5a0482510c047206201248268a210ba658e2b1dc7d903a158e671c8e3b1493577c09f4a21a0aa011c8188049209a48b4824963924e24a4481685bf20b216ac5068a210a4e2922b1cd2912c72056c39f563982764a44015873f2c6f08e410c56358216055c09d563381e249daaabc4e52aad58c6189826306f54fde2ed93f70ba957d637095f4ac5f03c407c846e8d331a64323562d81ea423ab15c4e50aa958a638292c6ac0b1d745289627046e5812a73c6eb29cd589e33885fd0d395896296889cac472314391541f8e061394a0f5621a81a1db2b0fc4cb0d3923662cf88d8ac3b01c409e561b8eaa4adc99356198e864c9a929d2532721585e3aa9615a7b21c7a9fad2eb0c964fd22f3c22d0bcd4f9e330859f0bca4f9ab09c15b0279584642e88d4a7031e449c0560f8bd61c7a94cc5a3253158361e785acac1748a49965609847a0bf2af9d5f30e3d581e38f93e50b8d581607c82fcac074b1c3158360ac03113c24f869cabff17e4338869c9127224443b483d907a224a920c3eb08564902afec42b07d557ee422847c90074c9c97588df0eb50d0e35686a70d561b744018861068614141a385230e7557e6366832cabef0c34927832d02c204aaafac5eb0b5957ce44488c6abe3059c9c755efa4524b1aaf6c38b0eb557ae966876ca9731d44a5c55e98dce1d529f9c60527e6176aaf2d5e52555579e308805f00f9579608a81172bc71cbc39486daabc304ecaefc117022a1b6aaeec08701ce49dc0579567018e576e21f868329851eae41a87aaabb303a40ea55d789e6575607f8124aba718e4237549d8c2e527430e55d188c6191aae7c31304c60e023d9c121069a20343d955cd82be04aa108c5c50421572e071884b096211dcab355c9a52e0f8aae3c7e5041e0a8406355c58c8a11c2ae1c6950c8d57060c98122ab7f04040c38122a707016c02c8055270614c2adec5950d4556ee37a85c0ab7320d43e055b789e60efc1ec45ed80e202ba2f3c047006e07842f382110fca1f743c085ed03ed1e861ec881d0f4156d6217842d00f601e41ad95b38dde1cdaad8c0f909b956be038854aab5b11a426e55ab81e6136aad4d58d09b953fe03b94feab4f04c4008820eab4b109420255a38c7211c23dac81d0f694d5e0b3854a8bcf00dc2f385df26ad568603d807309b5567e39a861aab3b044c955559b81de423aaccc12b0a9a565e377810ea59f192c967559588221e42ac9c0f909b6564603d8302ab1f191414b558d88ba191aac5c50f0a89046608c808906e6060aac4c1190db5561e07f8122ab0b16542a25583846a0852ac0c5b70c3955fe090800b014155f627f8544aaf7043409555798b6e0f9aabbc101031a048aabac4890a3a0ffaab9c089015d55c604a817c8fc71f8c3d9556f878248b42fd83e6aadb020405e80a30f4b3c3c3d2556b8242545c0995569810202fa2d9c5b307cd559e04380e70191559635786b72ac74b1c91d8360aac3022c07980aea59f4b3c3aa555f847e0822aaec0f524e5556e0d581452a92041c3d387bb02654bbe02092eeaab310642be80e30f45555e37e85290a0555561469276aaa7187c96355518f2a2312aa7c309107155363598360aa97035c06a917caa93021405e554781c6036480e554588323d12427c823109d550e0b08332aa830b041dd553f81d60b044bc91c6aa7b1e3c41185f6aa7701e403d835aaa6b01cca9a553989ca13846d3553782b60d6aa9ac07106b554ce03c835aa45b107c916553183c207d2a97c291041154b616080eb05f954ae67684a11a0154a61869527870250dc1be5525871a195c3ad437f84b20dfaa91c16728b61512a90c47b0a11547e27084f8aa3b03bc05a551b82b204f2a8cc0e90199545e3d687b8aa2b02240be5513811e05f2a88c0e70169543e33692c6a04306c4810550d8de60e4c3b2550b87060c5409f48658b3e21926c0cd811a6154261d8825f25ea1b341c155078dbe1d62a81c38d2a0554162709498aa071b9c9d8550186fa0dfc366863b0ef952f632894bca9ff01c418154fd84be0e0a1e4c3c909d553ee21c8454a9db4c74a7654f9a61a1f12a7bc6f90ee153d647694d0a9e71b6ca78c11b29df13ac014817ca8bb0ec4a2e54ed90da14caa75c59d246153a63758736a9cf0e543b254e58e061dc2a71c11302755386314854ea9bf23b446f87730ee2187ca6ec6a70ea9535e0bf912aa9630ecc3be4d81a9624bac4768d8129ae356aa58cd1309c652c2a0ac5232829536e3828c52a99721ec975934111da532aa6cc0710255535ea688c52a9ab19ec38b83fd0ba9534e218861ca9a30eb445654cf82de1542a66c3af0ee1532e1d3877329931dc431586b306d151ce1d7866d0ee551c69848cb4a8cf1b9c3ac4d81a8ce32840ba94711b0215442b69472a8e351c46299467194205d4184839f10f64d041b194b3870a529e3798764a8e3)))) (q (q (ReplayFast.packedGroup 6 0x50e63a89438af4b0c3c1889300af470ae4bd0c0eb238d5e7e21b844eaf3b22c4349579b8dd65002bccc6c30d961ceabcbc42108015d7e0af81d4ab5f5c34083975e85b701d4ad742d385b618ec169579587122a7abc9c8dd112216c23e8c7d103755e4607493a68fa31f44476578f81de5e360449276af171c1c29393e6af131b7cb104f1b87de178478d55878286561abc3c51d027521b698e886d0a695e160719380ab13046cac457838102034c05141f78516191a00ac01503ed5e0603b807303a95dfeac680aeaefb008400d8163085a01f2bbdc42300f95c460429710ae3b062401980e3028a5c72087c72d0e66043aabac4212ae9075e2c981d6aef3108424683feaeef1264ab3577582464e2429943f787ee20d402e57738b1a0762bb8d31d0fb6073ab60c0f32d815dbe24880ed01915db60c381a5039d5dae2c881d8aed3063404180df12ae5d02bb3c59703ad5d962cb81670a995d8e09a9761ab720fd2bafd24902615d762db8618ac7b58f40e9575b8ba20862bacc16906b55d5e0c6973eaeab10ac1f35753884a100aba8c46b015d5d3e0b487352e9b10c42a45683ad060732ba5c0ef015d58e627f813c905b58e4416574981de49daba3c3c1083e0f8aba2c46709ad5d0e2148544ae83037c22680a2ae7f020c051573d881a0fc29c5c145034a4e2c099573b848e01f2b9cc16701d20772b9bc80d0f7d5cd604080d301795cce303869eae63108c1ff572f8fae074ab96c08701ce02ba944c24125115cae044927aae530434a2d559580925652b93c6ef061a4682b92c01b004201f2b91c019003e01f2acbd59702555c86087812aaaff3c3cabf571f80e201d42a6571d808a069498f571babbe4aaab8cc3c307c95c5e00580a2ae2b11ac1f155bf829656fab89c08b011a191ab77c42d02ba5bbaabcc42b2af15c4623d80bcae1f06c415280baae1b06c4aa456e1806a5b82b85c035029e1064b70570981021134052570781ce49da243c4870926191a162c40b077e0fc41ec880110590ae615c82c50c8d5c162808132ae070404090428180ee01e42e8861a84ef09dc3128280ab0310acac057018b1a075a3f5c78f101a0d32109c7eb04255bfe09193890a615bf624b9198a8b7058c095525b80ea496a9abc16728b64d5ab7dc499274d58ee070963aadf3107c24c9406a4bf03e492f40cb857a085c01380caadef00e420a931c9ee7021405d48c391863dcc0c58f7cadeb1b041cb8764adbb5b740cb818b1c055bce14b829d2de303c405748978a0239aa444c889112d5bbe2898544addb023c96a555b81aa556ab75ce870afa3a12b0cc4e32c3125be4b78ca718b25ba61cf8b6892df25bc1d083a716655b9e2be8f00adcb03547184add89e62b72b5fce3f029e3a9a6d7c5e51b5d3cbe2d085a31a92351c796c5e51a8935ee2ef8d7a9d8b3cb479784131e892566b5f89591d895b8e0a9814b1c9d5b8698e87b102455b7e0738087018d5b7673e81891c1d5b6e01f803b05395b6631f86d70d820a6ca46832eadaf009409556d5a63a1c744058354ada7058c2a656d182560cbab67c0e501ae38c2b66c42907cd5b2e2d085a52d655b260ab810b02555b1e07a96c582be077ab61c15f01de077aa99c5a30b42091ca998618ad8311a40575543aa860d6ab5fc22d044e3ad2796c41b082e3cb23efc1e10fbd5af6b5e8195031638f2b5ece47030e39f2b5dc1612af55ae62d085a507d15ad6b5a878cad6f036c0718e14aaff1eb4abf56b58f5a049ab59c46b07d15ac607582c106055abeb508e0f0326391ab50c1952d415ab600f8061015d5aae5878e8cad53090c1ad56a79e8a15f47a856a5808e010c71556a3a53e0862b50c1971bfd3b2e7658ef504463b7a765c231044e3b2ab2ec4232cb95a7e727857d1c995a7675281871d095a6e34d93cead33061cb4bc10113e15a565878f60ad273b7c77a9691854a38da779c68d1de55a3e0ac81d4ad1b1f2c40b4db98bbe355a6d9cdb30bbe36e2b45c13326d614c2b44c5df1aa15a1e2f285eb160559d6069931c961f59d45875685954a2aa41eb8ab0ad071f543db8130ad03109cb30567f9e061c747a7547b8b461684218947aacfb009405756479936591c6a1547ba8f61862750c5ab1d4159d62d196750bca2acab3dc1450265398e02480451cc559e636486d50b4616942908489080159de7b08f550e3a3c1ab3ac5a10b462c2c2f08b04a95f52bc5b156738b46169c10c5671838e2a22b37cf430afa3d3ab36c3672cd718c42aa53a18ca20f5c9d056699e6213cc7aa56678922559ab32c4e50aa1598e17d86a2acc316842d283e6acbf208c3c7565d8b4616942878402acb73c3c05056599eaa3d242be8eb0acaf119421383e4acab0be4123869eaca71b043b15651867a3962a46c03d29192c3e2d085a315bf2c1c58785df16192b762d085a315c22b7c2ef8adcac9f109c079846709b959362d085a300ce019430b564b9c32064c728564984320b52ad6c0f32b5958ee3c8963aac8f168c69d8c0b189a0e941068ed2ac8b423c39d564381e6135ab20c60f0d394dd636486c1085e4dd29f5c6c90d824faab1fc2f30d3d5236086808925a941262d085a300f201dc30b502d90f64d041b14a218876154a50ac0f909b5283637a948c864b0114192900a8f271e4c29845d387820f9a192c049209a) (q (ReplayFast.packedGroup 6 0xfaa442c8a1110962c637885c0b15f010401f85c0b15b1774a6a53b989c64ee2666c3d7199961a62709868a48f1bd435092470b7562ae293989ba44a626c27a58a98cee0eeac53d70709396296b8980b2b0db2354986984b09c6236c42b88dd107661b4a7d58a3a56e50b241cc3090dce20e2c2dd85b06cd20e62708838b1430c341c1589f8b560f6aa90c12f0e1654840df589d831a3ed2c4dc5dd079e492ac4cc3bb2851625e38785d4b12b10dc45148398e1620e2c49c18709f11fa602780510bb5083e10787e90f79553e37f954eb1231bd4a1c4849909212c22e4c65d0bca1bec2e4588fa6e6073ac46c035007213eac45c17524616226038967cb10f047c27c58858dea0f82aacc6530b59216e21b95588f2f13d442d8796b1074d341b258818cce2292912c6e3244961fe2aa863106c960de3719836a92f1384a4b587d87ae57d2c3dc089030561e61f38474b0ef05c4c25566da61a495cb3652258dfa4892c3ac0e3271561ce03c987180ee1872a7cd84b29f20682c37c8130aaa18b445e56f3840e618c01496f2b0db063427d41ef861e07bac35c6790e26175ac34c52709f1619e12488a2b0cb1d2c43a887b117a4d043178368908f0fbc42388d883df095c0f7585f8052617ac31d449141a10ac1f15861887e11c2c2fc02d03096176ac48184a9771bd4a5d585b8d6e228a13ec09f0cb209f2c2cc07700e20bf2c2bd083031a3eb2c2ad0a51f96064c8c647f3a5ca1fcac29c6591145614612182fcb09f06648c6584d84b20c341c88380a8530e44a14523189c610ec2aa509b8c9a48c27e1d09b227606347e1446188c2191aa7ec3b129f9610637483d73082612e2719846b09353fcc17584788721552c22d713015d610eb7980890539610644985b0b07f03c405a583d8c7211b2880c6630d2140fe81f918d0356440296fc02925bd0f0e1e183e2b077017442884b0b07301d403c81d4b06f1bf42938722a2ff45fc84d8187227560d6079978cb0670b541698683274d4fa631d863f0c8a4fa2c18c15d027560be07a81d4b05b09141824def8bca37bac15c097011211c2c14d58902f9609e03a9332b04b138c2aa5823a7ee18e41e6582181f20c121e5c3cb09d5607e16a932b05b90c4e18997f90705607633383ef108e172ac0dc74909c622eac0cc35b06615e2e371978a94374cf42e54633887218cc451934110ee286ab68c0890165557e18696d1021a493caaf832eada30c34afb820900ee08fcb6858178fee2012afcc6bd2bf1509612b9424b02b097c95358138cee0bcc34f82970bba07c4c074c6f8df21c14637581185be1a92c07c64f0dca16baa2cc43928b250b2c06d543065907be0fe81ee898f133426352d782de4b5ac05c259052d6026bfc95ceb00f1b843728dc2b00b229c35e8764b007091c30e58018e1a1df2bffc5e1101d3cce799875c8aaf05d43b987710c5618a43588556affb10941ff57fb8eae1fe4a6847d18cda02e43e892c6aff3009c015817ca78310e49e057f7804e095cb79540da81a4b1a794c4d11e514cfe384820d267e5fd62ef880e9b5f17ac6d75647876a591aa55c66f295556a607995a8abcf183caf354a58ea25292bd4c6412f5150c63259430aeeb053cbba47b3829a1eca9f9c6cd27e54f9e38393e6aab3054caac53cb8dfa4f2aa4cc70b29314bfe3a892fea65f014499757e58e0a5f92bf9c0712af514562078514af831074be0543f8dce50faad7c1b12b5d5c9e3a89726a717041c9c557898df25e22b87c0852e1d5db60a2976caacb189cab255058e1654129dcc6e927714bb603c92ecafc70c24bf157e18cf25f82b14c65f2c51049e0a68126afe30534b81571181b25c42b82c1492e095c2606c9708aa630884a9840cb81d6032aae0c14b2b8155b6069956cab6f103cadb55d78292575a108c22704215fbe11581f4ab3f091cacf556f885655ba301c70f0c055fb62148548afa703c4be9575d84825d72bf5c4912729122e212848aaf5710bcbd556ef8b1e5bbaac0c2412b015d6e11d975aae2b10a4b8a55f58c9257d246cc66711b116ce21585b2aad3034cab4552f847a54baaa5c0d92a95551e07295469183050c460489584862252b83c0872e0d5fa60af957a864b010c19245d3883e174abf3c4292cc1512637a9448a80f107ca0344838842120a19ac41f06694a8e01f92a2afcb0e8440c92baafc7093c1d08360afc31c4c9fb57a9ab12025c0c25431a86258a2b7fc3112f5153160a796fe8c130bcca6243e18c120f82befc1710aa55f761cb94a6afb7154cbecc4d9258d558e30f86252ac55f5e159863109015f56218854ca6bf090c9af57d3847a0a4418257d1848a187228ac149077e14041ee85150a650c9e0b083272e415f3e07980b4af9b10842448404aebb10acbae57cb808a05243c857c9a9460822be3c6ed0b75207e23d80d90f3a1e6440f936d07e2003c05f42cf84c20b3c9bb57c581da12449d357c38d061272be0c2332f7f05543c857bd82560094b92820324ed002601c88250f2200241ec57bb81e25e32bdccf0f2f055ede07984692ae55ed601183e6af670b2c32357b1834e3dcabbec1632efa04aabd7c63b052d5eb68d08300a4bf091492f45cd812e0254323448b8b9a122c20057ab8d36499a979d2f304315ea61878030ab07079cac152978cea4a5abd3c715114d) (ReplayFast.packedGroup 6 0x4c1a676c6e30f2e17ac6765551873e64524d1c30913454d262ce95510dc148ee6a685eb1ab548e607f956aa46b4d24afc923511ce48e437f95f524762ab2afcd23511ce48e455497e317a948ee1d083092fc648ec5ec5235afba64f2390c71b040e2834a2496f3246a5fdc2ee97470c76095439093f7068e57e2c9ed94b327a0e2c36f83a10dfe0c2455495ef1559653632795e8b2970e8437f83091572345cb078d34b2930f041f2566ba4724b94b35563f8cee58faca3c6750939614e3359852b18b19c4c6259458dfe1c7cca28722ac1b1a8423685dd2c19651638e85830afe038c20d9918aaa7231c46287832452554aa56c67529595a2e0a4968ab12b1954c4a55f58dfe1b8cafa59438e9619b412988a2b2330d2c1a4931ea4a31d2c127864d114548ee0b89251247557d6184874b2be9583e0b89918abeb138cafa4fd1a32e065c7e846e18dc2583a6b1c4a70956358ac99c74d326564663a586e309c664629dad3b5258d5596ab29562afb763f4938523b86d218ac31897da8aaf21cc91d8556b2834d04477881725d6139496386290aa964fe33b82d6b27b1bfc36f940cb08f05c4c2359358c564b1aab1c66b258d2bc6578950514ed503618483a12ac61d5cc9a940cb277095416b59398c721a7aa11d423102d64deb9682d6b23b1c5c33e85d6b2230a0c32358f783223edac55c4cb0d49176633885d88f2f16741eb879687bf4b8c01883df08d961fe69c8c4cb0df1b8cc555865817252da69cd8652a1a61bc6a18d39070a35043718d2b30fe1d6269ccd3919d261bc6a18d410dc64e74c3f8d2ab1e7096417e4d39b0ca61bc6a18d41138627043718d2b30fe1d54a4f942d0c962f6c69c8d3d04b21684339929b30124d449718381021a52eac3fcb5d11b62354430930d3256226cc798d1cb0df350437f9910a793138c37f85272791619637f98f707361b8c64d874b061264741c28aaf1a56138c0b8986530de61fac8ed93719360c243a586ff31ee0e6c37192631a7216745578d2b09c66472c9bcc9b31ee0e6c3718d41155e0e2caa784e31a555036ab1940cabdf138caf7593591aa18ac92b92bab2336194c379918b2671a0cc5a593184960b8c13d592f82e22e6ac96c30906d164ae37f852728e9645618487493229640608a813e92c325841b058fd8ce26402af7d8fd0c42189caf78754b0c71bd4c3158d782de635c3b658edaa0605bcc7858698dc661a2c4dc64b0ea952ae1d4859f29556096316930d3049606e12192a4abef0c34199810d2bed51fe97284e30aaa18b4c0d43fb8b3a51fca1643cd87f60f32c31c5270dc6626a91ad44930c628341039235005201cc12298ecafc70e1cbf15929849e5f92c93c23f2f5e59529e5c43b2795528646d88d5117a4c34a50488db126223250dca1b10c564961c58838b2470b4c11d93cca85f50bc4635921885e135ac8fc65f286152ae10694aab23b05c445e9865102659aac8cc1712cd759ac1b455f5a692636c4748627117957ce2f595f32be963dec8c950d31ed4f26097816f26364f242a85853886e614ac8dc66b258e239c972889ab233646464d45c9841a1722c8ccc4d0dfe1b8c5ae8d2b322f0e7c184874b09c664560ba990f0aaa644e318862d0fde232ac7bcd41189a1bfcc7b8d433223505c69558fd8e8a22ec45e88e711b6554ac7bd8f71a3a31346a08d2b12fa217c37f85272636231c38d8301306e0cecc7e58f79a82313437f86e30ada33ec6958b5d09c6226cc878c9b285263dac87c39f061205d4c32590d8df24c52969c8b909b24b4ac85c65f25a5636e3a4876d11d2636c473585b870e093c326985ab16f1b8c27098b6b213168c3098f60b1571384c55574b81125d2ac4dc79510a62314c4d5811813e0f5c329889110761fc4942845704fa177424f9810ad1b05b4921968d034142ee0c390bab20f17340bd5905917a21d42a75903816e0b72c80c5f90d3d63fe3be867f0ae163f62af920aaaa7554c3aa58fb87be0f32c7cc66b0ed963de3718d2b19f62f6c32b93989bd717ac6f558f587161d62a09c6fd0a4e1384430888f0a06504c91258f38ada33ea9e5c3ef279563c695b94be819708dc06558ef81d20322c76c0af053d63ae90092070e3a47aac74d7cf307e1a8ac73c7150db5619e18d86daa1ef00fc01e8332a06745dc87b81ab20654e1e41d88910b3a1944c339386a5c34b844af58e58bf25352c71c175299615429cfc6f3273d580632883d7087219cc4af8877112220ecb009284b1c357f41f584270d3958062ee9600b1bf42fc91084f3242563760779272b1b722f497294a08d771d1c35d58a7897a629cc6158d9846a085aaf7d5ef11a9580e3c18758aacb136499346bbaaca1aec45e934111d2580aab2c62f2ac9635e26c94beaf13197cbc453118cee4c42c6ad20123f613cc85358d38102034c05254c38cee530ac68c4290a99633e11b82fcb103167c21d9880b19b1d3c3409310ab2301d4ac858cba35e42fc0c98fe4a7334e6444d58c982da44aac63c3750c8d63162fc86a0b18712f4c30534da69a52fa3f9c7f3055d630682291090356465ac5fc4bd317b10fc23758bb884e0faac5cc175309561762e6985c9f2706647c953a3a74652fa929c4a724a6226ac38d7d5086261c29e1c3b12785175633c85d4b16f1bf4aa89224b16b5bd4a6158b38852))) (q (ReplayFast.packedGroup 6 0x76c1008be3013e1594b87420183b6350c0d186df19e64e7446d888f0dfe3464b06930683b7068c6ad86df19e64e7446d888f11ba2244aa78ca70dfe3464c3e8d4d061a076c5f183910e41076e67986df273a23744488d1930fa353437a88db111e215c3f8883b0c960e349688d0703b648942b38d2883b74b44683809f0bba17946aa94d51a5260dcc348347023e0cc40f88277246e1a34318845283471b7caa78ca70b3e33cc32a81a31aaa076c5f1838d0eae2374448883b0fe208041038d4d1d5e3462103c09f0dea17e41034201813e17741008d4d0dea081e92585bb079e07c492e4201813e08042d594fb1a6d08063c28d1883b733cc32a8391309a09640b5984303e2081c6a68d37308234620d1c59f2a9e329c2e181a317c60e44c268259308607c410392711a9a52f42f0980f182a222c42e97fe8347167c679865503b615ecaa78ca70d0a1b7c4f389e313ca278437f838d013e1d5c46e88db11be224441d87f1267a223c3e592c31a0e130c33a88a5182a08046a685e1301e07ccaac83d31a6e10e422981a30f46038c9a4819e83471bfc1a5872502a6053c0d1420184be027c34287510b421bd4988843508aa114c1e784132b76492c0f882010bba09dc91b94ad01ca18ac128824d01fa12d42e3884b077e1dfa961c59f19e60e349618d18a69305bc5b452c38dbe19543ab88d5261a491e44d8d368b971394993459f8b3e1b7c38d954f194e172c0ed48a584965ffc4078d4d0bba491a2e5cbe3071a195c2e586750cee19c46838c151aaa092c3ab8d37269223522e5cbe3071a195c26587512c3e1a8c2e588a5087e34dc683875711aa4c3444d8d18914b132c351961f048a0c3498886c10b4e168c2d082090c3201e421596a908de0cc4b6b96328b9709142ee8be3071a195c3a28c1505fa1d5c46e8891267a172c40786451aaa58bc2fc83cf2ab235322e5c5dd267a203c6aa85a3253217e43238d071a9a10d4a75459f83b6132caa78ca72852167c35182f30775167eaa78ca7315250a223cd80f10d650b20edd54f194e076c679847917c615d433a843f28ee4b0ca168d4c88f3553c65381db19e6350c36f87450dfe195ca4f88dd11aa237c99e878728ee341cb07865b0cee19c460a8d55049608342cf88a50b9611e49c88d18ac1f350c36f949f26423462a3bc8db111e350c37f84bd0cea1a742ee93071a31076ea3b88df0f96583c5f1838d03b55c3e7f296d12e0e54748b49057235e069c5b441db97c6350c69b81db16d1583ea3b88dd1122112c1c89429309a0964c2182071a9a604c1dd560d8bba283491d55f985e60a62afac4712f765832acfc1711441553e91a83491a3152f633b825505e664dc14d4557874e155aa4cc2f9324d51fe2d09908a6931d24c4053118ea24c42942c417313d495e0c9984e8627098c189481f881a207a8e7c0d72e1d46f62d098909eb71ba4a5e4f538e9a62d2757c6e9250937c637498069a7310c4acf48bb8bc237c2446c6512f3d220e1c38d612fba2f8a2eac7130ba9204e265847108ea568c22097552c3d18be26586a286cf21d443d88bd268218bc1b346218de61d8a2c3c1eb04390d26a3f834909c2138c68d43498dfe0c242c3947f0e360d2469c83010a5a3d4c40943498b0e51fc37186ff061215ec409862f0b3e1884316875511b6235442b8861111e495cc468f5b1106149cc9e9837244a3d4c27a834b0692165c2ca84171d5e3d1c446978491071b8c2c3875511aa4c34afc947f0dfe0c2444195f50716553c1cd934b1b8d220e9178ae490271b8c3a583fb117a236cc7a8aab30c62ac23cbc1932ad9161e2c395f928fe1bfc38d83090f2e34e4180852d1ea51e5e2cf87970a4e3d4c2c48f5a8f2f2aac690934b0736583c68d45878dc61bfc184874b117a22ec43a88c732961c7c2ee98cf0b0e1d2c37f83090dc622ec42f94990f2a214c27a83cf329e1bcc9258b5e8b0f57e43a583090dc61bfc45e881310ea1e54ca588bb118e1c7c42984f50b561c6ca3f872326921e5c18091bd0bba633c69c994f10be52642d4993d082e62344418b630de65f7433992a30d3e1d9434e91cf01f208f41c2849f06720bf41b18587241a0b04c49991901aa4152676c6732c3d1e5e37187970bba33b4339961f19e21bcc3b1858b0d3933b66ac8ced28031bcca00594f8e961bfc18486e31176217ca4c8b66b19f0c24371874b0dfe1e5442995f9117a21d4ca584f5079e22ec463871f0bba51fc69386f32496347c9a487970bc2348c6728d210ce61c4c9a588990d3a1a7cbee84cf0576633aca5d47f0a5a149cc3f8aab1a4e1bcca008ce530ee346a446c38b111964f602480450a0d64561cf8368a7b34f64a1658c980da00fc01e806b06b60caabcfc3d72f3d609603884d6a7b317849ec579f89425e7abfbc1c723355f8e440857ea8ff51fc556835d2fc634e40bf81d916b658460e398c8a8ff1bfcafc947f0e2a0c24bfb960f0736229aa3fd7e31a7257e4bfb86ff0dc6138caa8830902e251fc440856d16c658445aa57f78dfe1b8c271955114c15f8e2b495f8a8a70c241cf9452ade71984253868eabf348d4afc8d36ac23129c9c855f9a46a1bfc1848abb2dd2583aafac17109c61d2cc7a88db11aa609445e53218a5a236c46f888f0f0e4c1c990857ea7b34f64983556ba85a5844bff53e5a7ca) (q (ReplayFast.packedGroup 6 0x52fc379884f02de2a4a59bc6f318ad27de42789298de634d2493c84f0de62d9ca688c56909f2274c0386c704da1be4a0b8c4b29a22d6a3b6c38b15511b1e3798d170eda2d5a1a5c34b0d8e1db441ec6f31a2d1db613686f9113a1b7432794a9075a311a363c34b04da1be444e86dd0a5a1b1c3b6994d24ba506c46d81c710ae223caac93070e4624146a5476d8af61bcc4fe883c8d8f0d2c379826d0a5a2274a6888e70f066534476878713ee160a1a5c84f04da227437986dd16661be45a18b6716ae24b4498864f2bd214b492e94a9283615fc46e88db11aa0e6c071888f245250a498386e10e4665143b694af162e17bc2f8834b0c5619acaa686c6909f09b444e86f3246a213c4738783167e193caf48b56909f09b491a86f3167e09b437c92350eda187c42795e92bda299a427c26d0dba237c3c388db111e1be459b8927125214b49838d4b0e4509b63778b6504da5f640e3857b0de620f60ec855f235d17d641e979e8b031494a8f444f833a13cc2c0436587460d92136c6ef17d2357c136844e896b0e24a06444fae761bbc68a8bdf16ca3664699426d84da1bbc2278d03113a5cec32792e91a65113e377889d2e76193ca3786dd0d821afc33a95db25f22adc6088ca3074a4e5c5b2426d8dde34fc3778d15113a5cec13688dd285909b63778cef26fe5ceca37889d0dde09b425a88911eb607c41eb883b0c9e1d142ce8d0317be19ac21b989508aa113c124809b2bf2304225ac891113a3abc2ee946f0dde19d42618bdf0d420bcc608947316c9113e336859d30824e1a136d73b112222747ad8eaf045a0f5c41d864f0e8a51bc342859d0dde09b4c0898431076228c22784550cca106c06f85f5109e12d2c21c4391a6561061c89943194509b641d843704da614ac08c63104d955361c69810a6ff239c3c1889d285a5cea6c1d22f25d6537a6b3c7730ee218acaa64be997d21bbc6994be997d21bbcb9d889d0c9e1b74c204be98dde2d945f486ef0ada340a5f4c6ef2e762fa46c18d671b3363b455b4d8389c65cecc31889c9acf2fa43778bdf1946610ca37889d0dde1b0435f82591a7e340c69292970a4a4ee46774be98dde5ceca378673113a1b743608d991b061394c278be930c6330c97c937f1acd618e0ba98a30aa1613e3778d152e7663b4bec58438dba1bbc44e973b0ad634cc681864f30834e6468a5813a766226a936c38b24d94d16385991689f7138c1eb84faa5a35ebc35152bb8872138c32883d70e8e1674968895f277221dc43a88911076228c42b8eaf08aa113c33284fb045a106c06f814f2689286e50d85088fdf1d1c18487ef25752ee62ef8bb8b00f239c3c1942cafb31bbc55b4c6f98de4c52bc2c70518a95db63819416a8df1bbc62a86ef28de5db41d68b64aedb51bcb9d86dd0dde647c6ab570f8cbe1dcaa37c6ef2eda340ca3786ef1a7e15acb87546faeda1bbc6819785113a5cec327970f0dde34542b695e91a4a34cc46d852510c251bc62a57858dde2d92bb6d73b113a193c37786dd1a2a4e64699573b8dde1bcc6ae48478e0e211ab87c6ef1abd597ec7895e890d73abc4358756a93f138c327961a913b1bbc37a889d1a9151de382940c913b227437a8d0e9a9708cc296857f08361faa44ec6f51a96227469686f9282d504e21282410c39227637a8d2d113a61fca4f856928ee19e46a586f51a3e4f8e36e86bd27c6504c311960f91b61d52b06c64b2bd1569e2378564a9d7624ca5f549f8dea527a3f9c7f3113552de43b8845296d51dea759476aab300d401c84fca9d72274c3f86f51a8a34b42b5856919fa4f2c68f47eb8b0615fc0a880e30fd52276a75852d1a961bd444e8d2ca9d71bd45af81c7156152f6340877ca8ef51dc6a586fb0dea527ca0b8d2ca93f068c64354778dea35126dfc513060136de37d864b0bca585a6d9c4a711364e4c23f4d4b8dea1bcc6a548b9afb222e26d8cdb11b7e17846db4daf9b5e36caa20c349151937ce2f285df1be5336666c93b919594d263769348a843181c352426d84da11529a4c6730e1a16e29a2d65f0be94b464af88931eb54b0e0d79056a4bb1b9c29686f92841491e21184028b73181cb9991310b721a749a28738830b023c0c2523b885e5cea694c6f90ed930e63b9897d11cd30de3558754914b229461b49e5846e07ac15a8214914b535461c485d8dc6192ca1792248fcf211424047df84421f7a3c2c7bb0fce569a3bfc08101751d4e14997ba8e4b112cba34721827a04dc38895de8b931bac3b1459f83560354bb693731ee50f4e8f2909d09e6477218ad19d235613cc8464277862a0e0a128c43f097a11b20d1c1a31ac2553ca868ca6840f08346aa420187764a9a0d1c1a31575076e25e86750d39068e36f954f194e1d4438d81a31ab6192c0ed820117c609643aa820711ba341c99e92991aaa17942e4947f2bb63052103c6df0346356c32587551a322354986820117c6553c653984d02d648c469b42018346356c32586df071a1d5c46a930d1a3208049238d068403068c6ad864b0dbe0e343ab88db111e215c0ed82011a321bd4c378d290b42237499e954f194e1d4421f8207182a093612f9440840f1b7c33185c905c63554c5692ce8403068c6ad864b0dbe0e343ab88db1a322354986888f0dfe48ec91293071a52350c69b85671136341a0edc75319e6) (ReplayFast.packedGroup 6 0x20b200bc26d113a1bcc33180170bd6356200bc6630a0a09b42c281e30616227437986dd09c2149c37e871f118a2134c9e88cd1122231c972859d0e9262dc4ed8b671ab251d432495f303924c6c2d783d130fe04240f28017246215ac682401782e605d400b4663861619cc282826d0b0a078c29384e10dde227437986dd0d821af445394030cc615ac35f8d650fd620f235fc30b0d7a1b0436e86f30dde09b40f185850a0a19cc45386630a4e138437e86f52c3e177438f88c7118a4b94426850307da1afc21a854e8d7f19ccb0f862f048a132c35e88a70d821afc323937f056e5d54215802f27ee1862331c52709fe1bf4c3f83010ae248842ad81db13d610fc25e85dd2a7e1c7c24e88c507da2134aab45058cc6170c44e826d0b0a078c293892915e21c9c2828cf90c9e1bf436e942f0dba1c7c37085dd03b634c2283c6fd0e461c7c19b85068cc71bcc6978d35113a193c36e826d03c61bf42c285270bc2585a282c26d0b0a078c29384e10dfa0c2c44e86dd12521414c3f866315e22154430888f0a061c7c37083ed0bba17543938ced1bc9215644e89290c9e1b74b07483d8de632fc6be47eb8cce3c6a282c4e10dfa149c3a2864f329a0fec46e88db11be224442b8861111e1e1c1ea9559327a141491298370be20cdc3f54727997e35ba0f1cb3704da22742c28c7530fe2154ca688db111e1b743638bf50dfe1c7c2ee86e127b2078c18586bd0e4e33e469888dd108a1fdc5ad8d2f0752175444c83ed041620f25fac89d04da161463a987f10aa653446f87870d8e49e259bc89d04da161463a987f17ea215659b889d04da16140f18c7530fe215481dc6ff0bc24f94bff48558e4e40ec136858518ea1b1c0f1830b0de61b746a98b670dfe34d444d885510ea0fb444793e10ba91c9e393856d061540ee3798d0498eb0c2c2b48726985709641c88296952717ac2f08d4e907b19bc05c97d68e4f346c549889d285a235498688db0616161413686dd0e4e61fca4f883c97ef40ec87e81ab231120c69d28c528fbf4e4464b41e383c630ac603830b0b0a09b444e856d1062653463a88d50dfe4c343ef8bf698eb15a4c3f8673264130ae18581e30ce61614136889d185615a42b6987f18ea1bfc4189321a642653263ac585113a20c4ca688d5261a312c44d8c449857312435e826d0616161497a8349192d078e0f18585061609b435e940d185631d497a8349198d50361368585181e50341a48c52a81b0c2c2b6858504da227437986dd0d7a4bd42548cb5293e333a9d2c34919414e461a48c48a4f32cccb38858297eb653446a930d11b61b74393c89b0e4d2cee5a48349167522c60e38aac85d30ba463c44a9991a0d2466e41e38b0a0c2c13686f30d7a078c25448a38ad2349a418c585061609b437986bd0953304c97a8ca50692315a174c3491991078e0f1889d04da16142f5864905d212a4c3f88b1329912a618585691a350ba60f1830b05d215ac67c42e983c609b444e85eb0b0a61fcca688db111e4c1c37f8c4a84d715ac67b41e38dba2274324826d0bd650b446e88910b5e22843a2859d1062198421d92cf0d1e228c135822909520ba40f14831861609b42c2883130fe20f62b5856919ed20c644e8585285a237445088db04da17ac32486dd2de61c9a3efc89b17e917be02387de87ab0f542f785ac8edb19cc34e47278a5a138c42b84f507aa13e49dc942d2c4a25f446a814b11024c349c894bf01c6624c08081210f6220c425985eb0e4d16166238585192a20f444e864f0dba0c245ab839f24f21db4a02527982da2aa2458c8b12de5352e27281750aa92b5699b88708cc71bf41f7866715a9161693c866306161af46858aa91a2616142b48b571a12229c2b5816f09ca311c1cd8cf50aa204bc05c887b0fa606fa2c2c6631a261bcc685883d0abe2274686942d11be1e1c46a930d11ba224418586731552193c36e86c116ae07640b781c72252154ca2c8585086a338c24f929b2be9198e3798d1724f209b4331889d0bd61bbc36e942d1a964b3c46e82df11222f54c078259309a0e440f8829f2e5654d4bf9832aa4f3301418586bd25e9233e37e927890ab02e4a5b889a8803109420045f58ca217d4757419b8f9a066a0e4c4e3274a192446688c7119e224445092e510aa1e1c2d685af0a9e154427c857f0b060f543148101095e072434881210452512a0f1c22904d6078c0fa53d98df64f629f1c2872c654e5e1c58abaa70f0e8c9cb537fac5e1b0435f864708de5c4c143927686170c2c136925d834631627add3a720ad1ece1a48c428e4f14b4ca688db10ae556446f8787111e2374448864f260e16b4c0787270d621bfc1ea822b09f21fac00387b2997f1bcc65f8cf09b3302e48054d4b8bd6198c17192ce997f0c2c6798ce719c6227432786dd197e15b49cc8ce0997f339c671867904da4f8c67245078a0e17741f685d498d7071ca0e4bf3875a2fca62ec3ad18b927de1d289f697d30eb46254af187ae4fc4a04943e95ab1784b034a938de6349a474c8e9069927de1d58c34924f32fc91a8c6a91d317c4115980e909f4c34a0c44d991361364c7c46c78a5a61fa1a5c8911d5d0c2e42786f316ce27dc363892711ce4b94a5f826d11d2226c430884f069661fc379816f15262b542b38af0802f0c2c00b4a9393ee1b1c49388e725ca))))) (q (q (q (ReplayFast.packedGroup 6 0x36f47b04d5f80f2598252ac64f0dca5e4ca164a4b94aa0c845254c878b46169cb1b4a4b94aa321c6af83e50d9218d42d085a30b4e1a7434f95b5048603e4a0d82191b6a05a452594731aaa17146fd89e312b536d61f28c87297636d276bc50110d937ee79585ab1d7936d636486c10e6e36d252acc871abe0f9436486350d82295434f87372d520584a5d8db58b42168ca378db494ab05a46438d5f07ca1b2431a85a30b4e1694360869d0d3e1d94ada824301f25aa410c97252e46017c018895b14aa36f677085c51e79357e6438dfb1ab5321e1f28f6098e35bd45f14c319ec23cc42d58ec6931f49746af43e587ca31c4191898e9457329c9cb8d60931f1b043b28f1d0c7e3584a8f8abb053a0e345f1486b8dd221aa1f2c3e52c9a508c123904925de54cc1908735131d280e7758ef092eb3954b4c8e8e92e711bc2b143e5aa661cd41f28c3112e61b2431a863d0daa168c026804b00a2295424e852114064cc451549738b46169c12382191dc225cc4ba8c718b4254cc39a85a52eaa263ea5d8d1892eb0f94a99860f048e4a9417b8c1492e7168c103c20718b10f96a99860f12e61cd42d185a7048e086431a85a10b4a1a8c3178a5909a60f942008c7112ea4a944c78c871b7a0834b0b4dbd8b421694a99860f12e618d431783e5048e1a8c26985a30b4e086439a8a59080231c44ba92a5297636f2643c5a10b4a54cc30789730c6a18bc1f282470d46134c2d185a704321cd452c840118e225d49529622931f3b7476b8e4109e634624bac5a3009a263c52a89752cf208345158edd1cb6140476c4c7192e618d412386a30c7e45b463889e31e5131c61ac953298bf18d431f82f705ae03b4351497392e6350a618c5a10b4610bcb4d497392e618fc31a85a30b4e091c10c8c3118be1a6c16b80ed2a66183c39a8c692cf212442bb4c6982b65c949e84c5f986254cc39a96592aba53d2618d5330e6a168c36485a1279e508cada92732cb13066653839d18b125ce6a1953306b21cd42d185a7048e08642ee85a112e63064b2c8ee1085e4f3c34d960f190e263c4c68c7100fa269c2678c690bea317a60cc6350b42168c61893cf18321a8c613c0f724e530662d085a3279e54cc1ac936101ea5bd44f395e692e754cc1ac873512e6309c4ba8c192cb2308c618c07524e5308e12386c90b42168c36093cf271a53d260cc97512e6168461882470bba168c92f842f279e01f44d384cf184617d460c5623a976309ab0bd4bb18e1583e2d18206ac0f5c8c93b55f988625562408c8112beb064c0c48e3cabe7091c9ce5559848a1c9aaabc5a10b4e5062aa6c1c716d1547e4f3863f0dae52341c09397194d53d631a86a29e17383c785844d1e2121ae327886aa97759a472a54b981ee1a8a749ce051d2e09c474954b7854a3a5210bc23b042d52a67398e7904e2380a408c8111c7d5276036806905f93ade115822f1d6d521e36486c10e7551d623383e493df16842d3803f047a27bc10454739d6a16ac76b546f9b7a17846e25459838e2aea750cea11d25512e01b822b2701510e1208b37287f10c4a4e4eeb9c8613cc7754ef39de63d62a17cec71dee09c470e54238b42168c03a80730c2d10062d185a5080137be2d18dee9bf716842d18d4d0bbe35526facc1505c62f8a6f7cdef0bd6177c6fd4def8b42168c6f78df4a83b1a3477b541b8b42169c1479419847a0822a09c47107d1503600595c0a8071cec2189334a7cb044cb7653e18862185a717c5a30b4a11dc05c83ef080e38ba9ecd6911dbd4edeb8f93a5885a136a6d6cdad1a7d4e762178726a72318ec34f50f7802e43dca5c537f81b6052c0c981cc9b5b61fc6d6536181ea6142992c42d26c14c8632592e8a63745bc7db827123014b1ec3f8d3ea56f154495b9466a57f30241718bd8a51346bc910857d2439426e84d8fe4a4f31be437186c7109e588a915c4e52865460e307861100f9426e8d78193031242fcabd91689f8f5f8c972878326f61aac9ce4f1b8cea0144025843f264934a684d887699db19ac6944cbf87de327a63ac6790e261fa25fac675090a1a725a3c5fd312d2cde01f928895e30ae48e347d1875e1f424d7c9af136201f24adc0512ef524a61c3809f28462332470d329302e0aca466c387288522761059902913326141e842b1887e12ec24e42ab856218ac15542ad8cd20ab242ac657071a1d5a426c0c727ba521a41ec4e5328259ac1b488e7326920b61a588ea8807108420143d18e0e0f423f5c4e10e061aea157c253055e256c9154457a68223843ad436584a60d92228c4570c461142393c5a30b42186237ac3a12c511bce3258756855b0e744d1820d12b60ab2370c0172b06085411c832c8d7f09041044663ae2602b22d7cfc70312460a2c2c32d0472550a282c01706660cbc11f94568a07440c0d5904087f74bd417f43f3a61a48a42a985510c521ac496343d18cce4afa19bd2eb29e90c2e1c8984d061a52ecb5d93b684db022401841e5802e00fc01e833083c7005c036803f007a01acc0c41c986922cca0b9cb4706922ce2084c5db2826175a00bc6dd113a09b40f185850dfa138429385050e92005c327942d07f6237446d88d51122215c430888f261a0f5427a84f90e461c7c44d83d1020605342f081090a064c6c1f983372b7204c2084c89b09c2140ca5f83f302de) (ReplayFast.packedGroup 6 0x59bc020863f0b42168c2d38ef5161e1c6c1ab821912b23c0c54396e92cc2174c03a8e6324f6081c18182a10582000c0e781a503523982001c7d50fb21f943c8803700063af41088eb4950f01345434f0392b23cc4a3a94a9004a021cb528207026e5ba2103d2ef29523eec7198e29006e081a77acf3128ea4bbca5480410b4e16947a8969102a601340858fbb0062021c71b4ec39e6251d4a3792ef295259bc02086c90b42168c2d385a50d821cf4b728ec31e065aac587804d02163a3401880871c6e5a6c7dd82a12a5e3bd4c6c93d89e073cc4a3a86350dae16842d386c11e053b0ea378f3128ea18d436b85a10b4e1b047618f038d4254bca01832c9d8752a4b728f3128ea51bc9778e8903163d0c7ac8f031e2a59fc1198329015a0a4c761808705fe00dc71a82a1008651f4bd85403815a0094a0156abad562c3cb48d4a91e62168c7359691271613fc9164d5f9abe3cc2b95c1a72e215bce024840f27015bb607080db1c155ba60a981451ccd3b6602480471db11f6eb078f38840f4c7443687db09fe073cb1a8206adcb054cb6bc1511e013eee02194a91e62168c0d3969b039e0a843ea87db26da552423b83351f764c7401b8ebf2e223af27ddc21f1f762562b4dc1a7311e5ec2b4cc0e32dc95a467468f451cd661d444bcf51112e3ceab3fc6c90d821cf4b3f8ef31aad51bea378f30ace3041cb45566b848e4a92a0ed41d1ec159a631a85a10b46184caac86a2acaf1a74b4a5239828648e2b28c593069958a62d085d31e6958962d085a507d23d0c225846b2f063852b0bc5a10b46585ab11c40f2f7d585e34d9334ac1f3d3c2808e68ab6b0e243ab554581de55124fac64f0dca27d2aabcf61283a3d22aa2c591211d51d62d085a5084e51d2a71c15929c554ce026811303e9547e2c795f0a9533cc4758966100ea01e4b808f5ca8df16842d29754a8d70434a01d66100f204aa3d2c7a5014132b66b98cad02ea2dda9cbc6c90daa01340288520a6c311a42b2535d82c64cc6216854a9df710b4b694a8782164b52404d6d724ed1e5625e85748ca70d7c19f8a8688071b04190876487ab057cb80435588d25f3a1a6c15f271d0af60258efa84db168c2d2840283f314c4363853483eb169c2d2803b04d9049e11b82bd1f75041604180dd0141040e07b968e800f1f6440487d724ea1eb40a680350456049c0908355069a001c008810502061bfc371879103ea07e43ca865311160f5296cc47707e1497604080a09e4b0b049ee4ee981de4a3a769c165305d3a4e289813c9c471b5c360941b065d36e614982fe98bf021c05649e785ba1f3c16c48bb87422ff2454c0d501c238b2414c23b27390f962f08db886c33c94103c1a5034e388a05bcc59016e081c1d48b68840f305405b839b0c6a18fc2d1820724e20b54aab82f31175081e62c80b70736081ca1496e9194d081e1f286d70d820cc41968361016e0e6c31a863f040e013c3e782d91df60e0c1cc420787ca1b5c3608331065a0d8405b839b0c6a18fc16a82dd0096081a1b0cc59016e0e6c1f286c90c6a18fc36b85a10b4e1b04b7a950d194e0e740f289e7131e305439c8a4b0d7e0b5416e83311dd603ac36486c10e721cec0b19182840f3bec4548398816f31644c78207182a02dc1b0882913ce22ec3e78c5f0d921b041f287390e76506c36b95e702c60cc245dc3e50b42168c6aa86131175355636485a10b461b04a0187388f9f168c2d38237043106f67698e98816f355496c8ee9076e355496c8ee90dae0f940f2863f0c6a45b4414836f16d20e4455d8be3016e4cc43e786350c7e1b5c2d085a70d82292c35f942320920b5c19881d52e0e5b2474994a8816f2aec92e85a11a9a1b946aa863f0c6a2da496c8d4303b2071c7568a4b05ae02dc0de5331931e0f9436486350d821f3c39d86a30c223f5a96cc5dd0f9d3a4e74981a50312380292ec3611ac13c9e074975e9e4b39640d88e268f9f0f9436486350d821ce434f88ba837b07641b08829070a0f945b48d611576350c32781c70eae3a6474a88d5067a1f3c0de4efb807a169c2d2808f021a00c2774c6350c7e0b545258f249beb05d4a354961849e25826aac20718290d8641496f507263bec1b083b51bea0bfc7744361931e3bec41483932dea0e141f286c90b42168c6aa8d4d17c6329c6ad8709049e0c241b08815267a4b641058f271dd64d3a793c6350c7e4d7277dc82907265bd41f286c90dae16842d386c1131e1ce49ed873b0c221afc525833102c6516cb928c5f076a3c9a775d423305931c60b38597255d292e2d185a7116708ec10c482990520f9436b8efb0b461b04196832f24e2292a414d25d040e0f9431f86d70b42169c360832d065e07c460a8d4d18e2177435f96f51ac2193ca8f980f0536182441482df1ab622cc32e869098e30f9436b86c1065e2aec364898f07ca1b0439e81630c7e1b5c6388ca72af60e02638c35d070e31c45154ed3aca23a52525d6c91495081e2d185a70542087410383bb1da5292e72f833d1d9d0f961f28eeb149522ee45d8f609dd71b2436097e72cc21cdca9d4df59bea356a6fdc5a10ba537de7758f349bdf37ec75148bb9bde16842d18d57117637da977d2ef083a106c7a052efaa8a3d4292ec5a31aa93cae2d085a52cad3bae7a285c51db537ee74a85c51d5936f622583e89b6b)) (q (ReplayFast.packedGroup 6 0x9a40c987d884230fa4000805900aa087c0fc8f3100063caca5485a10b4e5a9c729821104120c7c1348f19032a17cc70d87d9aafe5cba344c0eb1e4917ce0fc80010bcf08442d085a72a5e321c76543e9800207e41918211990e25620e9c189271500060fc8f3100063cac97794a90b4216940008f4103a65acc0b08e172af63a1cb8e96c91ccd074e0008d5f1e6e0844a548f3100063cac7a080e31ea216842d296e31c9e00d4aca87d907d211ac0e98e1684233cc40018f2b29520704b2c40019e62000c79594a90d1252a400081f91e62000c79592ef1abe21f42f981530b42169410880350f1a017478787ad106a0fa479880031e56357ca54857d1e6a15ec0a980410d921b54225846b1c2a064c57480a32f06002c0078e312b82012c9f285250a424b642b84211a95200042be81f91e62000c79592ef1abe21f40a983470b421694b4f96b302c20fa46fb82111c2a112c3c68f0f1239000679885a10b4a36f479880031e5652a434480031e623cac97781f90be6357c000887d2952054c1a38a271ba6084470e878d00ba3c3c428891d0bce392cb5d8e828bcf3cac6f0832302c259846fb957b00ea01ec25b847b1ce63894342868d1cf20c14093830304d239d415085e69bc311dc7268e3d096e11ec3468e212752390a6e9d6cb1e61289e0018f311e564bbc0fc8d5f10fa52a40a985a10b4a00d43c887d903a65acc70e41d3a952064c0e9400190fa52a40a983471e623cac02085a10b4a59841f4806700f211acb5b82110f1a0174787885109623cd470a891d1bee3a140c980a32f060004718850127ca399248ec1892e7d084601a8037006608446ff487d990e3b62350c1870d411a2606896992d6e021cba845f39e6216842e994a91e62000c7958f4501c65a9c0a992ef0b42169479d80490be6386c019887d0f1a017478788512cc20fa403a844b01465e0c258807f1c6e11dc06445f39e625b2c00141f99e62000c2d085a50d1207e42f996b31c351a8608096e08be73cc4001868903f21b24360873d29525b9479592ef0b4216941f485d3089611ac7098e171c2a3834024871d0afa038c69f85590d425b246ff8035123a5a842f946a19c26012470b86c90daa14847008501144e21b2344c63f0b42168c2d3821f0d1208c4119822d044e3b9475c8ecd0412506cb514689843e168c2d38f05044a086476f41f983f252a4b728f3100063cac977868910fa52a406d80331e6216842e986a11e7521f6a548f3103260624729946b1d191a26a548f310d1221f40c981891c8a51ac73d487d9e62000c795868903f252a406d80332dca4bbc6fd8efd0d4301249c0468983f252a406d80330d921b0439e96e51e62000c79592ef0b4216946e986891c9e59841f485d300f2112c79b957b2b2a3a1c3ce81890d411a26a5480db00663cc42d0871d123a06240cb85d31a7e3cac2d085a52cc20fa403c844b0ab237dc2f980491cc65b2472545f38b42168c02e889f10a221f425b84b10d1237842f98de71bf237c49cc4de19be6177c37398131bc137de726957b1d09247638e891d2951374e0fc94a901b600cc36486c10e7a5b9479880031e564bbc0c98dfb1ba61c7448ec91d2701374e6fb8f3683f352a4b728f3100063cac97785a12d4e07e4b4f8dd31e0237dc2e98f369bef08cca54819301b600cc79880492b2a1e74019878d0f5a16842d283e90896028c00581209ba752a479880031e565a9c0fc969f032615ec06d80330d921b0439e96e525de010436a85a30afa3bfc38e823315d2357c79a80492b2a1e3402e879d0f5a21bc71585252c4a5984718806700f64f94b3985211bee374a715c6350c7a561c2998e6509fe01349f2849d0ae1357e6fd8f3095d352a40c98f3100063cac06d96eb2c52020c01985a10b4a56543ce8dbd014507e6a5480db00665b9479880031e5616842d2966107d2174c03c844b2af65bac041818901461e740fc95951e6e15f479a41f983f208ccb7340039e625a0400147e5899e508a350c0a32f06020c71982bd1d0d084670383231c19000e79885a10b4a000c31e941283f308cc1168eff06463afa001d4a91e6251d400180e31e85000ea378f590422168479886d50006174ca5496e328ea51bc977966f0d923d3c7288f39006a01240fc8e892a661484b0787e483f3168479885d31e7251d410894a91abe59bc715963929523cc4a3a966f28de4bbc00196e32d72112c1088f430b42174c79c8ae90092394401a8f4f0c6a169c3f281f90a6a159c38d9567161e38d4350952f1f752ba6433937926da572cb958e348fcb16842d18aeb0fca2ba2715ce692c1e4e2a108cf31000616842e9946f28ea52a410887db9d12061c72842118daa1b24a9985210fb608423f2c5e30bc221b2108cf430c6a39440ca8f150ea61a847798d228007357cabd8ec329520c8400182079d12062c78a40039d860c8c798947528de4bbca54966f0c6a000c3508211040e5b24b7442078c6a3cc4a3a86a101e20c8ca548fbb0fca25641038e29810e5c1c17980c6840f38a41038e2a8fcb090cb3942118486168c2d38e8d1d0e39cc0a9822d040e086473a4207806e081a001cec306463cc4a3a946f25de52a4b3785a30b4e000c7468e871ce62c3c0a98037045a0d5c10c8e75040f011c9c040039d860c841918d5f1e6251d4a3792ef2952) (q (ReplayFast.packedGroup 6 0x78a277c06b00da0d6a276c06b007a010403684ef09da0d6c84f496193b200fc020892b2b76282c4c38349133d24464aa896513a6095400d87ef13b21b7c01d803f0082197c32582992db60b7c1c286f311ba228434885dd0bd616f44e347ef93b227743f7801b31920e4c1cb891112a11fbe4ee89610b3a006c4c68a130dd263241c983851342093c51a84e313121c143f7498db19226344ccc3931325263600d923512ed258620389c692b301149d7492b861a078a488d235129d200e3258802921742247d9818d224d23ee325875a91eb19549e048a9867a44620d1d11f2042437a00dc1a30036278a424c4e3061205d43d2d02d0aa1113e373864b2731006e035806900da01bc4d7870d0d0201ac034801b003226e447a81df120605f4424855f0dd61d947e7877d070a22a41cd94bf10f64c343e687d3268221fc49789c10e9e01ac01e806f038e27fc73881bb0f4a113c2a2856d0a1e4684891830708f60d8c4cc4849938221240e3892e909300f401d884891eb1c3434098010ad215ac1cd83b1125623d4488890b11fe23ecc459345025e0d0c43a492b915252fc43a892f136a264c4bb9345025e0d0a454c17102de24aa424d08b313a44a2419c3931f711f8e7be9081031241b23d2d12709e6419a0d1c9d903461dfc4c9834912ed1dfe035806900da01bc4d741a38346542412f81a307621a04035806900da01bc9a5926f05ba006ca8941a3931a068c52b473d87223ee238ec6e70cae2582378c08101a61e943bf46538dd24e8220fc6c71b6d101e37898ae86bf0954b6d42c5af0611ec424426d877e017441a957d07e100562d580152509084e20f994883bb00cc021967483af5fbc3f197f0837b005cb904127834a0514b41409da6c6073202bd2c715b5015614394268023194c008859300a90046008805700020f3c31e846d2e5a3d0c06c8e3480af194c2c6805583b2194a029d6cf1c5a0364777401186be037420388a903ba179c13680111dda397406e8ef10a02000c74b80d12d8a03740698e2d01a200041e78e4314062b5c0c6809d1cf20b1423b93a68023077445485e704da101c1af80d30006034400083cf0b42168c3ec81bd00221f3c9398e591c4e3a9c7568e951bde3a8c19f85011d3a37441608ea127ba0c8c4088aea802306f4203835f01a6000c0688011024e49cc7134011837a07743ec88a90bce09b4203800300a6015c02a80d10002075c9398ea71d2a37bc75183bf0a020fd4bb188330022084a0ebc1bd080e000c06892731cb106f60ee87d91152179c1368407000603443e781bd03ae1b24360873d0e3a3a620ebc1d7069a1f8238ec5a31d4e3ab46f7871d1911075e0eb8e22837b1f3c0de8959255d179e36486d50bce14824acc15f1c461f8636b86c106610776203835f01ba037c00180d10dae1b047528eef24e607740af87e091530344203908f0ca7000c758440786be101c2c780df1e91101e1af80df0d921b5420385210ace22a47a4440786be000c203865314822a1c4ac85931cb12a1e2c98ea6948300041e7863d08e6166475849598af60374069800300a6015c00085a10b46164c7138e971d461f6409383bf0a0237bc1fa8d6b1ba220ac1eb88670a61194e1af80df00063a942c68f42880f0d7c06980df0b4616941368407093238c22f3c4212cf10d7e1af80031c0a256470a80e51c16194c2f3858d1c31179e00185e71c0925660018e050fbb164c0ec46538dae1b040b287e08bcf03440ee435f8006381406883d51c31075e0af81d68007015c00080db01aa179c00196b71bfa1f640938e1b1c12256470983bf0b8a0d7c70097c51c06041c0d286530fba0fd4adc967a8fbb256470984ff0a02385c2c7842d02c61512329c00301b60d7c70080572d6e03546fe85e7024e38243ec8e1b12b2384c2e297c51c0606943298001077e012c06886d70d8237fc3ee85011c2e10b49af87e19c460cc23eed76111810d7e06d80030bce5adc3ec8e1b01aa37f40938e0912b2384c2e2865300964f941af4653800216842d1803f0fc229021afc00301b6179c06a8dfd024e3824b5b87d91c36256470985c50c7e1b5c2d18e030fba383c1c08c9f06be194a3f0c5ab1c0d1f7600180db0bce03546fe81271c125adc3ec8e1b12b2384c2e280010b42168ca0d8e070b563512329ce1105825faa001c5e701c61b5c2d085a70d8200eca978ae92d32317c04381271db61f743298003150e0cca329c5a70b4254bc75f953104d25eea001c0e315d239942f39699024e3b6c62f8f1101a218fc36b8e850702062c00186531e41000e04380028fbb038c57485a70bce1684a978ebf2d32049c76d81e1009600ec04392d501fa317c02980d10fba1f843d88dd31cca357c0018f209ba700eca998a872d7a04847264d5f80aa034419f95c695d30354b338e38944f12244544959891a22a241ec705061220f2454c5a30b4a5e5a3ecc42f2c2d17ce1df83f0841f083c09845e781c25bb445480e32cce3bba1f4cf0f0f5a5034051421182ba3a4a0fcc4112639000e16080c680033cc4bf38f310b421694baa81f90002000c7a88227190e3b72001c00103f2179c00140598b42169c765952f12b1000e0008211044e0fa40fc8f3100063caca5485f31db615f402c45f3990e07e202cc05900aa087c2d085a7190e390470489590412) (ReplayFast.packedGroup 6 0x9b6205826c9abf3f3413891b69a8b19ccc544449812e112262fc74f31cd086e10d946304761cfa368c6d50d961b443618a48968f0064216934289674d4c0db81af21d502fe0a38130814b0204069879d0f4e212c05280bf05c612ca575c57b24f12ba60b8926c8b7316e4ac145ff82a217fa1f4c0db07d1049e0838126802b08b400a4add8092588a56ac4ff1c5d2a1e18690f6855f0e8c15745ef806e17ba52bc6e9293d249ec3f892691731c0c45c4a418dce4e62441c38b110528de3739916946b1b9c9c349b58cea26d2518c64327d1284e56e800094171b440de424d8ea20932501c6572b6927fe0ac9700908f1b8ca4b44fb8dd213ea3c5c667108d00260a180088be7102c2f94447861a1e2a04cc44701310f3627383cc93c7005ca2849dd802e50e2196c01706590cce00b8332865f005c19749d982c2058c39f49d38e96616a4e6c0172abd271e2e6817c93830e1cb4649b98e9252824dac43f314d26be017982293575984ae449a3802e395a090c0172bed028e31e97a88037006421882451da9003e117963a801303fc0904005889a00243ce80a3000a003c00d49a1878a5d524cfc2912f7526761c5945286cb05b41b247698dd61da24cdd11520ae06ac8d74999a22a06c482b4993834e40224c6c1a522292626028804b009a3fec23d90e2930f06bc0db90e493071af4361852092bf054c0a887229127257c4498eae92ff577424e497783b627ac25e843f0cea16942d180012ea60f3c24e98bf2c5e38a24b5d54f16c925960ed89eb048a12f433a843f318611b407883cf00024be498882fc8b73006433b92710e1e17f4b1f92a3002e16e20f0c1632da60784388854483c3058cacc41d783c2075a4b0c49b092e191a4aac39906e60cc600b833092a325443638d3f0a4a2e524a8cb87170614a45c5494f82b604dc09e851f2bbd253691f849b2f410076379875d0b4607ec5289627003a279495086988c03180451b492fa44e033406484db012219dc323492b803248ea1f8c1a5026502f63d4882f017a003c1f8491d877e102c1ee45c78066034c3c045438b8e150c23e49118dbe1b9c6d1490381b6247247fc03500663dd20dec163037922f6272961a911b0a9c15291c8906f40dc81782a3208909e6326824b05c609e2419d0a703263f323c5c01707220cb22ffc189034e4aa227ec41507b113dea9b80170e4113be480931e896b053c071857d032a58f2062c1490265026613080c50131078e27e86ab09ed01ae00c807d26be091439c405f803203e492f935f0e7101068c3901f08f6461201fc6072f8d00f60c697f0807711fc9c99230803b19c426485ff0d39006e01c844d08264fba00cc019003625ac4c9801d09de010400c84b50036017c01d89e312d625dc3868309073a00f41a3933f139a19e4a58403d80be006c4b5801d92ee0074020803d007e0cac1c28ad5134501a61d988e280bf00644c94041807e0104add89c6803312d44f18019002e00f401f924f00360c340f1839112d62554171803b80be274a00cc01b002e00f401f924f0722527403580690032031c0ea878b0ad625ac481892f135602e480e803d00763d9c0c98fee8f1701a40358017007a00fc92781d500360e44a4e896b120625dc49789c10752071c8bb836f106d101e125838704fa1e2c4d142ada0b2484415491d284eb19142374267835e06dc86c406f8d8e479200ec01d13b9017e02f801d803a1dfc00e98c880db475c7e28275236900764cc83931066006c00e83b32695007615685dd0e9601a400d801d00320e4c1cb8267293a0e1441984070e9a00ec01f806d00de186430b85c90ce61a8c4648647285e253c184894c855b006c1cb949d10661cf44e98833072e22341c98385003625ac4aa82e30559223e0c981871f29223600d801d00da0854c3542ad803625ac4e6899312ee094c1564837807a00ec7d74833896a278a3f7c88d106e226a3f5c20d07a10d2e2c4895f0e6e21dc2ee834a8e8f1ba4b0046338e9218ca39ec6730d3d1a4600b924e896b1a441c284b48d231a4439e866d0e8e529c1c98993325225da39ec73d096b12d4a5389dc8eff1bac3b2473d896a1cf44ee4747896a277239ec3850d2219b41cb839312a2094cbf2894e8deb12ac90e46f38ce22d1a25ac4b50efd1aee3739812896b12d44bb4691803625aa25ac4b5002e1c14373801b007a00fc4b589930756543c92788e7070a580a25ac30907421c1437395ef13710d7e37386552766257a0f2c65f075a50c200dc35f03ca12d439e896504aa1dfc00d897713a6264c4ee86f50ff21a421afc4b5072e0d7a348c747007600fc3798385053912d60f2877f003625544bb87470d22277432b84b513263ee41c297fb125d12d638284b48d2325540f2883313261a441c389028d2307944bb883313260c2400d83a10efe1d1c38289550d7664a43f584e30cbe19ac4da869113a643844d547478dd21b9c4e3840713b91a4600d86651461167632786e707ae61b2276c65f0d21079600d89d903ca25fc91a892b133507960f2801b0fde276437c9417130507960f2892b0fde24441c689d9003648d447f41e580361d1c3f789d90df225842ce92350dbe21c446d84ed03ca22f4271892b133907961a3830703c913b64ec89610fde006c43888db111e1d1c37c859d0dbe1c8c27688bd060e)))) (q (q (ReplayFast.packedGroup 6 0xfe638883fd07f24f52203c2e3080d2fee25584a115a1295657f8ac109462b32465c309049e232a27dc3d710ee21d441d885729f6066427d49f7a5d652fa4f0c5011159276e89e91610d1a45aa319c3870c651dc60b8877093af5c8cb92818293a301ec03b85448c67093c32c8632939716ac20b953c938b0b2c9138646937f0c3c10449b7819e03340138073042926ce1179380935b57ec43b49a9887212ac4d2c16f038e4d1c2a94991842a08e411d8738931701e4a2a4957a546255c938495f8482091c19845378a6e35324abc5f9249505de0bb81cc92a7036c0c4812691e35c4cbbf48bb8066037498e41d181d25bea05fc33b03a24d8c05f48ad829214d49b580c4914b037cbab47238ada301a38fc0e30e461c7c4af94348f8b198425387c48c4f18a43139904911727dc45d8bf08f435d0422687a08f0b168437686da8ee350441f9420f912650549dc400d84461e143d380bb00160034107475582c65d0a353c23d06590fce47683f30ee118ae376873887e723b4b8794df29b623b43b987550d4e0fcc476866b0ee222b4381862a8eab0fcc47692fd115a322a353c3f30d4d0da6184817106d11a9e47694f70d4d0fce47688ad07e61724a7b8c5487e71d5444588a507e61fa638786710fd10fce1f988ed25fa34423f4c6eb0bfa2944b1387e9269e1cdc216816900bd229647683f3114922d60b888cc914b5c3c4568c6c911723b4a7b88ad18a91d5647694f711161a9e46f87710ee622b4353861f0eaa323a445c8ed2e1e237c44588a5116a4c243b887730d4e187c3aa862b191922d647694e4914b23b4456488b91da22b4476877311da237c30f888b29ba1dc2445c8ed25fa322a1f9c57b07e6157a315cc7921c2319a1f9c4e311da1dc435387730c52153c43a8857311a1c0c456930911160fccb8794f70efe18aca7b88b48c5718ac4a981711521222e4458477070a23b4a7b92fd102e359c3b888ad0e0622944c588f1193d2296b87898b1879222e1c288ed2e1e205c445898b1ace51c2445c38511da53dc97e88171ace4c243b888ad0e06262c64f88a5196d0fce1f9888b1316255a355c3950ea219d421f84bd03b627ac12282fd00ea03acb1786ab093a598494b83710a2d262e2bd89698726157a4abc8ed29ee4bf464f970f26121dc44568703187a23c661f88a58bfa22921f9c88b11da53dc47883f310a6138ca7b970f26121dc43b988ad0d4e1c0c30f988d2cbe18ac62089538efe30fa315c66d0c5615ec3a8855f12a6097c629877f18ca31dc4c5929931ca316c95d8c8492a71dfc5fd48f18af623c4480c77f0abd23c647688b5a5fa22b4644488b91da205ca6488ed0ee52216c41923090b34924b9a483f885e13723e2c57f110a1a3a355c43f2c5e03ac916849c8cab0b8c88045b1867a049a2c0c0b3016a0094a6c43e1806600dc01c803521263ddc235909083c7181c34e41a18342272c4eb89b703c6276c3bf8385120226b43558e2c83c726dc0f1858113a1078e4db81e313660f844f08701282e26b21f0c8f11c26271470b83e11115160671989ac87c34c342b689a9113626b20f1c9bf07c2271401b8039006a26dc4d684e50a4a1ba40f1885910a6224498685b10c46153a1f0c8f1137e00e401a83e113b616044f092631c260e144e889b7135a240429286ab03c6264442c94e71f9e1fc44a989690c9a255a2c0c9ad0a4a38c401c803503c50f864db89bf006a38dc4d686e70b02214c42b930d11b64f1c45a41a18f8a275c0d089b6840b1c4429c9130834300cc01a890114aa271471b8205134a195441f87cd034205bc496420594aa271471b8205135a1b9ca058e20840b1bb44788033006a192c32b89d112a600fc30383e1040a62ac7148291051e01f44ec8f7c8cab19547114e3792020e2c1c689910616254a70bc0370072193c70b4e358e1a1cea719c6e71c425024c4d4a0d8c0e2832718d60b10a538be2ee878a8f8b276c71789d68d5700cc01a81710d561f140d04e2faf3600cc01a877f070a26b44d28901136e53e40b88e2d87262642715c65929f538a626982fb0d491c263848a369c4b0b7c9674a55806e00e452a4e23806600e4a7d47c987160d923e2c7c909c6215cc4646ab8d5a1aac019803502e20684b3687c49c43138cc464de1ac8209146f04e178dca16c24abc033006e64c23fdc1b3028e0cec05f97370ff513de0ad84f6820b037411189570209210e38383ef0cce10ec272884308f9006600c9324984700646114e158032460a4adc01912b5384e00c93489c230064a5643df80320f7a263c019098d383600c8f289c170064bd24e0980325bfa703c01924bd380600c94a49bfb006495a4dfb80324bfa6fbc01924d537ce00c92dc9be300648544def80323b426f0c0192719374e00c8ed4917f006445f4dd180323f5a6dbc01926a1368e00c93009ad700649714a5380324b52018c019006101f600c807c92e35fa4a27897101de03d407b80e91a8a294c1dd83b70c120de434882d7254663149384a53803235144b880f501ee01849a486a52cc605fcbfc86bf0d2125c600b897114a635ac38687390e6e16449394d6b92e20edc94789e292e3005c947836f03b207542a089710e75294e00c80171402460c1ac8167065e28a6366873a9403018c0ea47fd947228a4500878b14a50bb60a387fd05d9) (q (ReplayFast.packedGroup 6 0x230e842907703123e120ebc18d03ad1f8e46187e3141e3e4c8335069911e41a27cbcf97032641aa8cbca611f0f2d0c1c58b669c072d0c0e38c9a9bff061c0c48f869023204470295f51bfe061c7015119a2322eba8c3c1971f4546167da81912251460e7c7819320c545f6b6e8ea8911b223441b5177acba38da8b8ca63095629b288ecb610bbe2d7a85ec2331b230544958429d8c7e0a726bac2870c8d358e6b18d911ac6128c6ba508b88da02ba807d1ad2406065485e4f2da01e3cb4845500fb0aa065c0ca8f849e5b495c7da4d778bd617946bb4adf8d0a2b7a5fdd00f1e5929563428a5517f6129c55e4adfad0e2b7a144c2890c8d44660e390909f6306347d840fb83263dba067c0fb2e45024e04980cea1ef43dc5ef4967874e259a87bcbcb2a9e2f327becf7d17bd2ff61cf8bfca0ff1a0416b506d98060b8c5e946a182961a827bfc035007200cc7bf4f679ece4462788c0491e213cb6836905d028e41fa6a4d0f71e5a35227b3c0e11ecd44667b380e501ba3ec27bbc035006e00cc7bb510f86ee1b6a5dccb2705c62c5a5d9c4a7095633825d7cbb9176617945d74e87887e1272093c33b024d068e74381a2977317ac5dc5101845e088c8b84a53823a294a87bc5eb2d1143360d9911c9ffb01147fe5013a02606ac86650d1a05a2d72863c03901c64342861c045218d3fbe0708fee9d0b1a049e641a383463a1480681b721853cc67988feea01f052c8074f3181ca3cc2878c08103564aa405d87d705c6596a876c08100661e442e3879d05c6028286dc0d109ba3d9a868c4132701171e2e3936d2ad1431e024804721e13ff602380431ff942a681c913d036243ea84fd181207206ac87d4fe9a302069487d44b38966411c8cd81ab22153d3e7f48f4ea13300d4b5a4eef84663bba849d0d1035a453a848cdeb1a7d420631a877c9ff7038c7fd506d829a052c0a190daa0c31ec43cf9756a0bf038c8f14ff99fbe49748284c89809632227f4cff9034e06947f44ff9a0ba06c47f64e879d0a3a1c0d781ad1ff1416e3be8572a06b4a4cbd983b29f833f0490f841124293f0620d840d2431382e705849c9ed740e4ab68fc49ecf3d9c06d80e31f813d9e7d480df22f93d967b3901d01a63ea26afcd5f1eca3daa816c4ab094e2daa7b2c0df01b23d927b5cfb101a640926afc0db01c603547b54c859abe3212810d12b205606c4875501fa1aa4444805972b221d405682881ab2221403e0a8814520bd40161048330a003012c073807c9ff703548284fefaa96551c81a4deb8bca37aa7f5c23d04860cc27b3c0db01aa3d9a7ebcb650bd62d7a3fec7fd12913eee1278a049f732c9c6048c07181a1e2c6014fb38c8211c27cac67f29613df61718c108187030c07d4f75a2c246a40d291109dfb052c77e4f4f9fd6419c0d5905a9e7709849bb82d69e73128c67d4f3181ae4092795c61b18ea01f2794d0150356433a792c71724e13c860a581cc9e23010c8024f0381ae03747b24f0185ca4c7a77fd1170356416277ec14f0286439a77ac14502a641820fcc04903f13bce5ed82e318153bc616695829ddf1074b6a4eed81e6137276dc51d027d1fee08387fa9dab222c60a4ed1808a00d43c087b70a8a13fc4604ecb9182545cac34a238a02288a761c4132ed11e8620983bf0f413afe31e846e8f5711ecb8887ab0be513de94184f69d7b470c11191d4817707349b980ba8da314643684ea182a2512a5f9c23704292bae2718aea875f0ebc5f948c38fc6065c4614e95813e53ea507c18f03223dd23f1ca0f0fc53a4e74198569d0f432c88f81ab20212ff61d48bfc9d0b3a140da81a903663fea742c1a3034e0694800400d854a0032741c189030e3e224f8ca9714c205d45564013859650aa005c9f109e6002c00987a09cf749ccb224e75844608bc8764e7383b216342e44e69a43a3f9422692129cc740e423d91de9abf3fdc23d90b484df08ac11791b4800b104c002406d80da09bc6af4c85a1423fdc83d90652132051c6424c67afba29847318e57060e29ec3bf824f070a2aa46338aac9cc7398c5444363887605d4a3c83629cc72adc7318e568c4f138c31398da9ccf0a841d9466f841a0fbc3374e6386922aa2730c42709b939761cf8a889caf0c3454b4131a75a04c241ec1751079393e0b280f71255392e2d0864691c32384271897d28ce239c46a8773261a5382470c3ad28ce235498692d71511201600b98668fcf0434a8a466f817219bc99488e1100a18c43f34e458292140429a40198096006271ec107083259c436388ac8c6f18dc320849c9c6f18f431a849c9c670144212966a885703cc2139744863316dc18c89a10db50afe0f382bf009e10ac2db92a3322235acb8c4e318a0203fcbba4e2d82ce1512714d00f223606ac8634e2389c21c2ca494e21a0de447c0c98f9a9c2f465c855818722a1359e0f68218952b0e7454a4ccb825a3eac0d281ab203132362be9160991303ac03e4c85867a56ba63bd0a1211a41ec7c4909920ca06242d84b4b953e29b4c978b4a953f31dc54f816f199531de0b6817515e531b621f867b0939160e43f858293a7027c326824f087261dc0b8868790ee21ec41d87f12682114c13e868713a5319e0ba934d29813196027823b00f9316e8fd98bb23fd003e0a8800e988348f4b874c3f849e64b261ecd811741) (ReplayFast.packedGroup 6 0x43f62af9012911b4a1c4ed888d030e4b52761d19d1f6e460489591011d85403e23a95c508e20a64220957920253fee36086d70daa37da7f7c74f2bba5b7c1608f3a9c4f52dc7134f799022191a7accec91f263c0e0708f029d9331dc79c8ec8810f012caee808714a53d0e0c6818f1f993ce663b81871e63064c7d34e4ba22e43ec346911084af095c14c4ce99fde3cc23bbd1e3239a47c4888905101ae051c00646ef867e0cf48f74179a21643d419c90fc810b46a489d9161222241447fd8145020e02140bc81cc8b7f3ce467445bd8ab6404a2cfc5bf230a16243b3859f1ef246142c4858f243a459c8c2856b0b1e16242cf85ed0b7a1bbc83493008ddf1d3c994898c8bdb49b490e45bd8b3e46142c4856b22ce148c9a58843235e51a47a9459fa30a16242c7856b0af6459c2df874f0d0a29c4b9686ef00f647242f680af016a00a401297313062264c72586350cf21dec3bb81bd210a457c2cf900f052216f45d74e4b815e023405a825b0e9e1a1472594d30baa2ebc7ac98448ddf16fc8b391850e9e163c2c4870d0a823d0c538972d0ad61bbc4c992ab25b24ca27a1cf4322bd1bbe386874f22fe1bbc7ae9720a5b30094b7851858aba46128d6c77b0c8d4616342925b221a459c8c293090de946363a790131e7657944c651858ae216fc180870d0d0a496c88691670e9e29c4b9680af22ee00940de983125b2457a8b3c5912a4544ee82891610362444287cc12f219d40de81b90f9036244ea4ccc99922d141a6160923e9fc746bc902818b22d129c683491852319298e078806a8deb298c37a8a6c8f874a1c4ed81a51eea3fa434691168b7f148c3e18a7102c64d0c18085490ad616442c493ff086210a4b1a93370256005c19480250b7e4cac4c98843175e46b47f19166a6a73d4c89590eb0366466a7f1c1891fc54d0e53881630f865d3434287c326be4d0c2c49012a6871f0c180533f9f8a3f9c3468fde94e31f0c53891718b120c026ffcee31a9237fa7a9cf5322a606b486a4f5383524fea2f5ca6f22e229d42f5921e9e574d4c84e4a718d0a1f0c795830100f647242b58a71267e48fc8cc86811ea60c1299fc6850f864d7c18085911e5629c49f685230ad64cfc9a14a718f860c042c8856b23923cac3a7933714e24cfc91f919905821a043be86c905714cfe1808591260129c64618a7095e3125c5784f2b8d0a1f0c9af83010ad616448e4807b0d0a404c2188f2b02ba4cfa9afc42d0b1e262c2a55353a1821a3485c5351834e411a538ca7514d6298c534939b14ed210e532926d14d629a44218a70a0072d5c5b3835f16b51f0e3e1870d2006058c2c483210a8a4f6c2b250038f861c343a79002a69b05147f290f120ad3d0e7a19596a693005c1908738a68f08bc98f5013a43a479c3469222a0073d740de4fd39fa6404c0d381a520054d0e9a1915f14d6299c53193b914dd4d0e99b88c324d94cfe4c6917ea66f0a4cc1f5329a3ce1a347ae95e524454c9681090d9a1b2406c0d590d48f871f0c2c4858f0b2215ac8bf9309a8d22632980d469132545fe90e92bb24d9167e0d1926d22fe385c8d7905722d242fc88a82a70b3d1f0e2ae87c2a06b1d3c81a52ffaa225b7c12a8960a5b34aec96c47c3aa461a1492d910d0f864872886c42d09b91f0e95d946925b105e63e181789ceb3dfc0d28e7520ca3e44761910ca04b1b6c18b8738859f033416780c89e771a142d185a127c2555a794d02521b23ca2167c681059e3cea977d0d925c7406c7d390f121a943660d381a5201538a671490d9034e06947ff50d9a03a06c486c52dd81d601aa96cd171131b26348d751bf85960eca872c2ff25ea0e622d8c5b1235140968729025036244928dec685073246f44ee830d0b4646fa96ad09d0d1a43022d8d11122c247342d891f09fd33fa489e498d931a45a28afd15f216e061c8d352cfad3a393281ac49720693eae8d490b9030e45827c9d2b12301264e7c98ccb13263eaa461c8c3235d4aee85f91d9a35e061c8b451bfaaae257c30b436186c23a3a446c9db250e061c85c4837911a20dc8df91d8a56b62841cc52b1a13a061c89e52a9a16e3f740c6915ea50f4a1c8c05183a12a43a484a81ad230543a687481b72051464e8c990e503664492950d6df22ed4a6699b95ec9503177c5405283828e480a93cc089016149be5dc888ea30f5f9c3235079afce49aa221c44308e13de67bc8aaca0d341a47e58189228d41a60c591869f4b49c46b383309ef32ae455b8aab27362a926ffcdff1f4a41e2447d069111e06247bc4fa583263e92936ca650946298a908cab9156e2a9c555921115653e7e0c381931f3d03ee07d8ff4a4d718f423644738c7a11ca195c32b065d497e0ca9146937f2abc2538aa6865726fc195525d86de0e624f3c63f13cd495e53d82e31509115e22b899ca37f0aa48df524f8e9e60a21efd58907bd22f636f88bc94a71b5c36a8a5292ff10fc23697e70ba625fa924ce09065d48f603380630a8948ee197832b0dae07da908c6df27cd480e19e800c89df2414277506b832629520e4c1c916c93c460228f1080f701ec83551d380ce018c2a450e38092011487151c980ea01c42a445ed88520f8c2a480290bd94216218861b20d701dc2a44f939996434a7c2d59129fe15225bec1a1263d1bc67ee86f1209d283e25284ad16f9))) (q (ReplayFast.packedGroup 6 0x463a051c6db06ee617203dc6850492028c0c280bf23925e34842934b289e19e403d94d308621c9c8e9844303ee05fc2d9958e83ef1c4c33c80890e9e56042da81ff03ee5624c2e80311be612541d889ae830b028c8b881850b1e092405f80a30d0a05fc80985b38ea651747c24443a53605fa05fc249017e028c22183010ad605fc9de836f28b9110e12480bf030a15ac0bf97f9108502fe2f680a304921d3c34281850b1e162496f95a308ea0f3c00080bf210a16cc82740bf830a092496f858f0bda162423a96cd030a15ac124858f0bda162423a83cf085205fc2bd80a3130e567434293ed088615240be814102d203f405f83b11f0a404a05fcd5f0a4612cc53b909523ea46bc05f9114a09f1c4c2e6924e9dff35244c8ceff236117b62f6817f04910f7e52a83de930f16449ab4767a1f606b48ed45ed830a16242c8856b01460924bfc92df2e6217b41b783b12fc23cb43b38523242117b60c282492ff216242c8856b2b3a4d2c4218523096617b2421d34b274e4ea49de80730d02097cb2445edb196210a1efd209130e413a181c779221d061618080a3849205fc12481850112028c2c4858f0e1a1d3c181873307be41e4c1443df86061cd41ef4303814606142c4858f04920c0c4f143df8492028c2c78589030a55cc0789012860702243a7875306de04640be9801023618d4af19012830b09240bf81850e66028c2c4858f0e1a09243a797f925be3e64181847520f2110c1ef96cc8607061439a8fcf0e66028c12485910b120c0cbfc870d132261ac2b592df1e5a4ef42a0858f2b3a1d3c29186850892210c809824309661dec1bb82ff24fa3d74c88430384921ccc386874f06de0dccc00863529e50616124959d014616442c7856b030a1a049de85892b461dec2a0909b096617b20c2c249030a278c0bf4185830a6002051c0a3085a0c0c80ac1690a890c0e12483030d0a028c21695ab0e1a19fc3be964f0e9e4054880872f0b8241ac2d189d10c2d44063428249085a56ac386867f0efa1d3c39c86c12b520de40bf50158e1a10b4ad5867f0efa03ccbe98017202941aead4837930b94056a27808924ee3e64b6c924e92ff035406d8f70860709241818fcf02fd0c0e34280a324b64e9433f842d1c5a2744124830302fe1c343be97c506de1dfc2af97f91e5a0854542905723ce0a948e840a38e1a63fc051872f04921d3c34284310a8a4124ac4817f06ee53bcaf1490183263f12006d1812056459c875800d22e919be1d4866e81471c3412480a331fe513c48040a3a4b6274480a946520d61c34124874f0ae263fc33f80a30dda25fa051c67f0e1a1d3c39c80a302d23f3c4ad96df093941ae3868249202a63fca27877f2201405680a925b13a20924835877f0ab541ae342901302fe3f3c181501594be0616a27824881471ce4051816912b6127434481852aae562279dd0152351297e38698fe8b3f46bc7f2921d20d642fa124c59f0492163c2c48f3b14be1de43a790790379459e8c490eb067a45d252fc2491e76058c2c4858f0b2215ac2cf8a5f22ce559cbf68474a2cf58d40d18685269642140b185490852528c5d7922294bf1d3c38698010c6a06f252eca7514ce29741a48a5e9d0b4d2c7424f3b9e7609242c485910ad651a4ab3932522cd439614990e49e77167c124858f0b1211d4214856b0b2247bc79d8443239203244619184a3df11d49f6847108820f9a8c2c54902ba09242c8856b264a3c4279dd4691e7529de53b8a6b14ce2994373915f9136138c98b4f3b8492167c2c4979b0ad61644461898d1e2329dc5358a67089e2992124c59f0d0a496c79d842d274a151433f843f02d2058c7888248a09b02a45298fae9e2311a43a786851eba56a4a13828d24752fde7148bf71e213e560f582149eb31f543eb936d1e1e55244818f7097ef40845fb937125c60cf40d3900a9e2338a4788902117ee4b8c1378353034e102c82642499e7610b42a2816906021a1492d89d10b3e09248c294fe84931d3c180870d247a3cec216854502c61a1492d93a509225bbc7fd98ff02d2167c21f867f1c5a4a344e891ef22be3e543978fcf2bb60e643b1864708ca0924163943f0b82201426f926d1eb22ab454b8a05151149b67ac8a60a3df1f8c3bf855f23b3264c5304f958e9e0c04386923d085a15140b18ffb0d0a496c9d298ff087e19fc386874f0c8e0db47ca515f802e1ce281ac68d20b13fbe0c3819522913ebe1468646911f223c7d74f3b86021c348af86810efa496c4e8859f1e7605a44ad90351fde15c48c6c43f2f8540d679d81690a8a10a42cf98bd0ae13cee180915f0d02496c4e8859f0e9e1a148c28f3b206a15c4b8995db24ed459e85f91d914c140d64e886850b3e0c0492d915f230a3cec38686810efa3f3c8b3934f0ae240d421f97c32ade11ba8c2c74f1aaa0c14aed8570a2cf0c04386874f13a23cec0de925b211e157c461918d14c1457e92d908f06021c344e8874f0d0a0c0c79d915f2e9e51a43e181bd111a29828afc9d10d0a496c1818f3b0602167c3a7915f22ce1dfc37587630ae2118c33f917fae2655543235167a2be5b7c342925b13a20c0c180859f0ae243f42af867f087e1274ab7846ca2bf2744342925b06063cec180870d0b3e1d3c8af934f0ae219fc21f91c708de55bc24e515f8b3e44062b8855f30c1) (q (ReplayFast.packedGroup 6 0x11ec052879105ca0b9c40f98d291ff3a0c08c871126923cac0a180350d1a08c490a95950f3a5d5c83c89da8f2f40d482841f98a2607e2136c04904d91c967f390c10f2e4162315cf0f0fae4dfa246d0b503263f6a0fcc1f920f204620fcc1190e224d2429e853b0d0a13fc315928721d607e420bcf9f204107e634292872b5a07e47d4911b20fa23043dc87bd1e1e1ea4417841701a2261c86d93a508ca11dc24691790be645ea20bd7570896443426a80ed08ee5c3480e41f9a2563edc06e88ff1f6e42348d888c1028608c43dc87bd1da207e4787841723465d5c392919c8c571c449a4868520be18ac85081a503563e7c80d50a18d0a43540d38f9f201518ae08c871126921a1429d905f2b5a18aa842c7d50fae1edc78797170265417e4468f2b210a038482f50859c9613fc3e190848c5718ac53050798e22142c2af86eb0bfd1e6e94384ff0f86276c0c48e4b013b0514083809d0265074e0e988c109561e6a819c8c126de5d5a1f8c10707e104667ae81189fff5b24c654f9f8922428208cc51302313d6e0899514900734fcc3f8d0c8bdb3e7c23a411982323ffc2f681632faa404a2f6cfff02320e144018f5b03b25c7c90e90332ae6632c2f68a54a0674aec4c686f49eb73ffc08c903290070464b8f81d91ffe40cc342838521fa10c4bea8f5f222a01dc30d8803087e17b433d917e900748740ec91af137e200c95d81ab1eb540ce34293ed30e2404a7ffc119085a5b4c7ff4f6388ee13fc92594d515be3d8c88b91b122d65774807d55b20b13ffe08c8621085a076434283852e3e4edc26e843f0bda3d7c8714fb3a41e44540db90568f87144c3e14f478e2a1d3cb8d4f319a7e61fc5c3400581be0012162c40d05892ecea318bb29deb08dc96d4eed830e497a41ec3a1107939162078e4483a7036c0e948cb873e232a0d0c71b0341195632686548b73013c2dc43f1828a0fc21f4c19307d138ee383981c859302441644e1982865752665c0ef1e61279e31a89e69417052c77a48e9888263ea222c6cb14150f3622283cc8a0f1ae4283405f885a017a1a7c8e9069d1cce0b195968a87199c2a1441f8dc6107a162c0df058916f67d38271225d117682b91af034e45a21e2d17521ea06ac8184267a066099c7ff81ad203904667af8f5d02321ccc39a87110a16409208ccf5d0e2204647af81bc829b062470c41198a16053438883c501120464bfc81810f0a35e419843c58a26143c0a6845d0a7a14ec2de83c50ada431a1e2d545235e42cc7af8bfb0aea487485f91f523ce485c88a8f5d25fe0f122dec45d029a143c289853d0a7641e4aa285bc86a73d4c1a945bd97f63d7c85f91f5243a479c90b9115235e42ccaee83c5845e10346658ed084935bd4b68414d878a117438885c90b7a1cbc124814d1eba1b6628585ffa13605fa0a6d1e723ea08bc85f814d1fca11dc8b4849523ce037490e850f0a26485c88a8049081a43b4b8e90572e7246ba124c3c504910dae6fb836b0345143638092e0878b172422e84751f6641e4388853b201e46f436c83c50661117600b87110a7a14ec34287390a1a03ccb278eed08ba56ac63283cd08ee3d7490991d123ce3d7c01c82232bba45fc2458f468a1b172429e938f0d0a0e142f6850d09a917b62b698cb235e27f45548abb14c22384556450d8e2214f49c78e3b0d0a4284878844b0bfe426c28685eca1e3112c0bf85fe90072d5c5aa8b6716b6138c40150e3891e45fa7a5c53d0e4117b64c391af319617b27a3cf4b217e47d48f39057242e3d1c90944a5894a4c7a7a5c0490086412a7a3c14d01ae09b2003d0b91e8e47c47a591bb000e3c82859c0e101c647827ecc3972e0d3c260b1839710113ace3a681bc9b5b261c7378f091df2051c6d64e3bafce11ca70fd0b31c3e45623cdd36f120517fe4c39169235e42fc82b91f51fca5d5c3cd85fe9c3f06347ec4dad9c3e3acc73790f11c75249e69f89271b5921667f290bf20ae445442c88c0a18f16fc90e50b7a1f648e484e50a181da4e9284dc751296942564458c40a10b23043db87d51e413d669718f5903990d4e5fd908d231246a4875919b21c6468c01a822f01ca0cec2068352a0d740acab68fb6a0c3276cadf8f2aa09f1d34ac480892f1a0e540c14fdd88621ca42a44fb181be41827cfd3ed085247bcc5942c985924a726bcc29524fe01cc1044d779aee35e27cbd5672dbe5cb4b83843f326513b696492cd09d93c5e32597889d173c5c0c58e8a9767560c10e830f065916fe5d985be9f0b469c85b81931fb93e06af5869295032a045ee4f7b9fea3dbc0c690189ecb03b49ee4d7ba35e3f940c491689af335ec6bc4f31acfa5732781c43124cd3b8e89d81848eef0e6414a8330830b06143bb4ec3938a471a2f6c5ed23cd3a0e06e80df23c520ce419918e98ef35249114be19dc618ae7418f3120f50f1640283c50c5529de27187a4935f3e440c990648c575b34abc862a930f3c0c7b24843832e06547c445eda69a44522dac14b028a41922d9c14b02a242822cfcf970312061c7bd450397f631dc7618e752282455c11790c6892b45a485f818d1fc9110e22190731f3e4492221c4431f3e06247c044439f62421a1bbc5c12669092634284d503b2167a0ffc74f0ef6028a03dc07b2e5209220fbc38707162f820c2d111239a0cf48f840bf8a06) (ReplayFast.packedGroup 6 0x157434284312faa01dc30d85c302ba05a40a0971f2da6112c33d803d08de56047bb808500263d4a042cf6709fe3cc40e980c3008a0214221859f094e12b4287822f07ee1232140c4ff264a3cc42ae93251ece0504342844b094a021479c84430502129c6368b5484bb003434281192e3e443423280a530e210c4bea80770c361c5c285855f0e9a1d8408ed8670b81004e22f825d023a004c06682d1230d047697d811d12c109b62da936d0f6e407c09988c1020e41ea0e9d0fb227a3f1484e81d323c5085e4458c191da907e61df840b07e9001e2d98aaf09de12b400341eda2b642d4bab8fda8343240484e40cfa33a1eac8d140c381c2419486a8f910c565d5a04ec7d50fae1edc787809d2f064214805409d9f1223047c840859ece021425281cd0faa1f5c3db8f0f013a41948428f88813b230486a88a51f210036006855d023102167b39111235202748b0400d823241e42898685001a0294218853d0342021430b80cf023256b400c89870e2216c422d844b0e6a157c3a680c30aea4d2c33c8ec91ef204761638f94819f4bec25f8c64810b046483c8119001a119434295a1014a11dc11d824100e60194388872f0b6210c4ad6844b0e6a1c6c2af874d1e9604744c38bfb1efe3b2404240c38e6a2fec29e8019130e1a14061841725de3fa2061c7351b5a2fec34284310c2e1cbc2f584770a1e46842ba934b0cf250fc32381ed058e5f82042c9870bd63f4c2878bf6801b0294397853d0e2210c400680cf0a26068405286850862003430b81190e221cbc2d887350a7a1c6c0428fe9264a143c025900106a601f42af874d2342140c2ba80130cf2191c18783111ad502160d080a50d0a10c4006861702321c442d8853d0a46030c231900103ae1d342878c6d0aea02149a58c750cf23e4c82695d1287e0b1c5dc41d78abe04620c2c26d1909030e0528431001a046438885b108961cd429e85dd0a4613fc7b384a50a16157c3a681851f56223c34597dd1d922d745dc87c516aa030c632418589fe23cc0fc88050799003628980a502321c4439781d7030a085c992800c830b02241b5400d8232075c38880a50b621cd45fd823b042e33a400681850a1e321453092b104db061c86a91412036480c89b42179f2e157a0ebc119042e075c83c932483af085c08c8711014a1cbc2d881a10c0a3d9c11d82410e6a14f47ba850f04da42348c48fb7225645d48b7931b03ad09b611d8ec904d9085e08c8711014a16c439a824107c208ec10f844b042e41e47b38bfb1d920b9a10bc1190e22029439785b1042e1816047836a8b633acc2af42179ece029411d844b0e6a13fc10b8ec903f1085e27f80a508963d9c252873517f608ec28790c30482181410f853d0e3610c410b860d0b6119ee21f91988a0719ec06193f2894b42347db912b206643aa173cffd264a3d9c771800d094a0b9a136c24107c208ec10f807308623d4c13697550052031c06482cb04ba2582136d0c31fd22fec73a850322b6455c253826c8c1b2d742568b7c819f0dac04480ce89bb05d453b41a18e22029439781a1023211ac12bc5c10a16157c3a68804810b4c945338a6d14ca129cb0c80848343144c052860d0e5e14f438886850342006412b850b0bfe436420b4257814a183429e81a10032261c397811908ca170424f85fb04ae137439a85230e4a41e49388ec88e4b299c5368a652c3229aa0d0c0a5086217ec12b84dd0c1a112c39787350a7a1c4427f8f67019e06847ba850b0aea26fc62f8d671d911376388937d0e6506860fc81a10079033e1b5808f019d0dae0c09828834326bc02285fb1f56223c2cf8a0f0342003c2538b5483f32fec7b38a6d14ca129c8d490b91fbe07e48884257814a183439787350a7a1c44218811904ae119400c84bf0b82261c632977d0a1617fc764836a84af02942b6844b0e6a14f43888431023241e42af874d037a00f412b93251ea62584243c36d076d095e225803d087e11bc2db83e10bf6183427f83cd042f3d9c7648c65018649bc12b8216879b2fec7b388f711f229b485b800700fa12b40618f0114b50dae00c84bf00fa01346d6850b100900f68d4908d23123edc89588a50f3a1ebc01e42e7a64a17aa12ece91034a39ba052c11905ce1a1421680a52e3e1374232844b0a9a05749db94d508ee5d94b6995ad1f3e0dac2af93ab289e12cc12e436b8d0a0b9c21681192b5a0294bb296d32e3e4edc2a6806302ba3e7c26e8465089653542b684770abe1d343b093ab04ba068c285851106d60eda12ecbaf0e4a46c208ec49308ca0f342af874d090e471c048825d1bfa00c4188811c8bd7261c7b58f5920d50b9e28982e72b360464052879105ce5c7c05a82952ae61e5c725879b111a157c96285ea8f23144c08c8e4b05ce566c3cd8511014a5c7c3cb87908f374a1c3e181ab035a0604aee944f208d1e5e784855e8f233cc4725928708d613fc79588c10f721eb42af8761209e41844468f6314d629d49298a6485cf046499f85110a160294b8f908f1ece1e6c2af87610bfd07e6842937e814b07e4a8f81190aba144c0fc80a52b364cfa052c1f90a1e3f0472581192e721c449a48f2b09fe3a0c05291e31cc6477c81c80bd20f242a205ec8c1017a1ef2052ce8303f2143c7e0871126923cac7258143008a5ce4225803509fe1e5c47f921f2432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24e47e38e15099e2db215ad3251719029e1af874f0a7a1c441c2852306d619cc453856d0736142c35180a7093e0ad2053c0a72e661a7c35185dd2bc60c1c20b8d8f1472378c70a85f5099e35ca20bc4e309ba1e944a48b81176a38543f784cf1959029eb998523132a0b04053436b800e0e146508b631ab234c40ba84e3256d0d7e1b5853d06be117420b85c90aba27ac6858d0d14a22d5c4d88aa91a2233d416081c702de1c0433b87d11809105e68583851a2e123467a90e113d6344420b8ce288bb0dac286836b06be11741c28b5b1a6a519c46a922929a2312a22ec36b06be0e1427788e10a6e12b487089eb1aa61174678453791364bac476949b18ad13be5b384ef07c227ac256435f9a320e142868d370a4635841af86e70d76457c32783cf0a6d14362e4855d13d615d2281cc9127723272277d00316a512b668288e116a912961d38ca4892719dc1dc43f58a460fd21afcd611a6e341c1af89eb19e5123668583e11a2d1176332850c8883116c3514417a5964cb21fed5d30d450fde1ab807c87eb329c1c283991ac228346a6887111aa4c3446d88571a3235843738abb0abe34dc271859d2b3e13d46798d07079e09421f0d2e7248a1d621bbc6e728ee312a136c00704da356a1b5c36b06ee0e4c003826c87bf29cc550817515ed0f36427887e84db344c6508d31156a34f462983a104d90dde003855f03b234f4a5791ae86d7001c6ad435386be2dac5b882e78c9e1aea160c69f0d46133c70a42b5a70a519a140d50310e22f72136c4e30ee1074e3278bdc82832dcc2508b7e823b333465540a799b2334a006c6072f6a3852003c007001a58b405385a10b461a140a0947f22323ac2053c0a7001a00041e7800728361a1408e8d55112a3afa0c2c001079e3b147568f451c363a34b8e8e6a823b16842d186851e920474160947e823b3d2400083cf0d9216842d186c10d0a14ec29e81df266a45dc6188d62814f001c006941b0fb200041e786851ec230c479787d90b42168c36081d303ae014404ecdb5148500360c280070d0a00341cb80a6801b00342e48184801b02740c2874d000e1a1400680a70502576c2ae400d830a1d84003809d001a1a1429d87110a7a077c287855d231a0e5c17f409d813a15d42888513030a1d3400680070d0a06f4b16811d266e09b4b8f80a7050209a4142839505421a04323817f2dfa230c52a8f290de109b60c2809d0b9104763428007030a15d404e874d001a09b433185ec813b06143a685110ec206f42ba850b0bfe001c638850f0a26003434284ff0aba112c15a971f014e0a041348293051e1a0408e8f3f0baa4b14b7e8dff01390ad63428007030a14442ba855d0e9a1d848d0850f0a760e5c151c7610e9a0bfc18d86810efa0c5c12e82a3269e117c1bb411d8a1e144428584311e06047433e85db08be0ad48c3411d9e065f4438b811c854f466415c4281a9fe56442a641ed854e11c20efc04b25b906160f68007030a142c24d84970502157c0ef418583da0b9c003962d001a13fc28585130a22143c14084b30c6e157c14981bd03090b9e00381ed0ada55040f680072c5a11dc00684ff0a16144c288850f050218dca27855f052606f49928858858342442558d768503001c3428399014e1c444ee426d8d0236e4ad141ed8abe001cb16800d0d0a144c288857521ca1d3c0de81ed0efa1a04ad1923f050107b62af9069289e230c4c98f10814f1854b8f93330a9902769928d5f094a16d4136809d0f32073c05381ec854f1104c3c40a79ff2029c20684a71f123e4405e8f7085470b0c15d85da84af2ebc12b42818aca1d3c0de828123060f7a140d0d11f0a1bd20c2d057242e487423d88588233192c98c400d8d0a001c2168a152b6210fc00681190e9a123c79f982100ca10b40c281d70a99097615b82c30c8d046630a993329fd00362898685000e10b450a849f070a00342b695f11f3e12cc16f852302322d9a0ebc7110a7a017a006d51f0d0a001c2168a1501f23bd497d849f05be148c0eb800c84af445c8d8900f22d500362b6839b070a157ca27845d0019077e7af8f3e83af0b044bc84932f41003600681d7178a31045d541d78c965e7447d41858dd6153208cc64b0eb6237446f88a10f0e1a4c2bf865f1759003632f865d1775001e00686c90b42168c36081190d0a001caab842d2b5a06140eb96f52a3e3d8470e8e551d62064c56f8a810e720c7ca1741d38d921b046438738830b4d24b6941418b42168c3428adf28fd001e00686d70d0a4124b269423086201f4003972912bd001e08c855d001a1a14218942320920464bf38c650c6a075c28996f52c9a01f431f8523000e3c241c98ebf093e56847cf856d05ae02dc84a9646800f143c3428431284641240ef80112c9a01f410f8c650b4218d4a2197e70b4634e45fd81411d7e5c1c1b08ef71d623d240c2800682bb50bc53d41418862593436486cf2b5a3e7c7fd40c3a1620a8c1539030801b076400640a5814a030c0d981b52015030e80d81b721a90296823910b0362454a009c7610abd003600981190d0a029400684312faa01dc30d87170abe1d8436c40858c8211ba009c1190aba1a14052800d08625f5403b861b0e2e0464009987108d6075c3b08256807b0ff46364013814a10c408c800d2da61a14bea807702d2057430d825d0502) (ReplayFast.packedGroup 6 0x338a35bc3f70e751ad637386df19851abe1d08c4a86cf1ad435786b706cd1f6e44485ac8fab33b43fc95068fa31bb439b474b87160f821b3c3670aa91aae375877f2c0a1aaa1b3c74b06cd1f1627298468f8705c496947ab8dce1b946d447a5816a49dc2e095d108c20234236479b84be63ca3ccc7db1d511e5eb5e8e9a8f2b19dc17986a28f23429c8c7818722911d067798d3c872b1d048c0437f872a0dfa3c3c38b0c961d7a3b8ce931c4116c62d892048b8f010c2e3476f81ae4a0a060d2b301811d6e00b832f0d9a1ce22dfc5bf1a791d66907911523ea479c3fd91688c2f444c8d59165241a47cc19d86168e8f282c77e90888e87089411791c08e7b25fc069902a8e6716fca954725802e2922378c6f121051c7600083cf1d7d1bd66a48d471526355a30dc07900e2136a0dbc61b232506ce0d99045221206c48a841b3836e40640d990088de33fb40da9066828340b40a0460d8c1a449c8ca81b321cd1b664f1985f24910eae1d58b2e8d17323489541e983d25062302c6050d164652349c42707851a2e3029127036a409a33dc0f90d3620fa320c7310e561b6a31bd12b205606d48cd462b82b6578230dc61b03520694882461ba29a06b48674617a226254c7f0460da20e424a302c605229e069c8214605835206bc80b4031821a00c22f6c5ed0c0a0e341c58bce8c0b2fbc1c38cd684bb097487498c08beb1cfc39d86ed2bf917b6580979514fd17ae2928aee8bab2b8c2948ad68b8303ccbe794272b1916d628080bc87132a845888389150516ce8d781971fc916c68d78195217d167e079957282e72e0c0b98b948b3b0554777453d81e649e20e9c65703a514ee1a48c8a8a6f197c969450b8a1634242968d248a1b34943ef8d088a1714a42928d148a070edc90744ef8c9e58821fbc35907ed07de27781f7179a0e3465244ef952e29ec1c48ab889931b0c3658736895b385439b449d899e132403e448d80f2609222ec22d1395105e086990687fb12f494b98c30c760a1c35143f59a822f6c1c68aae801b183c00643df97862d445a08349171d0eae5948b2306922c921d1c6390d45028e33a84bd014627aa15ac2b51aad021604295d330b90dae83493950d450d8e65081711a6103ee07d902886bf2ccc4b58b4286a702ac26783fc85eb18d4b34869c856b20c468942a381da24ba136c6730d4504ce88a91af22d23f940a2810712064dbc09941b7836a06dc869425d84ba06b40d5904484bb44240d7900883ff402c15290f48307058cc68406b886210b4352403f80d60184010801f030600fcb7a853d24ee04ac84781df8042007c025804d02fa20441b088f8814f0eac380991a80d7060c01f96530a7600fcb3086350c7a1b0429e87110aba029c03582c083af0d84499406bac5e01aa0c1c55f1eba00fa053c0071a7a00fc00381d9295e3ac2051d7a3093901067cc81a2807f5c9c01f80a30e220e142858041014e1d3437586db060e060c453839b03be265449f81d71459077e38888a7014614f429d86eb00d60bdc9eb41838a16143c2ba89c30305075e26e8a088307005c33a853d0e2214ec0fd81d703be382c36d40a7808200fc051853d0a76157c15a801f0042245c0c180ad025658b44614041814e00feb9380a30a7a00fc0ff92af04da5f743a786eb23421724339871130ba06f42b688a720d2143c285839b0a7a14ec1c282a305ea0bdc15d825d204a01f4b9188c90e6a26540568c6708860d4c49c89fb1302071c0b68989115201021a9d611124a24dc49d824f02e22212151d3d7114d09b601f871103fe229c051826d05e60eca136c03f0e2207fc45380a30a7a4abc289856d20d20e6c3a7853b070a005c8d083b3060e0bd417b807d13ae26541368a19127237d4503426da64a252438e892483ff00fc0ff83970dd61d3c05187110a760bfc340877d0a1e468415d8317269e0914a1f93ed054615720ffc03f0e9e028c3888007037a58b41cc94af0526157c0bf912911860f7a01fc26d007e1724051853d0e2214ec37581df0aba1e5428785750cea3a1a01fc26d014614f429d838503fe0e64179803e851f0bd417b807c807f0a3c08e803f13be26544b6876f13910ad608e839883ff0fd4136411d85f20bec03e40a381460d7c29e8711023a19cc453850b0a260ad43758e730e7a07fc351861100320d4c33986a30e7a184400c8e7306c64c945cd43639ce64c943399733127e2e9c160874716dd0ad61af811d0a26142c38888a70ada19ccb9980a30a7a0e1434f86a30e5e1844af881ff00320ad41a9d325170d0ad62ee82b51bb228b46ed886b2bce133c6b642b5a64a2eac49f8353099e579a08ec0a3014f001c69e40a3ae4e0d7c3a78711070a029c2b686eb01460474453839b23420c1c64a8b571a160d8c67a411d8146001c68940a386be029c375856d0e9e14f43888523056a19cc453873d2e663d1c28591a101461774183811d06d633e469689bd0bea0b04673436b8ce61a8c24f88a707360e1426e874309c6226c9bd893705822daa08ec73d0c2219cc35180192e6639cc2918995058262cc2818b49023a3f4a15ac35f014e1c443a786eb000e46841838ca11a620e145b184dd07360e8c3be8681181d029e1af874f0a7a1c440038523014e344c33988a70a16144c34f86a30e5e184424f95f10032028c15a9325170a)) (q (ReplayFast.packedGroup 6 0x4ad49a585870edd095e3ac803d017a1de43bd81bd0b822c52067c48f0abe35ea05ec48f0abe4aea01ec48f0eb2005c06783930ae60cfc2ba803d06420c7419496c90a2e02f47ec8961141e0b241db935306722cca05ec43f0146188499283b70dfe2a0c1ef8a550cbe4c5432688eb114202f4be1821705fe2ee48ed40bd893e119434798b11fad00f6067833f0aea18842b98393091e1d6400b8be12e0e0d542358b9b007a02f44a7851f2e36146440298b1062a249a05ec0cf067e15d43ac848f17c25c1c2b9862106aa00f45cd846b08ee13fc1c98017264a3cc405e831b3162095a19fc55d067d1d8e1d199468307125c0c1433f891e1d6419f41838cea1244bd186a2819f157c0c140bd8a2e13fc5f0970706aa11ac9928fab017a038c067450b8a3e14644ee41838eb20e642478385257635ec19f81830ae90cfe19f92ba830725940c1448f8a161d8c08683210eb25b2424789690ada1c54a27951302fe5fe458992f526960bfc10e876e891f2cbc2af848f0ae92c569448b5c8a172cbc3b197290abe200c2859220891f1d641cc87632e52200c24792888283050458a4b2f872605fa3b1c76312d325a40bf4763802e1d8c597944f0eb2005c1cc830d31965c1c3a9978d306a2eac0398e8523ce1d045a09288965f005c3b187590732632cc1a830d002e15cc8d08b7c94b703b47614183ad925c1c2ba8a5b264a2cbc944818326451a5e34b8646867f16046bd417982f20cec19f40bd9f56145c8d080bc888311043234b41a3420b6a4e1c9c32355105e31d8643082d1d660ec8bb516821d641c88baf0e9e0eacb6495dd264a46bc5a69168975f05fc95d4759976a07645a0829307222ebc1908bbb2d920edc3ac4bbb975e2d041c883aa975f2ebc95d4bb5872e157a5a0c397175e157c5a04baf872205fa5d6c001079e5b44c1a926a8e871d0c75e46378c6e06bc0d4901a975719cc2e086630d452e6e33a866313d52e264df86a2970f1d441bc91ac97031d44c1a859f04b256325bed28910052cbe5978d3e96e741940d58ff6967b387475881891d1d0ce659e833b06723e2c862818921ad2cf659e833d1f7a45cc0c49132968307646bd40938c8e25840494b3da1be3e340c490ca8dff2cf437f870517852cf659e86f9168116be2d7913e8deb16842d186130dea3d820ccd6af1c0a3a6c0cc8e3e96e336045b1448f890a123c4d84b6fa52e15725b6c5b32409025e04b817c96d7592c7544b518d2e271a597cba917563c5c5d64b2996522cbc86690dc8d171a2c8b2425b804e007c012825b1c212d367018b4982e22d6a504c673308a03ccb3146efa3961bbc88540bd93ae4f7c05e49fb8d2e17323c8c791141227ec84648f392a223ca597c1ad03524322594d18b21fe06948a14b2588d2590a591c40b082a3cda590d03d21fe06c48a14b1f83d61802338c6a30d4a19c430c476f9f661dba58ad0d117510eae086987a855b029479883ab055a2ebc6ab8c5317122edc81d8bb0800f001c03d43158c263eac4eb8314962715c4bd38574962362fc21f922d01451fbe50a87ee95af19cc33a8574952726643b7425784ae2952541cb1516422c4c91a8b1e95031c548408c5e84af184c12b4a779c863a5c0c38e7894db147471b894e94b7123c2e04a559aae314c5df9235169929266fd83828a6b10649b48534817b467c846902b21d64fe405e91a286a71d84042855c863325741a98319053128e64ca898e945b1c4429c94c694331c44375877f007e1cea19fc33f2385285650a98f7225528560c581971f4d283e8c4914103123f22506c259284d282ebdb897e862b0c549dd8d5694133fbc0c7912a92ff210c4194315862a36bc8d8484390863edc0cc908c8e7b25fc39e8fb693f7062c83d49dfa17e45a40c79204930f3e7483881932245242e4c3890a93b7389c74b49d78afa42ec8b240cfa256033c81549d38186476c8e082a92071272e38897990a41180610a860104391dbe88a91d123ea479c3b79056938745940c48fe0937f03c402a984491e303cc47849bdab8a11c46db8382930308bc4c049b18ea2631a042c71d213602123a3ca0b0e8d26be7be8d56924b3f2c4929146932b1be4bc24989b0fe36aa3a3cefd0e8e052482e4987930e3e0c0c49074930f064c0c38fa09303088c7a649799926340caa78c44927f3db449f902692d7106425893670a69254e8c59143030e428a49fc1931fe524deb6e8e9a925f15f471e47338e66062c0ca90728e6744940c79086895312a46e045bf8e6616fa29ac4190a69015607880552ba124960c690a492030d340af92af0d4520c6418889a91ff616495748f9a65a353a2c1c84f0b0523de6cf834918f51b76c4d85dd0dba1cda479d165217646aa460d2bf1a6122a633a843f0e9a1dfcb7a8f3f13d522960c38ff4913b13942718d08911b33e42518ce691170b8c6024889871a2f7a442c38d17b112063258d5a87a30fbc422933d090222741e8487fa85a34b2435c2f30cee18ba42cc2811a1d207e6398d950692372a3e2cc4b103e342a343c64d049e05c43e28439013e1a1a319c4390c660e1c1b3483f85c6301a418d2eb11da33b240fc3491a651fee6c6834918c51ece3d98cee8d530e1c4e943678d520d9a3f7d18f1f9a06248a442e99bae0ba46cd46b7802e1ada3efcfe5240a066485f47b38f66) (q (ReplayFast.packedGroup 6 0x2b40788895003e59041fb414182825e6c1244141816e16040a0899f0d21050617c868f0002158c2c0844b01125b04a9986c90d821cdc2ee873b016e18d42d085a30d461d649e79423209207c49388b37081221f41588e3f1d463a9c0a08e58856318d435182b11dce065472142b188961c9c36a86c90a421b5c31f837b0e8e00442bd800100720ac41d8857908ee12c4c1d884b04461ebc76e8e5b2bae3902158c6d50d9214843a3857b000218d42d096df05621d4c23c880505ca2d8a402c0392c7511e6598847916551d4e2d18fb91c720a941e247278002399479a8f41028239322c0c2f90d1e0224b6086c10d921cdc05b86350b42169c3a98d790d46508c615978c87bf61342c040b78d823d7436485890e761cdc123858b02fe0f7c17c857b0e3618d439383392d92058409583230642009407e877f0eb203c4c0d8e33095a10243da83612d62600459480b712ce3a740c58e7e8f6b3e1c7898e5f13c23c323acc6350c7e1a8ca11927a8e4f05fc1ef82f90f2e1c9c07882930eb20e62393c17f05f21e5c36486c11eba162439b858b07be18d4351872728461d623cbc7972d7a39c40c78e3e8eb35e6cb7a80b48e4f1c9c3ac476f8452088c75a47278d921b047ae85890e6e18d42c586a32c9a41240bf83df05f218f43678399209a04f42b485672ace1c9a3acc5631eb91c9e36486c10e6e18d42d183b73246085c74e8e7f030e392237fc6c90c6a16842d186c10e6e166c39d842f048e1f6407993cf0c5e5ab495287988d1f1b2431a85a10b461b0439b859b0e7610bc3ec859f0c5e4f3a1efc2f902fe05342c483de8ccb5b7449b8e05032239c21efc8110d821b2439d832306421dfc1ef893689df2dac247c6c90d825ca4231d6bb0e750be62c891b30d821b2439d81650b260be21efc29d03ed0be631a928f305e0b3e3519422807b00f40038017059e1d44b64894f13c50b3e003803d2d920b3c3c8811330f50b3e0bf96c90fc500f6167803d05f2001c339874f07be26fc7f143df807a19cc351803d0e9e0b3c17c80070ce6118c7f142f9800e19cc0bf8b81061a19cc00b86a32f76267c17c9543088d0a46148960886730084031812a807b0ce400383df2a5200f21efc74d0abe0f7a01ec339059e577401e446381e611a4c2243df9d163aaa19cc2cf02fe1f9c3a895dd061a005c19c97b70ae615d42ae851708c6651a19cc0070b610b3e00387ef000e0ce416783df300a157a1efc00706720f7c086833e87bf0ce41678007002e060419f817f0ae615d418889e3254e605428b953514620d7e25e855c867f05fcab892a686730ce4086818115ae271a19cc181000e005c796817f15ae0de44e395890ef22dbc2ba431b870e0e345a743159a7e28f42f08a3e859f001c5b6413b986250bc5ee400783b2001c37a813b000e1b5c167941b2d923faca9b8330859f001c09d82cf2dea18d436b85a10b4e02f434f86bf2d920cc2167c0070276157c16795332d921e62167d6c916d504ee003813b0de90b261498354817b18d405e869e80cb019c0328726827704ec00386c90c6a229c18a82cf0d3a57e4122965905925bd41c9952d02fe0d8479842c9800e18d434e82f500ea091409d82c906360a4c3a983992a120bf218dc001079e18f4ad342cf800e0b3c00383150fb21b2409d88a705920c6c19c839106a90ce600386c90276229c18d836f16790c6e1cc963f076505360a68ea8862b001c364813b114e18d436b869f0d4620a49ce824112be0c541c98efb0bce18d431f83b305ae12442b8431585924d84003863f0532497459e42c99eba001a09dc007059204ec19081939d6239540c381931d1e1d4c70e414d829a3a2209dc0070592506c36b83310d9218d436a813b0d3a0bd4afc84250a4215dc71b89772e5a0af459e413b800e0b243e7838502760b3eb7a83932ca60d540bf8b3c8593001c31a83850d3e1a8c41495f3273a090409d96f50726594c87b8355285d04ee51c80b70b42168c7368f071dc20cf462a8c5118ae313c36f866509dd02f6af986a2800f07643ac80070e9a4d9201ec3b703460d7a003c48f017a001c7ec803d2d922f8201ec0bd000e3f641c9803d091e1d6400b8be1063a5eb44e182c90ada1c5409d972100e2185416742c98ae225444b091bf26a50ab60b7816d193104ee33997a714b654fc3514007817a0e4c01e848f0eb2005c09d862105922eac1aa846b08c6001cb64894f1b7e0ab438a85190a3a577c4028137316201e4c3993fd062a34fc5a589891bd645aa156c5710cfe58748bf4007827602f431082c908c611ac3ac8355007a2eac1c9848f002e4c94798831b0e2a001c19c831d06525c8428b98b100f201dc038987327fa45fc93b877b0d02009c10a82ac86733cc47d589d704ae46aa003c56d000e143c5bf94af27f10c6e798830112a21a2c5a691aa8593123c00b8be1063a5b24bd693251386095e5b286c716ad0506aeb87b52b6d04ee01e848f0eb204ec2b68257175602cc05a97cf004a01c42c08fab028204dc99242578aba35ea09dc48f0eb2095c05980b5004a01c409d9325016a0b6c2c088f284af123c00b8be1063a5b24bd6932512a2270a067d153233606247ea40bd8eb202f4b8380ce812719cc0c1942b012502f6067855f0eb200f41cc830d091e53f45d582ff017a5b24992832104ae) (ReplayFast.packedGroup 6 0x2e10396bb00a6002c167965906a618fc36b83810d821d941038323053a00041e7863d08de2b042f68f0a86a70c8410342cf840e002cb2c86c90d821cdc16785dd06460584029863f0dae16842d1840316022bec48b8afd0dca12b457f865d06420e04712863f052e0d4a2c0c0530aed081e7ae8581040e1dfa2c0c00b0abd10de0018e9701ba3812103d6f5001610dc17280530d921b0418f87370fb2081a2bbc0010b425a122a1c001079e169c11f97c881cb000c75280e51d2d10deb2c800b00a600041e794bb15b5002ea43800b06b2127c02986c90b42168c360873726ea17743ec8247279e29642658e0d12364e5c489890d12121c1c1f784370a8513be0798161067224aa23cc919121e0f5c484414f96460002005c6c90d821cec005832302c2053c31f86d708f20a7427787692af60e040fb8f148adf0e040fb42219d8e088477044ef829e1dfc23c84b180020f3c31e8972891f3a6c0a98f1288f3002c0b086c90d821cdc167880900161b24360873714960c8c12482692d9200440a083f99d8e17bc77042cf8c6a03c4167408792ce2982005c57b010e002a158cf131e32284c7234087a36618d42d085a3056254cc1fc899f0d46021c9e743f9829e1b5c19942b18e3615ec758800112ea3d520a6c14d1d6e08a475c4141add20502128c2b12dae3a9a124c001082610547a041dfadc65afa0a7c6c90d821cec190814e801700047aa841500a61c6c0008f551e9239540058e1c829f1b04364873b06b2053c39b857b0c6a0924bcd96f507264cdc77581df02fe590414793d73002085c12842498d821b2439d814f0b3600041e7863d049225ca0a7c6c10d921cec39b80530c6a16842d186a3279e10249f5887d06420c7c525814e852b36946c28dbb1b361e2c5c6414f80020f3c7aa94bb1e923bdc72a814f01ca1dbc84c425180a61c6c0008f231c925a5c73f420780020f3ca5d942f14f907ce6c08a72810f4fac20480530e3600041e78f5529763cf472a8e311cd9014e12881f3052a0fe424783f9052a021c0f9805305ca5ca410343f983e60a540b18087085a014c01f8544852b021c14a81990f2e5edc78a8ea9032a394214ac1f300a6021c216803f052a40545b580f30dae1e649788330852b0a5440881f300a600fc364863507f10a5602982e5010f07cc029808708f200fcb94820700a6021c14a86c90d821ce4201855e88f307cc36486c1052a1ce404384790642123eb94866488f3021c36486c1052a1ce40f9816300a600041e7863d080604ac92d80250abe422a043c1f300a6021c01f877f0abe16c2043c0530d9218d4043819907f22042043c6c90d820a5439c81f300a6021c0f9805302fe15c42b98fcf2541021e31a869d0f2e4b3c44a941d010e45dc4e88478810f1b3cb09808688f3225431a863f0b46169cab382192c260b5c1b084b1165a52bc4ed4295852a07cc39a805300020f3c31e847908de13bc50c803f0aca123c8be44ef83e60a540b1843100a61512258c5a31b9e30bc6c98ba915aa37b223cc1f302c610c439a80530d9218d436b85a10b461b0419c854514c600fc351832d080309049f0429583e6014c3648635052a0664408803f07f3513c82d429583e61cd436b85a10b4e0a5217cc241065907ce12886c90d821cec0f996bb05f2521a1efd42d10b10be60f982f90642199217cc1f305f20c84103c2071d510d4e2f68f1c85f307cc0b086c90d821cdc1a9840305f10d4e23480f32d5a24aa17cd6590d921b0439b824703e60c8c0b0871b0c7e1b5cb648339064204ac1c0802501fa1d640788e33254a579c20487b506c25ac49a941f384a207ca14ac95f06620a54197425180a607620f9c2f903e62dac3cc95330bce167c07993750b6200041e785a10d921b0439b85a30e764f3c12882470c6a0d4c3be88ab06b25c921a9c0530aed0be60f98b6b0f322eb400083cf011218f484586c90c6a1b0439b9663284507ce02986c90c6a16842d186c103e60b940cc8811289e157439b873b26ea1df43ec87e5048e4f3c63489eb0bce15ba172d3612dea0d5214ac295041107ce0298001079e1b2431a86d50d821cdc0f9855f2dea1d941a9978d2f760b3a0f9c6c90d821cdc39d824705ca0be440896f52e0e1e5c02986d50c7e1b5c2d185a703e610042ba8521150208649e8802527ae02b483f41f38d921b0439b96590e760b9417c84ff10225bd4b838001259e104c3cb831f00a61c6c01c86cf0b4211dc71b8a6d07f21574008874706c21a142258535127a2e9c58d87a303e63b0217cc8112dea5c1c02985a30b4a5d4c71b857085cb014c2af42b182aa054c74c414d9d6e3b9200ad275100200520a0cea70292396205bc047008a396a042c6d70b42169c35f833080a70be402980850b1213bc0a64085810a123c36086c90e760504042c053016e0be45b5858b16d620443608001079e066436486d5010a54342b14053816e00041e78053056216242c7972924d60f7a158c053091e1b04364873b00a6050605b863f0dae0c841c0405380a616247ae405385f2050437f858b0c7e02dc36b83810d821b2439d857b049229dc36086c90e76168439b85a30c6a18fc36b838104921a8c9e793eb10fa1024a11871b0b4e613418f970724ee58dc02980250ede4f4400080390e8e01744378e6d1eaa391479e42498c6a)))) (q (q (ReplayFast.packedGroup 6 0x1400580070022006419080bd1df6506c0058001079e1684b3b8c31160d00660028003002202f400c944f00a61b2431a877d06be15d200cc00328361b5c19880050006004405e82c900b2014cb7a80f90d9218d431f8019190e614445382dd092215d205ec0050016001c0fa80118d82004405bc76500b300142af40118006002caac80790fb257e40028007255e59645574003800a000c00880b700b10046001800500220166360876480235bd42d0800b0b46184c31a86a306aa002c2d080072dea169c35f815c800700440018005069a01640088003000a002c05e930b2da502f631a869f0016555c6ab96770646637409d40598022000c002800b0c6a16842d189010c25000e001800b0c6a039400586350dae16842d186130d4602f417c939c8007001400881410d0a002c003863500b21a8c05e83291df620a4513814d1db2053c128800b000200e42d085a315722adc5598ab1285a3bdc7588f551e0e237400196f711220bac405956b069d050600580070b42168c309805880230044082c00b0c6a039634f86f4816f002c0038059801618d434f969480230014005947b0c6a0044002800b0c6a16842d186130d464e7451382e528c20162008c69f0021016621b800b0b46168430981df0c6a1a8c9ce8241043e20a434280010072053c76c8ef7285e1ffa002c58b0009014e00581932d2900162c480048023002c00083cf29760044a3f40198486002c36486d50dae1b3c36095372a5a37da008c00b0b42168c6d781d6800b163402981412dea1b043b280050806016400882bd2af6513c4f3985880235b2402c87cf016e1b043b2941b00220944b7a8249167a006412280e506c254b49a940e58af60392002c0530d821d940a08b2f10221b043b281052836077c36b8331190e00041e794bb000905062ac96f5307e0164b7a80b5001654d2029c58d00a50216b54832c80bf3ac40cb8e1c8033002c31a869d00322c3c0c2405389620214b648085291a014c36b85a10b4e017ca97832d00a60214a46800b0c6a050434e96951d623c740c58e8e8283014c042948d00be03c40b085a10b4e54bc0a080110c7e092400585a30c26202413488e507f1017e31f86d70702002c31a85a10b461a8c02c86130646555c14b970706c2017c58783891e31017e00585a30b42184c58e8bb10636017a042c053010a1b5ca9987970b42169c0548104840f002c0fac6352cad041600580010c6a16842d186a30c262c3caab8f511ca613cc570408580a602140fa80fd0dae16842d380a9001600041e786350b42168c35186132aae0414a5d81d7801616842d18db0820b002c2d185a10c6a1a8c3098f191ea23ab47a284b51ca50216029863f0dae1e5c1c08a530dae16842d38085015354bc1994085801618d42d085a30d46021430982b10152555c1c4405380a612c2002c0011e923874110800481cb000401c8eb1167a11e2042c00b0c6a16842d186a30c2609c2029c00b00a60c8402c829301e2202403c807705ea0c1202cc00b0c6a16842d186a30c26555cb3b8d5680a7158c31a86d700a6506c14980592c3e22541984059801659a403c96a90109014e22581df049215ec0058001079e18d42d085a30d46184caab8d572cee0c7c643805900a6011c52294731dbd014e00585a30b4218d435186132aae0394000803900ba214425b8f488017075c005805300020f3c082858d0b2649ac16741d7820a075c2c9800a83af0a640eb800b0b2e07620ebc6c10d921cec36486c10e6e002c6118075251d04160ec800a80bf000475d85ab1e31006600c8233044e3b3200ccf05044a3b7a005c20700be1b5c197801900960134005972903ad006600c86c90d82017c39c800b0862355410386d7065e0cb40b189ee813b00041e785a10b4630c404e405f8016017c191873500a600041e785a10539017e7ae80190b42169c10386d7066654bc2d196370d82002c121873502d2014c00083cf0d9218f4082962f08de017c4ad8400820b081c3608765020a1592200c5a31b6a246a00cc207001600041e786d70b0210049358473085a03cc00c832f065a058cbde40198b0200041e7840124d611cc079800b085a18d431f85a10b4605a439a8c870d3e0d5c1fb89d51392273c00c916d0bbe5a4c4b64401840e123c31f8581080211a414d86c90dae16842d386c10e721afc196448f840e18fc2c0840108d20a6c0058735091d1006103800b0dae13bc19686c90c6a16842d186c10d46100439c44ef8b021c7400580530b46169c0b4873529ea0d5caab963709de150c0558b0b12b636d2277c05300020f3c2d08c31160909c6aab8270891f150c09d447984425dc21a9c9d106090b3e00085a108f10a766188ab0840f081c7ae429980a600041e7926b0aed09c600085a115c22c141eb8ac4840f002c103803f8a7200fa103c20700160c840b186c90d8216242a284310e71081e36486c1040e1ce42ee80530dae16842d382710d7e2ac4b7a89a3157109c610387e0827718fc14c8001079e168409d4207820a168c2d2800b007e491c39a831f00a600041e785a1190e36d46188b02820b1624005d487040e0584abd82070016321c19186c90d821cdc3ec8053059e0c840828765053a18fc36b856e820b000401c8f131cfa123c7078ebb1dce3b3c20a8271008e0412167c4ef2365) (q (ReplayFast.packedGroup 6 0x25e41f094170716325217acd030e96328a173c2e706320bd218dccfd06162f4a18cc31911ce1e0ca16950716be0c2c1b243198df263e45aa42f59a2a2654a0b42e782de0fe444394d118a90b962b38182852f626ca1688551bbe0c2c5f641e9820a32641bb8d0a8327005c1868a48820b0e2c64c40ab830604742b3810501563e1c0f4820503262d6a055c183020a05fc2b1811d09fe15ec14b800103f61c4400b80ab0e76253c18d429788961c6c18c8967076e0d8c14b41058306159c2b1811d05ca04140f4419396be2d5c1738b54820b00041028711002e0c344ee80ab0e6e1cec6fd84e913420c7c30783590326041417a828f0c5d07a65ad81e916c50b960c18563023a0c646c082050002589c38889dd0156137c18f8385069e4baca6782e4869f237c1ef431f861a549cc0489cc863307d45f4970f11ce1e0cc4d86e71a150a5e88f914f229a070c0e2853483d3192c9748b7929162cd208ecd61131e34dc0c18b6902de346437394bf25d6237cc4d942d1ab608146a640ab800207ec38880170e6e1cec307835907ee047405583188327025ca8a846e8307158c0f48297030634d40c1857908ee112c18f8bc1171a064c4a38945172e138c29386e3109e46ac90d8853118a624c29b871e863f060c2bc843f02de165c6ae8d811a4e000437c966525d623b4a668c131a2e4c443ca852702fe07dc1cc9144830715e418f8911096e2d6c4888d331b02076c2ee8d0b1a36000437c8182863f129424083f91aae19d400083f91a2a238418f92f907c90a5e2bc8d611a6e0d3c5b48001052e15bc43d92eb2682237c42a8d5b0cea2f8c43592f906c10d3e14b864b0b02236c46a8857261a15bc1a78b99171e46aca9c94ea8307149c9128f572356554c0c181af20a912dec4d88d524526434c858dca894b07d4240c193282e2e0c9158b8a852f1b7c3738dc483eb05bc08c41e98002158c2bc81e903f627ac33a962700aa2c420f4c5630a8607a46b084a51a6907a624081f51a6205fc14b81e908d628520fac4b716c607d40b7926910e63304bb68cc6896f13bc25b44818a0e28ac5b4856f25d6237c240875f1a3115be0b785a08a8715e42bb85430ade34d46b08b670b2f197c0b785371b3631e438298d68a87150c69b888503d230f22a1c54316e2046425b976d02de2d5a2a1c54316d205bc2cb88d5261a1686a5f96651b39165e3258581abd234622bbc0010ea250a4aed83ba894b129432f8dd5177a337441e8c52894b12945a78b97167e05c41d088b8894b05bc25288b91b36332463c84e310f115be6c08bbc8a8736045df45079b4e37345d28c8319aa13ee1cf992489df197c08c976d0f8605bc5a244b78c96197c98784b702de2ce225bc64b0cbe4c3c382941702de2e0a258c63b0d3902f6b9680bc895305c4319448f813e38aa18dc1f707320c6a23cc4a91aad11ce09d8382866f0cdc62b445d8cd20fbc337812f041a1ae4005430380021d3c1814459855a10de5a48b4284e72d5467c8c9304e62f4a201cc4918961e2c62844018ace2d521fcc6f90dbe48cc96b43e5911235721c4c52730d2047c485414f829e2d5a1b2cb17071a2d9a1b0ca2b06bf30541b28ca6869f2f0c5c7852717310c7e1c58c97193248ac65140bd817a068a18dc3b716510c567a784f31fa50bd631d8d4531410b965ad8d2f1a5a2f645f492fd0dca1fe442a42d38002271cc2642cf9bba51245f542c9992e267462442bd825e548486742b182de0a9e9fa8a20853b0434a89429998a626746504297852e239c3c188fb285a07dc1c5944919390a5eb8793150d5e1c1461d4283a4d22672138d2f51509094691f8249800203ac15342419896223487c8d1a8477613417f4221a87a12ca0f4c8fb03d22354914931532161c1459c419991f60664c4d4207b1361b9c68440b586922a22013c0b5307e01cc01341f5871632820f4c8fb11aa48a4c8594d11891077e4458bd483af20fc5eb419987161ad2060c0010e560c9a059c23b1f49009eb9680b3016a0b4c01380c083271be43818b94830b2adc554815d95120d2454b414f96ca149c5ac414d94c20eb454441418cbe19ac568413b8d8a28a2082c3bb256903961d38c94817b04f4c44813e81770004398894e816f0e6c31b40a997e6180204ec3870d0d019e4f28b1e80cb28b450c405f8612645202cc4590d25014e14181e880331ab4283401581aa02ea008c03708b9002e3838a1a8007194427d40019eba0004031800300c25d9c0298000800700040318067001600442a680032dea0004030801f24ee006400a4053a72e002c0328051009e01342d18f551cda36d45118f3c8007014c000801f00065b0400c40538002002c2d085a31242247c48c891b002a1b7ca1686fb0bc2148cb0a40198022000400580071f32199200ad39700160194028804d0b42168c489891f1232246c2f0889680070044005800100ca019c1038007002a5b4c0018104802b002c0328051009a16842d193972cb2287c18a88968023002c000806500a2013c03385a10b4e16242c582f50022555c00a809d1ec23c74a97805f161d00562c5800b000201942c4806705ea0044aab8051009e506c04e4011a72e002c0328051009a16842d18a25148e293c1f28896800b00543c6400180021b0405b40038dae16842d380a90331000600281d90006) (ReplayFast.packedGroup 6 0x2a140cc8a75244a29a20ccc7f307522a220a6c70d04e22a9c52b8a410c4a192c0f9867311c6384c317839b14de0b7c3f9414195922b4c5329505151504765768aa1268a2a3a082c6e715322b2453293451515039e0558ab901560664554814d09c6041408e80e6820b505c38081052c4e2aca082d76d020a05040438c38820b159c0828a68829b158c0558199029a2aa20f4cab526422a9a0a6c4e328662adc3a8814d2c4e06fca0b86f70e0244c45678a57160506fe2b38054829b5db44be88e7037e05040a68772837f159c555419981562aea08ed8e328662a8a082c4e32eda638c54d40e794f250cc53a4055800215e4073843f252e19d44f580a32bfe01542e9827481cf00042bc8b110cea01544f540ab823a34d4055811d01ce15a4685810516b6312c0df8172820b04745ad811d1896000405585630e9e0474073856902fe1c340cc868130020e6c68581050c5e21ac4df83990fdd04163738105037e3724662864b02da0c24a0241bf89f632620ccc3b303322ff462541998002005c39b873b2c2603040d195dd0ee1060e59d8ba282e7207c66240e7823a34d408e8b5b0ac602ac08e85690ad6342c0738cf9189605cc1d8945d26960e1468d800104be0ec434086e70306218c42f87832a061d5c438861f0c4663341e8845f059d060ea828e231bcd05ce000856b19f215a4685874f02e619cc3178093137e346c0978c090172060c2938d328307401cb64893e82e71b9c68d8d332a0a217c3c1829681cf312c2b58fcf19f215a468580e70ce6238c3b696270c5e0e6c2ee82df02e630a43fa8dc682e705cc69740e780023f3c38685691a161d3c6c08d1b030634bc9a5801713ba1cdc39d82070c061b44060984d04760fdc95f8e2901ce223a0c1c12f09c219841f7800b041a30220b9ce23257a236208ec11d16ce060c08e80ab0ac63e1c000817f0e9e15a42b58b5716aa226c35d887525d6192c42b88df16c619cc31789bf033205cc1c48b648333238c70983b305e60a020c1c001023a02ac3a785630ad615a40f48b570dce2d5444d887725d64cf446f819903061a041d8950904be0c4cc4d8b630eda18bc4fd81be833300042b1811d015615a45ab889b10ea215c3a787130cf24d2c0cc8b630c5e26fc00b820716ca0e245ac41e98e1a3f3c5ab8b55113621dc99e81830cf200745b181998002226c97588df2a06192c35d8b17070a4a6cc2698091be627720c1cb5916662c9c3f58b60823b02ac08e818302de15ac2b481e910ea21840cc41bf9166607a0cccd271aba345ca828c56830715ac0b781e910f61f4c43a85690e1a060c7e7868130020e6c6938c57113a3294097870b068655420c1c16f1a4e304c62b8d0501720ea495c411d8156158c0c18569037e0664000816f144221ec9a0887510ae05fc3a7850d023a19cc31789bf04e60e24651899d18a909ce64a899d188d04760b7850d056a0474b3241bf8ad206640df8d0931da2f5c00b984d2852081ea788302837f00040b78a2110ee4cf43a781bf0ce61db431785dd137e2364339816f144221ec3e9887510c2215c23b820704e61c4c9a592f507360dac14c8c5517e2149cc3480b9023e24fa14cc4e502de4f24a90803b182109ce6a8950518a1081e6238d11025e1c4c9a592f50736525460241bf9b02192c520864b117a34520ccc56b19ee05bcb32887510c23114681950519e9060e0558563037e05fc2b4856b02de060c00e934b07360664510887b26820b240b78a2110f64d0414c84e502de288443d87d310ea218421d864b15d230d464a9521057a1aecb6487328333081c67b41838ad205bc1398a2125d6237c0c1867311c6384c31783b305e607dc1ef418382de288443d93410ad20b240b78a2110f64d0443a88610e1a13940c1868130020e6c0cc8c53025e1c2c4ce8cbf0a1106660b78a2125d6237c21d864b05ce2ba464f418382de288443d934110ee211415587c90332060a155c16f144221d44308319184a2fe47118c3284e715ac155820700d215ac3409801073621ac13942ab9b0e31846bf87091961081e0b7966525d6237c6808cf50f0e324a0dfcfcf0ad215ac386816f05ca288443b884505ea02e4c3283ed037e19e4bf085db2ff226dc80d41bf82de288443d87d3017221dc3fb85690e1a06646c0867311c61db4317839b0bba0b7c0df82ab080604bc1068d20833305bc510889d25d6237c1038a2110ee211423f92eb11be21ec3e9887510c20b9c0cc8c5085eb05bc51092eb11be21d47e7831b003a4d2c6c0839b0c96227460382f517e10c6e7e7870d063236043b685dd1f710c660b78a2125d6237c606820705cf1b743c542e59f9e05bc60182e51b021db4b1385dd05ce361c6308d7f101e2614a5f42e782de599443b933d188a203c67f42e59f9e300c38682e519ee192c173816f09ca599443a92eb11be311417ac8611f9e1c34097870b068614243ab83ed070a6024bf042e598060b9c1728cf685cf0ea462242e582de599443b887525d64cf446f8c45025e0d0c42a8cff2fea0c6a0ccc3a92a41060e64f8bff198e0fbcc32411da5d6237c0cc40ab815634d408e80ab16cd0476055811d030605bc2b3833703d32884a5f8d848157047417381e9023a02ac17382e51a661be467c98f90faa239c4428783061621fa173c11d01560b9417382f50df2))) (q (ReplayFast.packedGroup 6 0x1c344718e130e6e38d4060858b15ea63842ee96130d46194c1408314813b009c285855919ce009c28580030c56021c04e8b85030615a45c886eb0fd21c342b58e130e6e2e7c5bd8b9d0bba2364374865107ae1f6a04ec0270a16000c315809d02da1d342ac8087045205fc3e285690e9a1bac3f4870d0ad61cdc71a80c11a3634bcad280e519f102763158c99004f142c2ac8027154a142c001862b010e009c0bf820f14ce027452e420f8e9a15641148569152e05d455498b910ea215c04e8ab71556149c4238fa10b1611348ae409d8dd61c34709834b1561009e28580030c56021c013809c81cb0fbc4c3409d8ab22d4c2ac8c91013a15643d9409d8ad21bac3f4870d0ad61cdc6728ceb1c5e3382013c50b0e9a1564001862b010e08a42b4817f013a009cc3b887510ae03945ac838916ca1bac3868e1306962d7a072c50b000618ac043809d004e61dc43a88570e9a1564114856902fe083c28680e507123152114c6730b4a63a2072d87710f64d0446580e4841f61dc43d93410dd61dfc3868e1306960e14a298c4e804f2d5c2b4889d188e28141278026813b2d0c64a856902de612c43a8861192e30d4c958ca30dd61c34709820f1939021e043809d153a2bdc2ac8abf15b229ac0bf874d151a0d2457c86eb0ad638d456584030b16101a05ad44115f102760438b5b0ab2021c64c816d02fe1d3469887c50ad21bac2b58e350806162c12040878ab2021c552808714c2021c5548a97317221d443d87d310c205d4271809d016a2ada04ec17f0e9a1bac2b58e35154e15a4544840315560e7c2c582bc810f1564bee808717a2338c2718c9116a63eec6214087afba021c58b8b5716c61aa45a14087afba021c04e856902de612c43d934110ee20ec21c80e50cb2027c46584531942128c2b58c9281cb05bcc2588752fba2f345eb8349073e4d140978bdf0e1a0d0a04ec63d18a5021e2b48027192a342404e8d12804f5f745ea40038a16009c3158003155a142c013862b000652cc5308a9702ea2aec439881713ee2aa2001c00316b65f742ac80031a6e52cc6858c99074e2f649218087268223bca7b92fd1ae21fa46b74087874e05b40bf86852486027c32c824f125220544e082ad10761fc401a84f3137609f491b845508a208a442d40038ab2000cbee817f16a652cc5ab874d16862c5c0b8809f095253e432d811f096e2f82001d7dd02de000c0bf80e5297e21ec9a0887710761564a598873179a32440b7809f091e021c156cfa12e5a63a4249860481cb1564bee816f01ca32a45f29243070e205c97594cf0aa61ac431493be81cb05bc21c855310f64d040728c95119a2f52001d7dd0ab233cc68c816f02fe612c15683851106000c9318cda855b05bcc25887b268221dc41d84390e9a2f8c04f86591d2a53e422984f3093e3e841af86770b99021e27994f8804f142c3158637004e021c28585590559101e2518f74855b298455a8aad154a2aa454b865f276a1acc37c84dd156e0e143bf40278c6e15640138b4316b62d8c5ab8b530d525f7458b40278ab2180c6988c99074e0ab464c8ce702fe5f745ec83b71896027c2038f9b004e3022301c2ad0ab2187c67186031921187e15684390aa64bac476863f0c66190430f8ca08c83643465186a92fba2f7a31fc2ad0872154c31f8ca1291e314a31fc439055a154c37592eb11da21ec9a0865f24c21d941c28873186918f661a86a9179518de55d855919e62da468c8d37194e220cc5c887b2682514c62c4635aaf6278a319cc6f1a2518aea86850a8c4b282c3c8461f82e2532a301d4cb297d002e5868a9115c62bbc5698667041a0fbc270800a8c0304bc62b4445a72a0b4616884448bff2b245638a8b10722a622f7c11326264f4497645ed81da4e9a1f4c3e910d1142e2c580aa8003000428545e780022e1a12dc00104b5177e0008b508ba70004ae145cd80022e222e0c0010d2d16ae00088f08883000422045a780022c422d2c0011411024e0008092882f000420b403d800200f22d1c0011361168600089be8b2f00047d74581800218aa2bbc0010f4915be00086408a87000439243fd80020ff2051c001014514de0008d748a2f00042e04509800245fa283c0010bfd13ee000909a89ef000476144ef80022bc225bc0013149129600095e089030004927428980020a22230c00109ed111600089c4857f000415f44038002253a1fcc00112990f960008460849b000412643e180026442151c00105450f7e0008c5e87a3000422241e1800207820dec00103790dde000984486d70004331436580025e8a1b0c0010e410d3e00092f8866f000498843278002173218fc0012bb50c6e00094c286330004193430380024a5a17ac00113b90b9e00097128573000415c42e580025622167c0012e41043e000810e85930004acb42b580021a62155c0012bbd0a6600095dc852f0004af14281800254fa139c0012b1908ee00091c683e7000428b4199800246820c2c0012535053600089c682830004323411d80021b6a082c7110d6d039e0b78a20815702ac55680ab157202ac07381410ad615a455486e709c60414b0d889b14ae192c97588df28ce465c55881851c2604720a0c0e70156158c2b58569155225f442f88c7029a050444d8a4125d6189432588df03e6519c339876d0c5e0e142ee82df28ba) (q (ReplayFast.packedGroup 6 0xa740d0410ba3ce032487d81c11fd2427c14e909d0ece072cbe291e30216023c1d78045074206bc8f48227263a1ec400441af819243ec0e08fe9213e0a7484e80ff0ece513c8eb81af2f8a478c13784b523c909be0b485890e6a5f52113c22d044e46d477891c0835f03240e0909f039606bc0e080c91fd2427cbe291e3011e012c3b3857d23ca5ca4a2786d883973be401982991f8906be06490fb0382427c7f4808f075e0e848ea97c523c6042c0228ea1236a1d9c9c08ef10e85042e20c840d082647948ef91dd0932143ca0340c98382032408596c91f2654540d0410b878e08448f2810b0a3a477c207804901920e8477c81cb227a5b2484e8035059615f48f391e32f8a40e40d791db27a247542ce91e9085e0da410f874304de079c98992b32b0601c416388c902810da601a90990a5a3642165c21123ca042c27f851d23be5b2484e8035078e103c024804d07420704165879310da0da436343c781c6036c06a91e31f8a599c81c42cb8422042c27f851f009a0b2c00b873b23ca07049c192c706d3000c8f342cb81924f420e5c211021614748ef851f09fe03240d381a92072476c9e883c706d2069c81c91e5081e012477c811f23ce0b2c0e5857d07a61a82165d1e5081e479c080811f07423be4a6282cb07a70f4c15591e2878f475410f8743046609bc0f38219059a47a42e793f68597038c01a96f2855712442c584270545042e09f80c9842247941d081c1005a009407e810b02263e4c89e81a7035240e48ed83af0192126c248849923c6477c2be80490556584c09e909d23ca3be403c8071018e0b3416587432e1626ac1e942aba3ca106423b810b213a03f40168ef909fe147c2b394c5055661fc1e98d3f12d61bb46de40c9822644f40d390390382042c7c9909d022e045407e8025005a08448f2804d1df2032403a807101da478c2be8419027a13fc28f94c523ce0f4c00183e70f0a200a1d7c0d101c6032424891e2874305140a590fb06d35b2484e425bad820d54ad6825b16490cd65af8b6716aa2d6c52b8b56840b0e8438283f325d65f7c318862910320da20b8c1712cc906fe4c9836f207d029ec1786a48047008c22940418776351416b4023814e003467380230a7206fc19a80a70bfa00342b380411afa35a45bb8d650e02138c62e9564808300342b38335014e17f4102804119c60ebc5618a5715790ebe670889b25d62d4c67588ed31da1c04ab18bd10f2a0eba19ac00d0ad233cc053c0230a72029c0dfc5c9020b163400140a78046081429c800d0ac601042cd85630c1e0fac08280ef1cd1010629c80230c1e1c4426986b68047003410285dd0a7206fc2b480a7009a1c44028852109be159c2fe802313d227cc4f687012aca0eb44bd40238a7200342b482050bba029c026871100a2148426f85fd00460e6c020937b10ee4bac44888ed25fa28447578a42808328bc5198a07105a4bf2011c023001a08142ee81bf009a012c02041bf926a24e449d88931281008e29c804d00a2008c4e540a793f2287451d88931499008e030928e801b07ec011804f001a1c442bc8055887e19d44f582e70a6e58ca006c02303f60a64053804f08a2181c26596272f360034055801f00c23e6493b8795009a0eecc2681a3042e25244a191970945003602a80a70046114430784cb2c4e03bc2c68567001a11b41e381d5251e0564bcc88b6801b181c19a800d1342056445b4055809e132c0fd80550996589c46881fb037e0ff44da41bf809e15e2053c02308a2183c2a0872f0a72013c0538a6313d615e2053c04f0a723c6c2bc404f8996114430880230ce618bc078804f091e018c30781fb2c0e3e642d0828707ca124c483404f8e1a19cc317802301e2114430785910d6e03c4500402388a2181c26596272f361c6c40984b7009e008c2c684cb01563c6c19c81bf121e23f448d8915121a248c0538a84837f132c0258d5f009a1d1c78d844b0d0a15ec2bc8f9909fe12a2011c4cb08a2013c25b860710265e6c38688a70ad2163405583b30046008427582f4809f12dc22886071026177426596272f3621ac027870d114e15a497a856b073616340bf81f7073202ac19c87fd0fc6074c2ff890f0d762452027c6770c5e12dc22886071026132cbcd844b03f61a142bd871b037e1634055804d0096008c010804f06721d1c6af975504ea11bc16e84350736177c252890b088614d427f8578896f11443038589102512a64858535088512964908915121e360c49144a3929627d44a04493899660f47f1836b0c5d02ae055859a891f5e6c6f88def0155115664f8cbb197a2d143c58cae852303c4148445188a2114e00b86d288a3076c265876d0af10e961d28a9488731a0c33e833483db157c0f64407825e402a1d3c53900f50e26244979686bf04bc9ac434b869639ec07a94b8869746942c98de10d390c5681184a480df299c0378a74857b16342c4850a855b141c38687110ae50a06155813e84fb257416b424f847260ca0f4cabb03d22ab2120c589000508a66408de90692334a107c01730190216c2c94190109060e09d832e81cb1e5418d922726a902d66d08ccf1aae0d2463e409d8ff632ca043c4030e75009e3888dfd05e9000e3158027013a2a7456c80b50a16009c04e8ad9000618ac043856915ca13845358559157e19cc0bf874d0dd6) (ReplayFast.packedGroup 6 0x1a041d08803297a1dfc01f83c7079234f4160c60f05810e8627f83a08507302c0ec828316ba2abc22b8e03153e535a22bc71525e90e2e0b78d2a85072abc252838b0c962d7422b8c4c82db0e2c0b68d2b05063132252c80318162d7438a8d41297a0e6c686877f189a34ac1c2884889470e141c587651a81127692b8ab489270bd41db448f85961592240c7d3038206ea237c44b0ab911b697b8a8888b70a4ca13889530a219dc2bb44538cfe0d3a228c59900051016c2c982e849b10fc12643f7880a01e41fb444382de599221bcb55086e48c45ab4435851a09ca19cc80306721752212d11f031e420a211c95d07fa4e42209c8c10209013e33b830d002e097c3a8818505e61824c059425009e0214ab3811d1e4a0b5a0f4c1e91571103609686a2847718ec076823a86ff0eec1bf4395b09a005c3a7832709010b063bf8359273e4f5c14782c0803f007c1ca42cb803e0b2a1a5c01f069502ae00f80aa857b007c15e4027803e009a001c01f0005090600f82408327007c0c94405803e1ada1fec01f1c9d0fde00f84ac87e7007c1fb43af803e1272147c01f051d0b0600f82c0847b007c92441ed803e2d1a00dc01f0035076e00f8e1483ab007c7094133803e131a096c01f1c19030e00f8e088167007c70340a9803e2a1a04ac01f1c01024e00f8dfa810b007c6f9407d803e37c2037c01f1ba5019e00f88be80af007c6e8404f803e368a00ec01f00f9002e02b801d07221d3c339804f0a2e133c25e84cb0896002c1b6836f09ee1de40a082f50ae2116c36884ff132604ca005c01d009e132c03197a711c651940058aaa80af013c26581d8809f00741c886730e9e1a8c34e8245009e03d417e879b076254247e7830326965e44baf945701660b72027c30d002e1d3c033819900ce00741c8950d009e015c4718300809f007c339869d08621a8c122874f06d6013cbac806f2696162430c89bd08ea16dcb94895480df013c339869d08621a8c1d898590a91019e00f950d0156019c2af928880cf19cc35182df003a0e440338a7f00de2b9c02b88e328ca002a037d7a70e2a15b45ae839b04e22b34579824b0fe63432033c01f0ce61a8c34e8245003a1d3c1b583912a1a018c1d882fd00ea00f470981ec80c7238c00340578e9e0db41818570803b007c18680170ce61d3c02b80630039015e00f8673061a005c3a7805700c71c541ef8e0109d2053202bc6730c5e27ac34f86a3085e133c0ea801f061a005c3a7870d0d6e00c60cc8570803b0c349e180170062003400e94651766018a018c01f061a4f0c33980312b9e61341c080a930b2021432296a9075e0cb411e82fd093a58bcbae869c806300c43a78673064e005c3bc8480806319cc4699501114e1b2c9a588e3061a4f0c3a78095285258ccb18830d0b4e007c0429859310a5aa4202832f11d200c2005c74f0ce6050419b8067030a543427f836d0b46024c0ed874f01264d2c33984ff0c5e27ac00381d900ae2a14180806f034618140968529001501be061806e83b70db41329859015a60bc09e96a903460fcc265933103b50fce00f982f04ea5fb405581db92a2185a0eac74f0ae251944f580a306060cdc13281d506da02b49a585a683ab1d3c181826300ce076c2128673069e27ac0ea871300ab01542d341d5861a005c3a7932f075e0212031c74f0e1a1d742b88997265e028a030c6250b6101364618f2d06de0972025d0770362418a00fc01f00c601840ea4021837a0cba00fc021003e05f4025804d264a24ca1f5c67302810f9e32f8f8087a7642c47c43cd879a15fa0a3c47709b5011e0a3804684fb19dc13e42e78cee0b9a1e4c70d298d0f1e38694e8875f17e4c3543a191463502058c0f301610e5600b8e0902390da64d7810486731b1c2f542e78f2a58fc18d82f314a20bc421788c88597163412042c788d6332a156c15101c226ca116d527076d08161028b32839f2aec5568557152d06868cd935122a5046e0ec803c81330b9c04c410b81d25b12082c2ff0009032664d85571a8502be21185892b15011e112833d12b100deb8f803f24b500462bd83bf00720124116805d106a207494284ab09420044b9e871b09fe0c02004c047278900160028105230100160858005227a03248f2972902360682002c0c923ca0e840e080091df205ac1e3810b03160e54958829923ae516c19283290642078401291b523aa01d42048429086202bc93b8037045647748f4844b04d20012064c10b0a46070400491e701923f141ca81cf032e475c00382a3af32004a064d1e70a4603240048ef9023644f4958818b2d92475c87d8007055a478c49784ff0a02477c151811107910ab612d842f06421cfa151d6c921f60324004857d125e2d2c27f85730e1a0bd208dd1e7001254543f3811b213a06548eb80070027004c156426f8e5a5d62113c7ad0fae3c820e7cfc5230206840cb832123ad072e24882a2820b0764004d1e7044e002487d804d0a460412028c113289900268f380090b16478a004c0510012072c8f38339000501462c491e68013072c8c080e3028a03242bd909d00a206840e787d70f5a0022028d1e700a2089e2c491e480a342740e5918101c603248f38ef90a46106414c8003207201448ef8e630b69072e2c691e6835f005c167410b94c203260e08ef901923fa484f810b0532))))) (q (q (q (ReplayFast.packedGroup 6 0x554c6a838b2df20374ba390410f1a112cbdc404981b6452401980cb23d648040aa80e30092103c040931d0f625b24b8190a68103036c8a4808301c6032c8f5801502b208bc11996c901ba475c9038081016647fa06dc0510029032e00a8f1f08061b1406d80cb01c6044c0bf957106f5038e00a96c9214e45244ef8f4301c303bc4ff40db88c2584c9e994610ad208b2065c0cb2082005453080db23f206d4028914881b71184039928e8197005407489ff240902068fd98d50f41005606d961301c6036c98280db2c6a463c070857b04224a5490092050196020478f9149034e4104b3382491f9a241400a40e381022982070c2110102035206ed1eb0456051a06dd18f0142020427f85130a3a147c90091fd02a6012420796c9214e00d406d91eb01ba3f3407182ad23ae481409880e127061e4a070c0e131a9051e0f591b68263429c900840f1e3e112c09898d508ca117c8ff82c520820ae41fc413182a60fa429840e3a402103c024918f02a63c7c2bd9295240a005412480e32082112c232978323f663543ce8825050500568c79201240a4a548f590a702a63c7c0028015045e22ec15597c50f626354abb914881c747ac8538035240219ec07c920731d608cc3c794ed10466354c5d8e610b521a142fb40dd81b647acb6490a7006a144c900851d23fa103c024918f02a6147c27f80a1010203742bd92952cce481482084692f6e452408081a7268e475c33d920731d65f04bba87a731aa552423b842a81bb429c900840f09fe481406e98d508d603862fa800310050376a6280fd020254548a440db8a2602048c780db252a4f4c8a48a61034e4f4482080252edd036e040851301ab05b490240a181c6036c06a91ff1f9a599c8204081ad921e447ad897e80db1064157957523fd0056820918f23d6001400a81a7017e452403691c5054a044c955920100664104192822f231e054407093131db601e403891fd081e099c17585c70af64a54342814680db044c9559201231e0014040809b006608bc07093131db647f456e82670f3a15ec94a97830142112c134806d13165f6c95140158102026c002815101c2073400a87d705420a9478791c50142560c03640d3a4c61592065c415083a103c15791fb240e47f4232821309120e2433d98fd09a9019e0838045034a038c098405d829214048fd9207082200cc02280dd23ae019c48e85151042207441581f90be6170c2e285e908ee4714065805c80cf011490391fb0a02052406e91d70a46104401983ed01a620ac433853331d617c43c080db00ce463a069c0dd23ae104401981f90be6170c2e285e10bc611dc8e294ed0197032c069904081bb104401980dd04621e343c094ed100220ac48e85e103f1019e2918067086655742cc920483d747ac78f8225045e08cc8e291d703d6481a1c5c049064a5be48fe434d9e3e037c06991ff0623072c82042bf86220cb2157c40f082a47f41e091fa85473ec4abb4283877e102c1ec42678092103c15641ebaaf200b415f41c58b2238b20e1c58d155d062eb8295b9031506de2cc834c83471514388854c831714040fc418981e600720c3c3c109165d6c2e881eb090605020b6c003155d02f621695848087010c0ec80bd02da3eb41d594292fe65e320b6cb5d00865b2405e810d02da06aca8987e71ed105b608695151f1902f602196c903b205b40228b5d155e02f48cd818700660974be292092e520c848f681c50e36482c20c83291b2208ac8dc418781363f448fb40bd821a02f419f416d955e437c0cb90ff221202f619097290545010e0ec8042815b050c01a8045081e3b5a021c18910061c6c5ae816d155e447c0e281c303465b2483787711c2e062c01a829912a640440218187042202f4b09813d027e1814a32846b00ee01c401580252296142405684f3082a4acc89c8981113d068e5578b5d223e071438d816d0346432c14c8f9b0ee200cc0cb9143064216bc14182670812072c0f081b708321832141c22b065244b2133c0451b2106265ae81d9155e099c3b896c90312466a124d7eb092209220c4c1a503123e32133c1d916ba05b414c8267155e068c0c581873202584c09e813f12a601c4012927f0661099eb6496c3034505b63a8816c830f2d7401d8267155e0764401828316ba068c28986050a3e385c0c386f11d3e021c686856509e611ac8c8418796ba2abc1578187034e3fc2157caaf16ba076470b88030506068c28986050a3e41bc74082af010f1bac04342af9a1a1594279846b2295062e212818b032a41ba141c1d9155e1dc401d8b5d04cf350c1d68c4c82db2a7c740403b9006343401d871502da0a0c13382af1a55099e13383a0855f2d7455798ed0ce60e545ed42839cce238a133c03b11c605b415093d70efd00ee0b682a1155e00ec1418d2b04ce05fc15797dd0e810abe3758e730ada0a845ae82af223648fc80680b919f50abe5ae8e0319f6128c157426782da00ec2b682831a561d241508b5d29ce1d0417f82671cee33ec69e8bdb087634a451042678dd639cc2b68715277a0e2ca2f82670a3213ea1c5d44f0efd0a0e5ae838b155d00ee5ae8aaf071635042b68d3d16ba192c0b68aaf1a1a28d464d855f1a5633ec35d803b070a0fd424f85bf3012009cc15984c82db2d7455782831816200c7e7816d19350a0e1418c0b0e2a) (ReplayFast.packedGroup 6 0xbfc24e800481ff005c1fb40f783ae348a062c49b018903b60228f7a81d711644f840338d8600ca071c56902350266193809881bf18b41b340dd8596157a06dc643047503562ca845081a709140ed830481971d2431340c581d613ba05fc597247502f645486aa81430cac303875a812312cc530408382f21bba00dc13b0d8a1b3400d873880ff509c2bb406da2a6063c8574067865604ac0159419057d017609b813d09d204541ef405b86ca6312022c0451ebe0a62024c2d12fd5011624a8f271af500e6388803f0e7500ce36582ce803f3efc0c69096802b03a4b4740118136047c24a400f801e0114050918e801f0124019857b00b6007c019857b002a440c00790a701fe050c01c8045231e02fc03080108073127c0249201001e429cc6a84f3240a11940698c5a803f00cc2bd8049003e47f401c805b83b24a5201cc04924020054881857b001e3c7c248956703963f34213842f31aa017200fc0330af6012400790a7002a440c24c801f0072016c8c792952f8a03b421084d7240a452423281a531aa3b2a02dc033093215ec78f80e92eee0744c7796fd1f9a54648a4809100b610840e5405b9e3e47fc02d84390281016e02480152206003c853814323f6635422682a28073007c24c857b0092480400a9103001e429c07f814309fe1494b7c91fb02461ec43cf8827007247fc94a977731de3f3403f9740807303b4210977909ae0ef422584fc803f012400f806d252900ce0249201001e00548818f1f00ce00e428091fd00b600cc036c00f214e5ddc0e8806c803f003c03097c50b26108400f405b80ce01140078015017e16c41208b5c8073019c0249201002a440c00790a701fe050c02d80390a6221a43d681248073019c02d804924020054881800f214e03fc9028039115a0b2c3634039802a011401c80be80b7012490080152206003c85380ff0286016c20c8415083a103c8ff91fb240e47f403083fd23d6020c09a87bf0f7220343d68e190a5e0d42041c01522063c7c19e81872389019e90281c301aa012603380da808b5dcc9024039801e3c7c019c299106500be05785b0803f452400790a71e3e01244ef4011844e048a007c00f002259448ff40118022003c00a9103003e452402280d101ea03a4077800520823f340d88033010648040a48419017a11dc23d91fd280e47ec01787b90f7a3c3c3d481dd2e120b847b9402f8022007c8a4804501a2003c07a800501d241040778fcd0066020c9008419017a11dc03a847b23fa0ffc0178015220606c40398107018a00e47b991cf054208548e24039801e01140778fcd0022007c8a480d101ea001407490410066020c9008419017a11dc23d91fd280e47ec226807507fe0ef400a910303621e9c41284fd007214945ae40bd802a440c0d881072e1a1e9c3dd97cb2e0a08c411191fd240e4a448e24083801e011403a80110389020623b8570808b48141ea800e803f5fa40074011801e5fa40078039002247f428d800f02be3c7c0d74011802a440c8a48107002247ec0419201082a13fc007815f1e3e0fb41df8983003e13c4363920501960b3c06288ad03161bdc38887150f721ef4400882f0be6199c02283db0b522dd43b296c3271e5b1c5e08bc304ea0a6c0e99620808b003c25081b723fd007e00891fb077e005488181070106480420a814909fe003c06580c52d16062c3dc87bd0f822004417886f09fa0f742f985330896178423b84a1240e47fc07b99208023003c00885911e3e003c008842902be0202008c00f007201140088fcd001e3434b28920123fe106400f404580223f340198015220648040a484ff001e057c0228f1f2fd2452408380bd0af614ac00f80f7084e00741a6821f0f021edc06281b10621007e2bd80152206003cbf49149020e00cc900814909fe057c0228f1f23fe037cae6802d004a044400f8711019603143de931d043e0d6c06e40cb801e005488181b12d8a03a482040bd801e5fa48a48015220602f40d890410072042c00740bd801e2d7401cc58d2409004600782c72409003e00782cb2409003e01c9149001e0044900918f002a440c78f9205155e4a5405e8fcd019613fc280833923fa5f34387831901c3005c39d40cb87e21ee4787846f120500e601c80da815f005c06540398022000c00a80110b365f1405f8a61001f0044900918f002a440c02280af021a5aec8f580db0af609042cd8b6d2f8a167c04480bf08ce05ec8fd8121007210544cf800f0009036e00b920501971d942af40af802245243f79205000602bc05ed3612fba0d52057d18f240a000c00a9103034a4a545ae4011a31e005488180451e3e058c008812b2e5206f4902802d004a1fbc2888fdd0b1202bcb8a96c10602481c7e091fb0e36043c0508039217a47aa008c01100cf16249024011955e48148c780a102c600548818145008a5ca4057914923fa069404185450eaa02f4204843123f647fc9038039002246dc19191eb04664d1c09380672e3a475c8fc833d1f9a0a4415d91c481073c7c28881bc8103068c0de406d9e864522024c25b1e8500561088015009201b47e680df020647fa024c0491f9a01b600a80e12409012606591eb2402055406d80e3229200540ac804923fa147403697872c6a00b407e90a72aea47fc04082a3089a47ec1c580dd2dc1020601991eb2402)) (q (ReplayFast.packedGroup 6 0x3cc1d79572809f016418680bd07024a9c049801d0c72019c4f1810d009e0eea033d65506b50166049801d061a03e402c832d041e5aa4123993880b303e418680bd0702024cbe292a707763514186801d002e01644ab82d70166051cb54806681f31d4405e92a71a8a050205ec25f0776024c05e801d06b618d4a4440bdaf025224049931304be036c08040a9861a03e40a3879a8127024c12f82592a1a01c401880a9025205840b29851141a04b40018f2d017904b62af8b6d017904a6054809304be036c4f1815702be04062598018815350dc049c201061a0e0403b801d0ea2083c04980a90cee5f1416b97ab056a0c9c5fa857525be42b2054c67725f664742f6869b05ad024e1868381254e005c3a882bb03ce49c4c7e871704120b94027401d803a0d644f18129061a0cb404989d9003a0d644f181290ea21a54169409380ee1d444ec86950c0e08240a695ce803b00c400e83570c221cfa00ec031061a005c3a883af025a00743888093012a02a408e84e70202052c19981f32f8a2b5c379927105ae0eec2b684c90892174a0a5c7110ea20b22080c0b30e6d00760968101003a13042b84101898a15c2018c30d002e1d442168101065e0ccc0b4823f003a04b4262803082030c3400b875102c6053c080814b025a06649ae414b861a058c0a7814b2722091c17c414b861a058c0a78101085a054c0aa814a82a7054c10041558ad215320a9c30d02a2058c0a78101085a19dc12f93c305ae549c2f684c30a99054611c82350659053e0a381ec8203053c39481011a8a1a7a0a7c75103790406186875128524a9cc0a81bd0e5a1ca419681012721052e2c7854a828f090c3534121865e0ccc11f83f32eb1040607c960881c70a6499240df8732003a05ed631302a0c34542884d0dc2274a05bc0b703410206b6492ba80332d6c00c8b5316ae02045b393f100322d4ca228b56810302045ae80a385961882040c57b273e0066051812116ae006404080bd029e2d5c09080a30032020405e8b5b11364bac46f80df16ce58340a940dfaa1a028a05ecb5b0aea2da427180bd16ce037ca0b40bd96d202f406fc705166502f612680bd16c62c9c5308b69109e4c543f688af11ce4b942a8854f02d618c4311837f162e2ee432a85dd29aa4474be381f104f2064413d408180322d5c5ad84e302422d74051844b126224b45b282570dc602045b494330df2160c1e6884f16ce136442988c509ea1c7c98383cf0bba4eac7eb408196ca2d740a99253029d00665ab8b5b09c604845ae80a316b2149406f8b6301022d9437186fd0ae62ccca868b672c1a107c4be89b916c2217c463801881032d8c2b9808116aa10fc5ae8b5b16b21494271835d0cfe114c58b864d01c62d9c373960d267225f4b2f88db11aa220442b930d0afe13e4c49922f095e052c080843d02ed038e3a8877f14be0db40a040df8242028c005857281472d5c0908b4301be051c071815116ce1b9c5ac8b630e9e2d745ad897d10be2204463924d093e1db4a3285710bba028c46783ed16ca4964b13870716c105465b181c902471d3c3f4812281c7037c5b1814716862d5c0a88b5b0ada2d5444d887b2682298438a88a70736038c45a877f072e2c5a0a8c14701be2d8c5a18b57039207542b6833481bf037c0a3c12116b62da45a18b5d040a298206fc12116ae051c06f8b5b16ce583446a930d09c64c9c0a7c56d16a9037e5ab8b4303922d5c090814701d629845ad8b430efe15b41c28b55086e037c330843b10ee5f749288b16828f051cbee814716ba2d64292807b16862c5c53081d9070e03ac0bf9163228a15c43b080070d1638d425f84b907e5051e5ac8b672c1a23549868b4314c205c45ad412196ae50045b386e7028e2da40a78b55059615a40908b5b16b20f3c44d887510f64bac42b87cd11be05445a18a03162e05545b1878714c1055600686730c5e1dd45b2809b052661a4530919701d605fc776819e82a3051c5b4815102a7002c5b14151829e2d54a008b6716ae113c5ad414f828e15ac5b4414796ae50045b386e716b6507c5ac8401264220c45b1800d16c9051600f873e82432d5c373856b0ad22d6c5aa8b59113a226c43b887511224cf442b84f50a46053c386814516be04842ee85fb11b22d820a2c64f0b5a1774ad9414385961252098d86107c5038656b844080fb01cc127405784860bdc0a1805700f9019e925806681a31d3c1f540bb859600f2004c41b0011029e00f80a701c102b6c6f8e6919c5029e011870d0af1007e0a1801f098619d494780f50d4a1cc4395834a803f0b2c0a180a703f60034011857b028a01cc26980f501de03a435280bb0bfa007c6b3856f29e21254098401f81ea508435287310e5649042fe95a501d203bc0fd827d028e007c056897111c615e2056d2a901da387c50b847b1836305c1eb8c20803f02ec07480ef01ea034438d883712e23f0c056801f2269051e05d80e901ea034438d8a61150a20dc4b89037015a43cc81781b1226902b611182a520a6412c7fa80ad201105169478142814f029c0a1c13709a613441f940a782c207ec0608357025a029a09bc0030b3504d649297491fc504c64cc8a60824f4bd4081412580160e62091c0550ae1048638687d0821f176cbfe85d682173e3c0d581a51ede5f147d1410796b6312c0978d1a8207) (q (ReplayFast.packedGroup 6 0x21dc43d88450fa611fc0dd849f0382166a059d7c52f22166a02bcf5b01f5011e0198567057a15ec02b80190136164c2c880b3008e3d6cb6487de808f02cc04d97912ff205fc0c084ff222a48847d99057243a0de406c841901920224bc787e72e963ba40be90bf23ea03f401a804723a24a7c06798df25660f92067c1490a624e2470c40c9afd21f7a059c09b00a2513cbc88fb2814700cc68b409b80ea003ca27809b1ffe632c14e84b28137559c7ad84b280eb0e1403a4087806634d203ac5b30fce16c202bc0190066015c15e8065808a266202bc033057a15a4000896f0a0501560198df90a76327a01cc0b30067543405181d902fe529c0518057000e00cc032805700aa2f82019c03900ca04cc051874d064200cc03a81e1079100ce03280a300ae001cbee80390c2a0c74095874d0066048a032c00500ca00e402b83630072028c69e94af22550196075806500ae5f74b8380a30136021c06d912a810f028c00c80572fba1d340678bdb070e032401d880300f64c943868086819f51b402b409b8146006404d80571936326470189a9225232442358c95224252fc9d1887b09e6066a03ac11100ad019605197dd00ae019400c81c717b603ac02b8be10fde0ca42de406581d644aa02ac6eb00725f743a6861501e2034c3b2845b0e7e0194087403f82b60d8201cc057014600e400b80070ec900e63bf8393014600e401f88e28073028c2ba803900e201d402b877f072605fc05181d90e9a19d44d3828f06d60ee410b80ce80731fa43bf85c9002e028c3a68121132e0fcc01c80550ab9015e02b97dd14f5015e5548aad00ae2984375876509c60e4c54b8fbb1511015e0808aab156e2ab40518aaf14c2049c096839300ad04b60518aaf039e0e1402bc0571575049e0968ab702ba1c54bee800b024d02be17f80ae825b028c9cf4101825a54340804133afba609a087d7dd0146043a096caad025a5434075412daa1a13942a8887b26825f7454b8a7b187e2a22095c0a30ae504a60e3801882471d3437587110239048605185748223028c003410fa4b60d4a085c317027504065308e5d152d03feab085aa81af0e7418482530f12201c15992c106820d1406b822f05d903e625993bd26a503de0ef8d1281e710ec25389a50031032605180c881c31a8cade845081bf36246bf8cb10692318205ac70d016900fe2e4855d02460edc38692930efe1bac01f806505821cda06dc019038e34aa065d325003103069de804480ef05bc9d99664805b04f409f8077005a00ac10a810e817b219471140b383ee037a058c6130e260422057c0f7000902ae18781ef03fa0cb411c820e81330c241cf84e53226352c272990e812b10ec1f789ad2c55024e099859e80f309cc2cf406bae3e5ca4090405980f254ec31a40578d8e1b8c37c80cb09c62bac183884f068e0cbc4299886809f1a0c04c402191ae31aa00ec05700420074027895d2a1a1d4409b8803251203842b04057809e01ac010830d003a1a9400b875100ae0cbc4af975880af058c0cc854880430074027830d0d4a1d4402b87290e6a008202bc01d009e2574186838100ae016400b87510e220b940494059803a013c4ae92a7061a0e0409b8017040e15ca02bc01d009e25746a292a6809f013c02b830d003a1d4402c83810c7612c40f1805301820cb202cc04f00ae0164a86801d002e5ca405596bb1c6a15ca02cc30d002e1d44388811d012a0f44231405780b2013cb94805680b3015c027830d028e007400b875106fa0e041e881bd01620cb402995ff0a221de438c4057803a0c3409b805725122abc02c984d070229c4132963280b3007402b9289026e2abc186814716da267c1074057803a04dc057404f861a0cbc0a3801d002e013c33993c300ae02cc1ad953b30b20c2c02c869d25021862059c30d009e19cc197801d016659041f940b3809e19cc1868147003a078c19982fb3012082202bc30d06660cbc0a3801d309a015c1c0404f861a0ccc1978147003a013cc2683810c76097c02bc05330b2015a027c30d06660cbc0a3801d009e50a4953981530b218ec029805783c60d6a027d50d003a1d441bc804f00ae04dc0598b7d0aea0c0c2b140b38e220eec17b80fe80af013c18680170ea20662027c30d065e051c027857305965d6402b83ba816309bc08e404f803a04dc2b940318c02349a00ec04f003a15cc2618578803b00c4058801d021a1de419f401d80620074054c7792851007600e8031061a0cbca9a93c301623d9405487131766002c00b87650a7a61443bc8563106e3cb454240b180620c343bc837c8153007418696510a09019e0858fb48063013c00b875100621604018804f002e1d940058751061a04742478067184e4f0c00e85712fd600f424288a70bce4762033c6730ea2130c453844524ca164c2f380d1030a09940588a7123b100c63a88017061a04749e1800b0eca013c01889e3065a0444b1a83cb01a2036c05480b300ce5734001856080cf019c05e85931326006205ec48d025502ce9e180db2c6a560c2b5855b1526019e1bc97e904ba0062027c30d002e013c0058715012a00742b487650ab64f0c7b2806713c65b24bf4899b0031024e3a8814c80cf54d4a9d856d09ad01661868017030a02140fe858503dd013e02c830d017a0e040498751009e0ad4c05829b0406) (ReplayFast.packedGroup 6 0x16401d81d9027e04a48d74059807607642b6835d0206096472b8391309a04fc02c806b018a4a22048c16f012101f6121807c812b199c04a40138596004a010c02107f503661c68a8481af0b2cc6540c981064bd2062d5932b560a6a052cb732119017602e870d006663fa02ec019018a017438694bd0efa19fc07c951902fe029202ec5130e1a1df433f88e3006600ec09f81d92512186c00b805c818b0314289870d0efa18ec471934b0bde032423940c58e1a1df433f94bd006603140ec80d70e1a064a06bc38500664ef409f80d900310316386877d0c764a9a060d1f72156063c8a840bd818a0942053c56b014d02d617a815481532664a8c898c807f4b943c18c37264d00de0548aaa805304fc0ec803f061a1d4400b80b50052066401b857509224a2201bd4fd2fd64a22014c7510ae615c404194fd092204749448037018e00a492a40b583b204fc3a88017132600042b98083050100fe09f8751002e200c55780cf007e00042b994691c6902ce3258649024102a60a38a61152e2a243858aad146e2aa2034c039016602a403440b384d22a5c0548a8504a61c6c34283a515122aec38293030cda23ac47787f701ae3ccc1068ab2815307ec33b803905e61e5418d819b14a216e417896fd327501be00f873506ae14fca8f806f0d490276041827080c72adc04c80633132018c041809904b21d4416f8017309a0e44172817d01120a6a031cc1101f6328c325806300310266342836880c74a643e44055876200ce031874f00aa0394a5e80330071015600c8063297a00cc37b82cb0d0260049a585690ad6048c04c807b016602740bb80a900aa05e408785e50221015602a80b502925e2c0a540b582ea454c8b2839f0a4e04ca054c17b1a1502760ad80a91a1605cc488809d09c202d40608c7f1bce0c2405e40c19a165e2c47b40b5993e5e2c66840a98c9602a405a8cc3148232da05acc9f0c96179422a885d1482037a054c17522d102660ad86f71aae314c0c69481016a02a41a480991b2d02a664f8cb5198e4f2c66040638ad215ac03188a70032048c09c93bd2a324d4a031c0c100c64d2c2b4856b0152314a060c063269615a42b582cb030a067c0ca80c115a1065605c819503422c2a0cfca85018305bc0608fb322d2538c0cf41958172065457681a18182415a0cac45d18a506161658063269615a42b58b2d176e2dfc5c98a610182483c82b82a91132172a054c0a91741018e00c856900f60b2c2b580d300c64c147d941238ad2018c019817e81a7034ca8c800281934f4c13b93d0816f46bc961920e815337246168d8b08ba3792048c0b909ca10ec2aa82cb019100c609680311b32053a041c7790067020c010856b00661c4c38a80a90d02097c00c82cb01220b5416c820b2f8a02cc03d826d1a9e340471d8d308153020c010856b0e2a4c149de8019013f0b2c7d940918042097c340856b0e264ea416e823706260862041c0210ad61c5436694fd032a0064031c0b72a360292010c02116ba0084386877901521c4c0108d3b189a00cc38a86cd27860deca42809f1815008604180330e1a00842948c548043020c0108a8900c607648d54063838e2cca010c0210e1a1c5416d908f00f6020ca348c530ce6061436687792876018cb7e80908043020c5e5870d0066048c5998c5515120084a924083827e1c3438a8083000e0c0419c922081071de4389870d0e2a1b349e1943b06f658c41be9305043a020ca9a800f03b2509cb5d801d1086040a091c0330e1a1c540d081d902ae03ec29491ab00f6048a0d0c70d03b200f40a3409f8b0e43ba019c09f00661c5468e403380661c3438a874f03420ec42b5812b1a4a2f5c00c8cf71a361b7c0728d2305622aaa0d0c77900661c54366856b03420654a148bc91632503c5f341a196b2301c1d48c48832b06549de8382833f026c05b40338e2a09a401980af0e261c546908033180e092c09586570e8a027c68e8c490016006467294ab04d502a60038aae80671b34a7e816b27860e14134809f0e1a1c5468e812b1a4a1b7c2b58d1b19ee23d46728033054e348a04fc7150e1a1b3404f8c07278615ec0d0409f833e1c540548bd70cae1c3469286df0e26348462486bd0542092c05781a3070a4ec446e87f1267a203cbff85dd1a3e16ec0f8827f0016339404f8aaa83471c54054819f17ae003c1c68aaa8343001c555419f8e2a04aa0cdc67704aa1e542d58962832301140c888c282bb05740824189af5e0a7c96894990d3e10bc0c4419584be50aa0c8d6c9132504961db8337077500ce0198124806300cc018418d806611e20c5c03303d1061e019935a82f700cc114417980660a520bbc03305d105c601983f482db00cc3bb416980664ad20b2c0330ac5058e019925c82c300cc4aa415d80664cea0adc03322a9055e01989fc82ab00cc1cc41538066315a0a7c0331825052e0198cb8829300cc66f414780662ae209fc0330abd04ce0198c8e825b00cc682412b8066349a093c0331ac1048e0198d58824300cc58441118066370a087c0331b750406019856081bb00cc06e40fd806607da07dc0331ab9036eb06860b0a8d022e4ae808b27c503660df825c80af40a406c817f00ae09740df8195032e3fd43f38f6e80af5b2402b40d9a052264c80c96c91149034e9ca95190b35033e02289928193)))) (q (q (ReplayFast.packedGroup 6 0x20401b8003009d020604080eb155a051c325965f155102060408567000603ea040c1470032000c55781d9027e46bca2c88b11552197c08c81a918710186a0b8aa8809f2aec325846d11ce1e0caf48aa8806700cca27858f030201842c98033014a043404b8081014e05fc00183bb02fa013c09240a781be0412040c379082d01862c980610b260b2c00785b30102167a019c0192f8a164c01996c9096500ce0198047014e167c25d8578814f164c06b40a5a89e0182042d7290b35020616584cd16da01e61d580052f1901d614b859a80e7057cc17405d8b1a02b202ccfeb12be008202ac045003206447d18f6f2a3606c47c7404984aa046c02e80e701ca012409083b70162001201cc08101c635ea016c02d010615a43a7854300aa00e401680730195015601c802d006600fea27801c807301d4016800500aa164c20280c4805b15a401980630e9e0b2c01685930766039c01c402d82fe00dc016858f006e00fc7f1402d8b3600b402c83771af501d600c85690e9e1c34165807900ea05fc01b80170502033a03cc591014d01d602a82cb0ad61c3400c85690e9e005c17a828129e202a2039c56b00aa018c066923f00e601c4081406daaba041a01ac0bd0069015e036800e802b0054bc08159305e546ca2683bb004600ac08a811704be0484002838104321c5c05a403f82aa039c1d94035a44e0322004c13716f900161c8800500123b4cc17815f13c50026002978103b260e418582cb0b26042402b9012800b00141c8801d000609641c892a70ea2059416583bb063e15d2002c01907220074007800304b24a9c1cd830d061661343a8835d04d20eec055800505be0bbc34492ad0586083c1f0899f010a025c39e8b6d0926043408980b3071e2aec37b89e3014a0f141f3881b09da5d6401a8efd0011001612c83910ea2001414c829a800b6134097930500320e4400e800f0616001401f899100ea2b7a002d84d025e4c141c8801d000a0964953800307760064186830b0cfa4a2c0a88079017226443468f3b0b1e0c0203cc391003a000c12c984d0ea215cc09b8079053504be1c88019061a613400b8751033200044cd82992f8a2db409b9289155d04b6ace8220824b15d40238578824746bc88a81ad241d03fe7f188c3086a03fa090d93f16e1000e3428002814f029c5b8411d83122dc208dc19b16e1044608d8b70821f04945b8406f80de2dc2034c06916e1022e0458b70821319c45b840e181c22dc2083c42316e103460688b70808301045b8401f803e2dc200ec01d16e102ee05d8b70820b05145b8405b80b62dc2050c0a116e1040e2068b7081f71a140c5400b80162dc207cc68507a503de1738b70801b00345b8402380462dc2079c76316e103960728b7081cf1e545b840df8ba62dc206dc5c116e103662208b70807b00f45b840d392ba2dc2064c3a316e103161368b7081731a14a6940b18b722dc2057cd4516e1028e2ec8b70813b0c6c5b8409b86062dc204cd73316e10256aff8b70812729645b84091914e2dc2043c1fb16e101ee8d28b7080ef181c5b8406b8cee2dc2033c67516e1018e3398b7080bb0bcc5b8405989962dc202bc6850c3900fe34286128077130c5b8402d89a62dc2010c6a516e1000e01080c9007600b4001803f16e1000e2b583b1000500fe542803f003100b6016803300420174003809c807f302c60489a9180100ee0648021029e000c33f834f00420064604800300422a145e3952511aa4c3422187228007008454280830ea22dc401d803f003205bc02b887710ea21ec42288610fa6302c60180330cc210ec00b82f507362fc426f805900f6301c14080d3025e54840dc847d012a07041f68c0d00065f84bfc899280b300840238a8480af008454280e70886307c0238c1c807f0084604403b804230245b8802101e6300a016d429302a00845e3814f01b2003a010c021007615ac1508b71074e034c0418751005a31142b4856b19ee00640978b71025a192c55383a700ba0e6c67c844302de21d443d83430fa6005c03b81b9062a1cdc39d81c1032e091c1ac81370596264c0498066805b008402e8019007615ac1508b71074e034c2b4839b010602e4165877b00b200b402b8407007d015e00c8aab1a3605bc0738057090221ea02cc0b916e20e9c2b4805d07360a8410d805918923484106902e80b32dc41d3803f08ba2acc0488d2e807f2dc41d38a890122312a01dc05905422dc400c803b05fe00fc0ae800505c6075c5e580db01ed00fe00c8b710ada018c15082ff16e2192c209800520da129c01f884108fd00ee01d984c80c7021c0968db30145016601d82a100b261343a0405980760a84c26810480770084041801700ba1d44172877b029900c606e899a80432dc402c808305ea00c401d807b05421b4404c80af0042006400282e30e820d7c5e54059861a00c401d8b7105420e44185984d01564c1437080190ae219fc1a780592a7654d4c01927327ba61ac77f405996e2020c186839101561b841858447021202c40808c76806300ec150808305ea00c408194f1309900c601d87510106005c14080190ad62dc403d82a101a60164002806300621b7c03582b10172041c805406b96e20c341508cf720da31141c880ab025e1b840ff40598ad62dc403d80d329fe612409e800301364c9201dc5690542) (q (ReplayFast.packedGroup 5 0xc131825f061a518447f8099020e4012022c6450c76190c001804300da000ca3080a08087000c03d806f0b22013a018c6450c86000c021803100a6001404e8217005a0112029c0530c76000c022805701ea01ea02bc00f00ae05541b8825f00c2014c31d800300f501867f582fc80af014c02b8043001e0204492977300a5015e077942680a7014c31d86430006015c02fc5170115015e00780030176230a029c043006219143218003000a027410b802d0079010e021804580060442021c003005a010ca1b8003005a121c322863b0c86003c1da805f04c20adc0708134808719143218003000a014a018c00f00ae001c31d800f00060b2c70b80c12f0201ec07a82850f360552007c00f059600c2020c003024a026c0804031827e003a017c0d90201003e00796c900320764067400fad92003c009c047000600b400c80cf00ee01142c9802101a6049407992910081003eb64801900e6033a001c00f00260b2c00c8065030200bc0018137006216c4c658299025900c60078013000604dcb9480648007000cbf4806480070194001800f006201e400c8047260a027a018c0ef251e00c4044985f018605b411e400380ca05fc007983905961644032801300064b7c0218061015901e6007859100ca0604165801301d20a64b7e975f30724b7c23883e30159019600780398596006401c80472a360192030c475008704c4092403186de3ba44f14013801e164c00c800f01aa00cc01c400f83b20374007801316d9003e00780070062003c2d897f300f100c67f18013800e003e09f8019001e076401c400f801e004c018876b03b250f406e81810032632c14c80b6806300bc0ec8d432a9a03748d7402f800605fa009c00f02fe0dbca14800f06425ca40bf9799016a1c3c38896c906de047c1c2802f16ba07640098122805f000c01788fb024e04ac0b580f911ce1f1c0ab819c805f05ac46f87cb02520672007c02f001e00c400196bb00c100c6007802f012e00bc0ec8042801f00bc05296c9001e076400c8043014e43ac8c480a922ce0cec8cd83bb059a00c2054c01918b2054c0fa8c4a814f00640ab81c702e2350c626830b0f560792021c01912de0edcbfb8042814b00bc00b870d0e9e06f471a40978e9e1c3418c4081a91203f2017c1d9005d01de02281b280733d7c01c406980520552030c019005254a202fc0fd00a702741da404f82761cfc198807700a6036a01bd3052a15002e0a38aad0016018400587051511002e55d800b006e2a5c0278069155a2adc36f801901d615b45538a2110f64bac9a088df1512520c02f400b9576013c0058aa5155a511c554404f828e) (ReplayFast.packedGroup 4 0x19c24b849900b61afc95180a2802b544c00340138032013400080368023003c00289e3000e058cb83978d00e20064989825c801f05fc003c03903b20044003800f309a04fc7f1818711850046001803d0026021c003800f0022613410b83b5027e385a009c003010e001c007806b01ee03fc0734011800e006c007800300c6031401780fe800f00640128155005200940aa801b02d2004c003800f000600b401182cb118600540084013800e009400d8003008605540b480170ea202bc03f807101e20d840188241002500c601880248087000ca8e800d03b1001e012801b008605540b48045001e050c00340118032003c02a80ed0022012a003c0070049010e021800f2575010e00180ba804b006ca48800f004a1f8c0ec80fd0085009600d8003009e5d2404680d1004a5134b838019292203f4087896f1641013e0078790808b1d4400180ef015e01fa021c2cb124900c60348018803700c431d86430006017c00d800f17c100c600d863b001e000c018828d050a230c070813e8063000c322863b003600c4321800f0fc60a1c14580bf06b2047200dc031001e191431d8643008a010c02780532aba006c19740538006034c083951f0305013e00186450c76190c144828501a6041ca8f810b06610116322863b0c86010c02281550c76))) (q (ReplayFast.packedGroup 3 0x4e009800303b200b404985788027011c0ec4011aed6000c0ec9781003e515a004c15f2bb207641658019000e01447d94001801e000c003803f00220024001803d000e00642b997f90002009c047825c8023001c001801d06ea060402080098596001c0048033010900260038003001e1d44004800d004600649828011009a0974b68804907750046003800300461d4414c8f2d06e600cc09b80590a7e1504a788c8900ea0082004c00f000e000c00280112a6a5e34796816306ea004c9d3808f018e00ec03e9759001100460078011000e00144f1837502c6058400b87510006004c0198047002a00ac17281250e32) (q (ReplayFast.packedGroup 2 0x1c001801d06de0242002c00f000e00141b780112fd2278a002c1d9001e001c0048011001a00144f183750fba000c18680590662004c07a8061002e000c035800f000a1d441898209012a4bcc0a0803505b9003600980f50fba0024003800f0ea2000c006982f2f0260e4ba581670f36041406d83c300b9) (ReplayFast.packedGroup 0 0xb000a00040078083000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35801 : (runProg 6 (evenMask 217) (s35801,get4 s35801 0) p35801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h118 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z6908,(R u1 Z4 1)⟩,⟨(R u90 Z899 90),Z4548,(R (R Z7762 u64 64) u128 128),(R u90 Z899 90)⟩,⟨Z1814,(R (R Z5235 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2699,Z5962,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z176 1),Z3759,Z7072,(R u1 Z176 1)⟩,⟨Z1102,(R Z4763 u78 78),Z1102,Z1102⟩,⟨(R Z2003 u47 47),(R (R Z5486 u91 91) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),Z6260,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7253 u46 46),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),(R Z4887 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,(R (R Z5604 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z6514,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4332 u91 91) u106 106),(R (R Z7433 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1498,(R Z5010 u79 79),Z1498,Z1498⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5713 u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z6937,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4599,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5262,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6030,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3799,(R (R Z7127 u64 64) u128 128),Z249⟩,⟨Z1129,(R Z4822 u78 78),Z1129,Z1129⟩,⟨Z2032,(R (R Z5517 u32 32) u96 96),Z2032,Z2032⟩,⟨(R Z2908 u118 118),Z6318,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4044 u78 78),Z7299,(R Z461 u26 26)⟩,⟨(R u90 Z1326 90),(R Z4920 u79 79),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2239,(R (R Z5620 u32 32) u96 96),Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z6578,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4410,Z7469,(R Z677 u46 46)⟩,⟨Z1566,(R (R Z5032 u79 79) u109 109),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5764 u106 106) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,Z6774,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R (R Z7000 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4674,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5429 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6118,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z310,Z3841,(R (R Z7172 u64 64) u128 128),Z310⟩,⟨Z1163,(R Z4842 u78 78),Z1163,Z1163⟩,⟨Z2062,(R Z5547 u106 106),Z2062,Z2062⟩,⟨(R u121 Z2932 121),Z6382,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4100 u79 79),(R (R Z7352 u64 64) u128 128),Z546⟩,⟨Z1363,(R (R Z4965 u79 79) u91 91),Z1363,Z1363⟩,⟨Z2287,(R (R Z5636 u32 32) u96 96),Z2287,Z2287⟩,⟨(R Z3104 u128 128),Z6654,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4442 u32 32) u96 96),(R (R Z7577 u64 64) u128 128),Z758⟩,⟨(R u65 Z1689 65),(R Z5054 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),(R Z5784 u106 106),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3430,Z6823,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,Z7048,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R Z5455 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z6198,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,Z7194,(R u4 Z351 4)⟩,⟨Z1183,(R (R Z4864 u78 78) u106 106),Z1183,Z1183⟩,⟨(R u57 Z2086 57),(R (R Z5587 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4170,(R (R Z7387 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1469,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1469,Z1469⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5652 u32 32) u96 96),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3203,(R (R Z6710 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4465 u32 32) u96 96),(R Z7674 u46 46),(R u1 Z814 1)⟩,⟨Z1750,(R (R Z5125 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2668,(R Z5825 u109 109),Z2668,Z2668⟩,⟨Z3493,(R (R Z6877 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R Z6913 u46 46),(R u1 Z11 1)⟩,⟨Z913,(R Z4564 u106 106),(R Z7783 u46 46),Z913⟩,⟨Z1818,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1818,Z1818⟩,⟨Z2704,Z5978,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7077,(R u65 Z206 65)⟩,⟨Z1107,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1107,Z1107⟩,⟨(R u111 Z2008 111),(R Z5500 u91 91),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2871,(R Z6278 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z401 1),(R Z4004 u78 78),(R Z7261 u46 46),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R Z4892 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2215 u47 47),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z654,(R Z4358 u91 91),(R (R Z7443 u64 64) u128 128),Z654⟩,⟨Z1509,(R (R Z5017 u79 79) u106 106),Z1509,Z1509⟩,⟨(R u111 Z2481 111),Z5722,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3339,(R (R Z6747 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z6942 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5277 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z6046,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,Z3806,Z7137,Z264⟩,⟨Z1146,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1146,Z1146⟩,⟨Z2040,(R Z5522 u106 106),Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R Z6334 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4063 u79 79) u91 91),(R Z7303 u46 46),(R u90 Z469 90)⟩,⟨(R u90 Z1331 90),(R (R Z4927 u79 79) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2248,(R (R Z5624 u32 32) u96 96),Z2248,Z2248⟩,⟨Z3086,(R (R Z6600 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z708,(R (R Z4425 u32 32) u96 96),(R (R Z7478 u64 64) u128 128),Z708⟩,⟨Z1570,(R Z5038 u79 79),Z1570,Z1570⟩,⟨Z2560,(R Z5768 u106 106),Z2560,Z2560⟩,⟨Z3386,Z6781,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4683,Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2754 53),Z6134,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3860,Z7178,(R Z329 u79 79)⟩,⟨Z1167,(R Z4850 u78 78),Z1167,Z1167⟩,⟨Z2068,Z5557,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4116 u79 79),(R (R Z7361 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1403,(R (R Z4971 u79 79) u109 109),Z1403,Z1403⟩,⟨(R Z2292 u106 106),(R (R Z5640 u32 32) u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z765,(R (R Z4448 u32 32) u96 96),(R Z7601 u46 46),Z765⟩,⟨(R u65 Z1700 65),Z5064,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z5792 u109 109),Z2635,Z2635⟩,⟨Z3454,(R (R Z6838 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,Z7056,(R u68 Z164 68)⟩,⟨Z1076,(R (R Z4742 u78 78) u79 79),Z1076,Z1076⟩,⟨Z1965,(R Z5463 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z6218 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R Z7198 u46 46),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z4870 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5591 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z6458,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4201 u32 32) u96 96),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1473,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1473,Z1473⟩,⟨(R u111 Z2433 111),(R Z5670 u106 106),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3209 u118 118),Z6722,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u65 Z843 65),Z4472,(R (R Z7687 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R Z5154 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2675,(R Z5835 u109 109),Z2675,Z2675⟩,⟨Z3503,Z6884,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z6923,(R u1 Z15 1)⟩,⟨Z940,(R Z4572 u106 106),(R (R Z7796 u64 64) u128 128),Z940⟩,⟨(R u4 Z1828 4),(R (R Z5244 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,Z5994,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z213 65),Z3780,Z7087,(R u65 Z213 65)⟩,⟨Z1114,(R (R Z4810 u78 78) u91 91),Z1114,Z1114⟩,⟨(R u111 Z2012 111),(R (R Z5509 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2881 u64 64),(R (R Z6292 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4014 u78 78),(R (R Z7282 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4899 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2221 111),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3028 121),Z6546,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z660,(R (R Z4369 u32 32) u96 96),Z7453,Z660⟩,⟨(R u90 Z1531 90),(R (R Z5021 u79 79) u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 Z2487 111),Z5732,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3353,(R (R Z6763 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R (R Z6970 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4630 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z5302,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6078,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,Z3827,(R Z7148 u46 46),Z277⟩,⟨Z1154,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1154,Z1154⟩,⟨Z2052,Z5533,Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z514,(R (R (R Z4071 u32 32) u79 79) u96 96),Z7321,Z514⟩,⟨(R u90 Z1338 90),(R Z4935 u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2264,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2264,Z2264⟩,⟨Z3093,(R (R Z6626 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z716,(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7488 u64 64) u128 128),Z716⟩,⟨Z1594,(R Z5043 u79 79),Z1594,Z1594⟩,⟨Z2585,(R Z5775 u106 106),Z2585,Z2585⟩,⟨Z3417,Z6787,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),Z4702,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1946 u46 46),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6154 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3866,Z7183,Z334⟩,⟨Z1175,(R Z4855 u78 78),Z1175,Z1175⟩,⟨Z2073,(R Z5563 u109 109),Z2073,Z2073⟩,⟨(R u121 Z2940 121),Z6412,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4134,(R Z7366 u46 46),(R u4 Z563 4)⟩,⟨(R Z1418 u26 26),(R Z4978 u79 79),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5644 u32 32) u96 96),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6682,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4453 u32 32) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1720,(R (R Z5115 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2649,Z5802,Z2649,Z2649⟩,⟨Z3465,(R Z6852 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,Z7061,(R u68 Z168 68)⟩,⟨Z1088,(R (R Z4746 u78 78) u79 79),Z1088,Z1088⟩,⟨(R Z1974 u118 118),(R (R Z5472 u91 91) u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2833 117),Z6234,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3922 u32 32) u96 96),Z7220,(R u68 Z372 68)⟩,⟨Z1211,(R Z4874 u78 78),Z1211,Z1211⟩,⟨Z2150,(R (R Z5596 u32 32) u96 96),Z2150,Z2150⟩,⟨(R u121 Z2977 121),Z6474,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z609,Z4246,Z7412,Z609⟩,⟨Z1478,(R Z4996 u79 79),Z1478,Z1478⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5684 u109 109),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4494,(R (R Z7722 u64 64) u128 128),Z864⟩,⟨Z1787,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1787,Z1787⟩,⟨Z2681,Z5859,Z2681,Z2681⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z6928 u46 46),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z4584 u106 106),(R (R Z7832 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z5257,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2716,(R Z6014 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z225,Z3787,(R (R Z7106 u64 64) u128 128),Z225⟩,⟨(R Z1125 u118 118),(R Z4815 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u111 Z2021 111),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2895,Z6306,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z430 65),(R Z4028 u78 78),Z7294,(R u65 Z430 65)⟩,⟨(R u90 Z1316 90),(R Z4912 u79 79),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2228 111),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3050 u91 91),Z6562,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z669,Z4378,Z7459,Z669⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5028 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2495,(R Z5758 u106 106),Z2495,Z2495⟩,⟨Z3372,Z6769,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4644 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5422 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z301,Z3833,(R (R Z7162 u64 64) u128 128),Z301⟩,⟨Z1158,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨Z2057,Z5540,Z2057,Z2057⟩,⟨(R u57 Z2928 57),Z6358,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4084 u79 79) u106 106),Z7334,(R Z541 u79 79)⟩,⟨Z1346,(R (R Z4957 u79 79) u91 91),Z1346,Z1346⟩,⟨Z2274,(R (R Z5632 u32 32) u96 96),Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R Z6638 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7535 u46 46),(R Z728 u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5048 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2607 u118 118),(R Z5780 u106 106),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3424,Z6797,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3712,(R (R Z7036 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2763 53),Z6174,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,Z7190,(R u4 Z341 4)⟩,⟨Z1179,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1179,Z1179⟩,⟨Z2080,Z5575,Z2080,Z2080⟩,⟨(R u121 Z2944 121),Z6422,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4142,(R Z7379 u46 46),(R u68 Z577 68)⟩,⟨(R u90 Z1436 90),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2388,(R (R Z5648 u32 32) u96 96),Z2388,Z2388⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6694 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4458 u32 32) u96 96),(R Z7656 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1734,Z1734⟩,⟨Z2662,(R Z5817 u109 109),Z2662,Z2662⟩,⟨Z3471,(R Z6865 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3739,Z7066,(R u68 Z172 68)⟩,⟨Z1098,(R (R Z4750 u78 78) u79 79),Z1098,Z1098⟩,⟨Z1978,(R Z5479 u91 91),Z1978,Z1978⟩,⟨(R u117 Z2843 117),Z6246,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3976 u78 78) u79 79),(R Z7234 u46 46),(R u68 Z379 68)⟩,⟨Z1221,(R (R Z4880 u78 78) u109 109),Z1221,Z1221⟩,⟨(R Z2159 u46 46),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z6492 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z621,(R (R (R Z4320 u32 32) u91 91) u96 96),Z7426,Z621⟩,⟨Z1487,(R (R Z5002 u79 79) u106 106),Z1487,Z1487⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z5695,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨(R u111 Z3256 111),Z6736,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z888 u26 26),Z4512,(R (R Z7740 u64 64) u128 128),(R Z888 u26 26)⟩,⟨Z1796,(R Z5218 u91 91),Z1796,Z1796⟩,⟨Z2693,Z5866,Z2693,Z2693⟩,⟨Z3543,Z6901,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z6909,(R u1 Z6 1)⟩,⟨(R u90 Z901 90),Z4552,(R Z7764 u46 46),(R u90 Z901 90)⟩,⟨Z1815,(R (R Z5236 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2700,Z5966,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z180 1),Z3760,Z7073,(R u1 Z180 1)⟩,⟨Z1103,(R Z4764 u78 78),Z1103,Z1103⟩,⟨Z2004,(R (R Z5487 u91 91) u109 109),Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z6266,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7256 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1233 u96 96),(R Z4889 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2210 u47 47),(R (R Z5605 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),(R Z6518 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4338 u91 91) u109 109),Z7435,(R (R Z650 u78 78) u109 109)⟩,⟨Z1499,(R (R Z5012 u79 79) u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5714 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z6743,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z6938,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4604,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5267,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6034,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3800,Z7128,Z250⟩,⟨Z1134,(R Z4823 u78 78),Z1134,Z1134⟩,⟨Z2033,(R (R Z5518 u32 32) u96 96),Z2033,Z2033⟩,⟨(R (R Z2909 u118 118) u128 128),Z6322,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨Z462,(R Z4048 u78 78),Z7300,Z462⟩,⟨(R u90 Z1328 90),(R (R Z4922 u79 79) u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2242,(R (R Z5621 u32 32) u96 96),Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z6582,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4414,(R (R Z7473 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1567,(R (R Z5033 u79 79) u109 109),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5765 u106 106) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R Z6775 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,Z7004,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4676,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6122,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z317,Z3854,Z7173,Z317⟩,⟨Z1164,(R Z4843 u78 78),Z1164,Z1164⟩,⟨Z2064,(R Z5548 u106 106),Z2064,Z2064⟩,⟨(R u121 Z2933 121),(R Z6386 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u79 79),Z7353,(R u4 Z548 4)⟩,⟨Z1364,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1364,Z1364⟩,⟨(R Z2289 u106 106),(R (R Z5637 u32 32) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,(R Z6658 u46 46),Z3105,Z3105⟩⟩,⟨⟨Z759,(R (R Z4444 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),Z759⟩,⟨(R u65 Z1692 65),(R Z5055 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z5786 u106 106),Z2613,Z2613⟩,⟨Z3441,(R Z6825 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,(R Z7049 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4739 u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R (R Z5456 u91 91) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2810 53),Z6206,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,Z7195,(R u4 Z352 4)⟩,⟨Z1186,(R (R Z4865 u78 78) u106 106),Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4182,(R Z7388 u46 46),(R u68 Z587 68)⟩,⟨Z1470,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5657,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z6712 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4466 u32 32) u96 96),(R (R Z7677 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),(R (R Z5126 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2670,(R Z5826 u109 109),Z2670,Z2670⟩,⟨Z3495,(R Z6879 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R (R Z6916 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z917,(R Z4566 u106 106),(R Z7787 u46 46),Z917⟩,⟨(R u4 Z1822 4),(R (R Z5240 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z5982,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R Z7078 u46 46),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z4802 u78 78) u91 91),Z1108,Z1108⟩,⟨Z2009,(R Z5501 u91 91),Z2009,Z2009⟩,⟨Z2875,(R Z6280 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z415 65),(R Z4006 u78 78),(R (R Z7264 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1256 u26 26),(R Z4894 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u111 Z2216 111),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3015 57),Z6538,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z655,(R Z4359 u91 91),Z7444,Z655⟩,⟨Z1510,(R (R Z5018 u79 79) u106 106),Z1510,Z1510⟩,⟨(R u111 Z2482 111),(R Z5728 u109 109),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3341,Z6751,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z6945 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4620,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5281,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z6050,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z270,Z3809,(R Z7141 u46 46),Z270⟩,⟨Z1150,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1150,Z1150⟩,⟨Z2044,(R Z5524 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z6336 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4066 u79 79),(R (R Z7306 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u90 Z1335 90),(R Z4931 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2253,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2253,Z2253⟩,⟨Z3087,Z6602,Z3087,Z3087⟩⟩,⟨⟨Z710,(R (R Z4426 u32 32) u96 96),(R (R Z7482 u64 64) u128 128),Z710⟩,⟨Z1571,(R Z5040 u79 79),Z1571,Z1571⟩,⟨Z2576,(R Z5770 u106 106),Z2576,Z2576⟩,⟨Z3390,Z6783,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7018 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z4690,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6142,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,Z3861,Z7179,Z330⟩,⟨Z1169,(R (R Z4851 u78 78) u109 109),Z1169,Z1169⟩,⟨Z2070,(R Z5559 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2937 121),Z6402,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4120 u79 79),Z7362,(R u4 Z557 4)⟩,⟨Z1404,(R Z4972 u79 79),Z1404,Z1404⟩,⟨Z2293,(R (R Z5641 u32 32) u96 96),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6671 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z767,(R (R Z4449 u32 32) u96 96),(R (R Z7604 u64 64) u128 128),Z767⟩,⟨(R u65 Z1703 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z5793 u109 109),Z2639,Z2639⟩,⟨Z3456,(R Z6844 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3727,Z7057,(R u68 Z165 68)⟩,⟨Z1077,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1077,Z1077⟩,⟨Z1968,(R (R Z5466 u91 91) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z6226,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R (R Z7201 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z4871 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5593 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2973 121),Z6462,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z599,(R (R Z4202 u32 32) u96 96),(R (R Z7397 u64 64) u128 128),Z599⟩,⟨Z1474,(R Z4991 u79 79),Z1474,Z1474⟩,⟨(R u111 Z2435 111),Z5675,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3211,Z6725,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4474 u106 106),(R (R Z7696 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R Z5167 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2677,Z5838,Z2677,Z2677⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z6924,(R u1 Z16 1)⟩,⟨Z941,(R Z4578 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),Z941⟩,⟨(R u4 Z1831 4),(R (R Z5245 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2713,Z6002,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R Z7091 u46 46),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4811 u78 78) u91 91),Z1116,Z1116⟩,⟨Z2013,(R (R Z5510 u32 32) u96 96),Z2013,Z2013⟩,⟨(R Z2883 u64 64),Z6294,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),(R (R Z7286 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z4906 u79 79) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2222 111),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),Z6550,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z663,(R (R Z4370 u32 32) u96 96),Z7455,Z663⟩,⟨(R u90 Z1533 90),(R Z5025 u79 79),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 Z2489 111),Z5734,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3355,Z6764,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,Z6973,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4632 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,Z5303,Z1865,Z1865⟩,⟨(R u53 Z2736 53),Z6082,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3828,(R Z7154 u46 46),(R Z279 u78 78)⟩,⟨Z1155,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨Z2053,(R Z5534 u109 109),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,(R (R (R Z4072 u32 32) u79 79) u96 96),Z7323,Z515⟩,⟨(R u90 Z1339 90),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2266,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2266,Z2266⟩,⟨Z3094,(R (R Z6628 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z717,(R (R Z4433 u32 32) u96 96),Z7492,Z717⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5044 u79 79),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2600,(R Z5776 u106 106),Z2600,Z2600⟩,⟨Z3418,Z6788,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R Z7027 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4704,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6162,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R Z7184 u46 46),(R u4 Z335 4)⟩,⟨Z1176,(R Z4856 u78 78),Z1176,Z1176⟩,⟨Z2076,(R Z5564 u109 109),Z2076,Z2076⟩,⟨(R u121 Z2941 121),Z6414,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4137 u32 32) u96 96),(R (R Z7369 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5645 u32 32) u96 96),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3158,(R (R Z6685 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4454 u32 32) u96 96),(R (R Z7632 u64 64) u128 128),(R Z784 u32 32)⟩,⟨Z1724,(R (R Z5116 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2659,Z5808,Z2659,Z2659⟩,⟨Z3467,Z6854,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,Z7062,(R u68 Z169 68)⟩,⟨Z1090,(R (R Z4747 u78 78) u79 79),Z1090,Z1090⟩,⟨(R Z1975 u118 118),(R (R Z5473 u91 91) u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2834 117),Z6238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3973 u78 78) u79 79),(R Z7223 u46 46),(R u68 Z373 68)⟩,⟨Z1212,(R (R Z4876 u78 78) u109 109),Z1212,Z1212⟩,⟨Z2151,(R (R Z5597 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z6478 u46 46),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z614,Z4250,Z7414,Z614⟩,⟨Z1479,(R Z4998 u79 79),Z1479,Z1479⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R Z5685 u109 109),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6732,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z877,Z4496,(R (R Z7726 u64 64) u128 128),Z877⟩,⟨Z1788,(R Z5210 u91 91),Z1788,Z1788⟩,⟨Z2690,Z5860,Z2690,Z2690⟩,⟨Z3538,Z6896,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R (R Z6931 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z4586 u106 106),(R (R Z7836 u64 64) u128 128),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5258 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2717,Z6022,Z2717,Z2717⟩⟩,⟨⟨Z228,Z3789,(R Z7114 u46 46),Z228⟩,⟨(R Z1126 u118 118),(R Z4817 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2023 111),(R (R Z5514 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2904,Z6310,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),(R Z4032 u78 78),Z7295,(R u65 Z431 65)⟩,⟨(R u90 Z1319 90),(R Z4914 u79 79),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u111 Z2232 111),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3052,Z6564,Z3052,Z3052⟩⟩,⟨⟨(R Z674 u46 46),(R Z4382 u106 106),(R (R Z7460 u64 64) u128 128),(R Z674 u46 46)⟩,⟨Z1553,(R (R Z5029 u79 79) u109 109),Z1553,Z1553⟩,⟨(R Z2506 u128 128),(R Z5759 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4648 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R (R Z5423 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z302,Z3835,(R (R Z7166 u64 64) u128 128),Z302⟩,⟨Z1160,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨Z2058,(R Z5542 u106 106),Z2058,Z2058⟩,⟨(R u57 Z2929 57),Z6362,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4092 u79 79) u109 109),(R Z7339 u46 46),(R Z543 u91 91)⟩,⟨Z1347,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1347,Z1347⟩,⟨Z2276,(R (R Z5633 u32 32) u96 96),Z2276,Z2276⟩,⟨(R Z3101 u128 128),Z6646,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4439 u32 32) u96 96) u109 109),(R (R Z7556 u64 64) u128 128),(R Z729 u47 47)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5050 u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R Z2608 u118 118),(R Z5781 u106 106),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3425,(R (R Z6805 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,Z7037,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R (R Z4734 u78 78) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R Z5451 u91 91),Z1952,Z1952⟩,⟨Z2806,Z6182,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),Z3876,Z7191,(R u4 Z345 4)⟩,⟨Z1180,(R (R Z4861 u78 78) u106 106),Z1180,Z1180⟩,⟨Z2081,Z5576,Z2081,Z2081⟩,⟨(R u121 Z2945 121),Z6426,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4146,(R (R Z7382 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5649 u32 32) u96 96),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4461 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1735,(R (R Z5120 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2665,(R Z5821 u109 109),Z2665,Z2665⟩,⟨Z3472,(R (R Z6868 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3741,(R (R Z7067 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1099,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1099,Z1099⟩,⟨Z1984,(R (R Z5483 u91 91) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6250,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,(R (R Z3990 u78 78) u91 91),(R (R Z7237 u64 64) u128 128),Z384⟩,⟨Z1224,(R Z4883 u78 78),Z1224,Z1224⟩,⟨(R Z2161 u46 46),(R (R Z5601 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3001 57),Z6494,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4324 u91 91),Z7427,(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,(R (R Z5004 u79 79) u109 109),Z1495,Z1495⟩,⟨Z2454,Z5699,Z2454,Z2454⟩,⟨(R u111 Z3257 111),Z6737,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z890 u26 26),(R Z4516 u106 106),(R (R Z7747 u64 64) u128 128),(R Z890 u26 26)⟩,⟨Z1802,(R Z5219 u91 91),Z1802,Z1802⟩,⟨Z2694,Z5867,Z2694,Z2694⟩,⟨Z3546,Z6902,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,Z6910,(R u1 Z8 1)⟩,⟨Z903,(R (R Z4558 u106 106) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),Z903⟩,⟨Z1816,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨Z2701,Z5970,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z186 1),Z3761,Z7074,(R u1 Z186 1)⟩,⟨Z1104,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u111 Z2005 111),(R Z5496 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2859,Z6270,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7259,(R u1 Z396 1)⟩,⟨(R Z1234 u96 96),(R Z4890 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2212 u47 47),(R (R Z5606 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3012 57),Z6526,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4340 u91 91) u109 109),Z7437,(R (R Z651 u79 79) u109 109)⟩,⟨Z1500,(R (R (R Z5013 u79 79) u106 106) u109 109),Z1500,Z1500⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5715 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3333,(R Z6744 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z6940,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4608,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5273 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z6038,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3801,(R Z7133 u46 46),Z251⟩,⟨Z1135,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1135,Z1135⟩,⟨Z2036,(R (R Z5519 u32 32) u96 96),Z2036,Z2036⟩,⟨(R (R Z2911 u118 118) u128 128),Z6326,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4052 u79 79),Z7301,(R Z464 u26 26)⟩,⟨(R u90 Z1329 90),(R Z4923 u79 79),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2243,(R (R Z5622 u32 32) u96 96),Z2243,Z2243⟩,⟨Z3076,Z6594,Z3076,Z3076⟩⟩,⟨⟨Z706,(R (R Z4421 u32 32) u96 96),Z7474,Z706⟩,⟨Z1568,(R (R Z5035 u79 79) u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5766 u106 106) u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z6777,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R Z7005 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4679,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z3858,Z7175,Z323⟩,⟨Z1165,(R Z4845 u78 78),Z1165,Z1165⟩,⟨Z2066,(R Z5551 u109 109),Z2066,Z2066⟩,⟨(R u121 Z2934 121),Z6394,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4113 u79 79),Z7357,(R u4 Z551 4)⟩,⟨Z1367,(R (R Z4969 u79 79) u106 106),Z1367,Z1367⟩,⟨(R Z2290 u106 106),(R (R Z5638 u32 32) u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6666,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z760,(R (R Z4445 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),Z760⟩,⟨(R u65 Z1694 65),(R Z5056 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z5787 u106 106),Z2623,Z2623⟩,⟨Z3451,(R (R Z6828 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3722,(R (R Z7052 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4740 u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5461 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6210,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,Z7196,(R u4 Z353 4)⟩,⟨Z1189,(R (R Z4868 u78 78) u109 109),Z1189,Z1189⟩,⟨(R u57 Z2095 57),(R (R Z5589 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z6450,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4186,(R (R Z7391 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1471,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1471,Z1471⟩,⟨(R (R Z2400 u78 78) u106 106),Z5661,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6716,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4467 u32 32) u96 96),(R (R Z7681 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1761,(R Z5128 u106 106),Z1761,Z1761⟩,⟨Z2671,(R Z5828 u109 109),Z2671,Z2671⟩,⟨Z3498,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,Z6917,(R u1 Z13 1)⟩,⟨Z935,(R Z4567 u106 106),(R (R Z7790 u64 64) u128 128),Z935⟩,⟨(R u4 Z1825 4),(R (R Z5242 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,Z5986,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R (R Z7081 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1110,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1110,Z1110⟩,⟨Z2010,(R Z5504 u91 91),Z2010,Z2010⟩,⟨Z2878,Z6286,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4008 u78 78),(R (R Z7271 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4895 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2219,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2219,Z2219⟩,⟨(R u121 Z3026 121),Z6542,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z657,(R Z4366 u91 91),(R Z7449 u46 46),Z657⟩,⟨Z1520,(R (R Z5019 u79 79) u106 106),Z1520,Z1520⟩,⟨(R u111 Z2484 111),(R Z5729 u109 109),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z6958 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4624 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z5288 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6054,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3823,Z7143,(R Z275 u78 78)⟩,⟨Z1151,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1151,Z1151⟩,⟨Z2047,Z5530,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z6342,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R (R (R Z4069 u32 32) u79 79) u96 96),Z7311,Z493⟩,⟨(R u90 Z1336 90),(R Z4933 u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2254,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2254,Z2254⟩,⟨Z3088,Z6606,Z3088,Z3088⟩⟩,⟨⟨Z711,(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7484 u46 46),Z711⟩,⟨Z1572,(R Z5041 u79 79),Z1572,Z1572⟩,⟨Z2581,(R Z5773 u106 106),Z2581,Z2581⟩,⟨Z3413,Z6784,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R (R Z7021 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z4692,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6146,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3862,Z7180,(R Z332 u79 79)⟩,⟨Z1172,(R Z4852 u78 78),Z1172,Z1172⟩,⟨Z2071,(R Z5560 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2938 121),Z6406,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4122,Z7364,(R u4 Z560 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4975 u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2294 u106 106),(R (R Z5642 u32 32) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4450 u32 32) u96 96),(R (R Z7622 u64 64) u128 128),(R Z779 u32 32)⟩,⟨Z1706,(R (R Z5102 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2645,(R Z5795 u109 109),Z2645,Z2645⟩,⟨Z3458,(R (R Z6847 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3729,Z7058,(R u68 Z166 68)⟩,⟨Z1082,(R (R Z4744 u78 78) u79 79),Z1082,Z1082⟩,⟨(R Z1971 u118 118),(R (R Z5469 u91 91) u106 106),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2821 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,Z7216,(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z4872 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2138,(R (R Z5594 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2974 121),Z6466,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,(R (R Z4204 u32 32) u96 96),Z7402,Z602⟩,⟨Z1475,(R (R Z4992 u79 79) u106 106),Z1475,Z1475⟩,⟨(R u111 Z2444 111),(R Z5680 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6726,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4484 u109 109),(R Z7701 u46 46),(R u65 Z851 65)⟩,⟨Z1765,(R Z5168 u109 109),Z1765,Z1765⟩,⟨Z2678,Z5843,Z2678,Z2678⟩,⟨Z3527,Z6886,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z6926,(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R Z4579 u106 106),(R (R Z7822 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5246 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2714,Z6006,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z218 65),Z3784,Z7096,(R u65 Z218 65)⟩,⟨Z1119,(R (R Z4812 u78 78) u91 91),Z1119,Z1119⟩,⟨(R u111 Z2014 111),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2891,Z6298,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4020 u78 78) u109 109),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z4907 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z6554 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z664,(R (R Z4372 u32 32) u96 96),Z7456,Z664⟩,⟨Z1535,(R Z5026 u79 79),Z1535,Z1535⟩,⟨Z2491,(R (R Z5753 u106 106) u109 109),Z2491,Z2491⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z6976,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4638 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6086 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3829,(R (R Z7157 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1156,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨Z2055,Z5538,Z2055,Z2055⟩,⟨(R u57 Z2926 57),Z6350,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,(R Z4076 u79 79),(R Z7328 u46 46),Z517⟩,⟨(R u90 Z1340 90),(R (R Z4955 u79 79) u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2267,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2267,Z2267⟩,⟨Z3098,Z6630,Z3098,Z3098⟩⟩,⟨⟨Z719,(R (R Z4434 u32 32) u96 96),(R (R Z7511 u64 64) u128 128),Z719⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5045 u79 79),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2601,(R Z5778 u106 106),Z2601,Z2601⟩,⟨Z3420,(R Z6789 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,(R (R Z7030 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),Z4708,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,(R (R Z7187 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1177,(R Z4857 u78 78),Z1177,Z1177⟩,⟨Z2077,(R Z5565 u109 109),Z2077,Z2077⟩,⟨(R u121 Z2942 121),Z6416,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4138 u32 32) u96 96),(R Z7373 u46 46),(R u4 Z566 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z4980 u32 32) u79 79) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2320 u46 46),(R (R Z5646 u32 32) u96 96),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6686 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4456 u32 32) u96 96),(R (R Z7642 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1726,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2660,Z5812,Z2660,Z2660⟩,⟨Z3469,(R (R Z6855 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,Z7063,(R u68 Z170 68)⟩,⟨Z1093,(R (R Z4748 u78 78) u79 79),Z1093,Z1093⟩,⟨(R Z1976 u118 118),(R Z5477 u91 91),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2835 117),Z6242,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3974 u78 78) u79 79),(R (R Z7226 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1215,(R (R Z4877 u78 78) u109 109),Z1215,Z1215⟩,⟨(R Z2157 u46 46),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6486,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z615,Z4252,(R (R Z7422 u64 64) u128 128),Z615⟩,⟨Z1481,(R Z4999 u79 79),Z1481,Z1481⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z5687,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨(R Z3237 u47 47),Z6733,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z885 u26 26),Z4506,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z885 u26 26)⟩,⟨Z1789,(R Z5211 u91 91),Z1789,Z1789⟩,⟨Z2691,Z5861,Z2691,Z2691⟩,⟨Z3539,(R Z6897 u46 46),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z6934,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z4588 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z5259,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2718,(R (R Z6026 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z243,Z3791,(R (R Z7117 u64 64) u128 128),Z243⟩,⟨(R Z1127 u118 118),(R (R Z4818 u78 78) u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2026,(R (R Z5515 u32 32) u96 96),Z2026,Z2026⟩,⟨(R (R Z2906 u118 118) u128 128),Z6314,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z436,(R Z4039 u78 78),Z7297,Z436⟩,⟨(R u90 Z1320 90),(R Z4917 u79 79),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u111 Z2233 111),(R (R Z5618 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3072,(R (R Z6566 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z675 u46 46),(R Z4390 u109 109),(R (R Z7467 u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1564,(R (R Z5030 u79 79) u109 109),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5760 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z6772,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,Z6992,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z4652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),(R Z5427 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),Z6106,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,Z3837,(R Z7168 u46 46),Z303⟩,⟨Z1161,(R Z4838 u78 78),Z1161,Z1161⟩,⟨Z2059,(R (R Z5543 u106 106) u109 109),Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z6374,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4095 u79 79),(R (R Z7342 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1349,(R (R Z4963 u79 79) u91 91),Z1349,Z1349⟩,⟨Z2278,(R (R Z5634 u32 32) u96 96),Z2278,Z2278⟩,⟨Z3102,(R (R Z6650 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z7560 u64 64) u128 128),(R Z730 u47 47)⟩,⟨Z1659,(R Z5052 u79 79),Z1659,Z1659⟩,⟨(R Z2609 u118 118),(R Z5782 u106 106),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3427,Z6809,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3716,Z7038,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5452 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z6186,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,Z7192,(R u4 Z346 4)⟩,⟨Z1181,(R (R Z4862 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2082,Z5582,Z2082,Z2082⟩,⟨Z2946,Z6430,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4150 u106 106),Z7383,(R u68 Z581 68)⟩,⟨Z1447,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5650 u32 32) u96 96),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3183 u46 46),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4462 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨Z1736,(R (R Z5121 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2666,(R Z5823 u109 109),Z2666,Z2666⟩,⟨Z3488,(R Z6870 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3756,Z7070,(R u68 Z174 68)⟩,⟨Z1100,(R (R Z4758 u78 78) u106 106),Z1100,Z1100⟩,⟨(R Z1998 u47 47),(R (R Z5484 u91 91) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),Z6254,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R (R Z3992 u78 78) u91 91),(R (R Z7247 u64 64) u128 128),Z387⟩,⟨(R Z1229 u96 96),(R Z4884 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2162 u46 46),(R (R Z5602 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3002 57),Z6506,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4328 u91 91),Z7428,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1496,(R Z5005 u79 79),Z1496,Z1496⟩,⟨Z2472,Z5700,Z2472,Z2472⟩,⟨(R Z3259 u128 128),Z6738,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u90 Z895 90),Z4520,(R (R Z7753 u64 64) u128 128),(R u90 Z895 90)⟩,⟨Z1808,(R (R Z5222 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2697,Z5954,Z2697,Z2697⟩,⟨Z3547,Z6904,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z6912,(R u1 Z9 1)⟩,⟨(R u90 Z908 90),(R (R Z4560 u106 106) u109 109),(R (R Z7768 u64 64) u128 128),(R u90 Z908 90)⟩,⟨Z1817,(R (R Z5238 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2703,Z5974,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z202 65),Z3762,Z7076,(R u65 Z202 65)⟩,⟨Z1105,(R (R Z4799 u78 78) u91 91),Z1105,Z1105⟩,⟨Z2007,(R Z5498 u91 91),Z2007,Z2007⟩,⟨Z2869,Z6274,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7260,(R u1 Z398 1)⟩,⟨Z1235,(R Z4891 u78 78),Z1235,Z1235⟩,⟨Z2213,(R (R Z5607 u32 32) u96 96),Z2213,Z2213⟩,⟨(R u57 Z3013 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z653,(R Z4346 u91 91),Z7438,Z653⟩,⟨Z1508,(R (R Z5014 u79 79) u106 106),Z1508,Z1508⟩,⟨(R (R Z2480 u46 46) u64 64),Z5720,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3337,Z6746,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z6941,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4609,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5276 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),Z6042,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3803,(R (R Z7136 u64 64) u128 128),Z254⟩,⟨Z1137,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1137,Z1137⟩,⟨Z2038,(R (R Z5520 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u57 Z2914 57),Z6330,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4061 u79 79) u91 91),Z7302,(R Z466 u26 26)⟩,⟨(R u90 Z1330 90),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2245,(R (R Z5623 u32 32) u96 96),Z2245,Z2245⟩,⟨(R Z3078 u64 64),(R (R Z6598 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z707,(R (R Z4422 u32 32) u96 96),(R Z7475 u46 46),Z707⟩,⟨Z1569,(R Z5036 u79 79),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5767 u106 106) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R (R Z6778 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z4680,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6130,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R Z328 u79 79),Z3859,Z7176,(R Z328 u79 79)⟩,⟨Z1166,(R (R Z4849 u78 78) u106 106),Z1166,Z1166⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u121 Z2935 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4115 u79 79),(R Z7358 u46 46),(R u4 Z554 4)⟩,⟨Z1394,(R Z4970 u79 79),Z1394,Z1394⟩,⟨(R Z2291 u106 106),(R (R Z5639 u32 32) u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z762,(R (R Z4446 u32 32) u96 96),Z7597,Z762⟩,⟨(R u65 Z1698 65),(R (R Z5060 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z5791 u109 109),Z2634,Z2634⟩,⟨Z3452,Z6830,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3725,Z7053,(R u68 Z163 68)⟩,⟨Z1070,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1070,Z1070⟩,⟨Z1963,(R Z5462 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6214,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,Z7197,(R u68 Z361 68)⟩,⟨Z1195,(R Z4869 u78 78),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),Z6454,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4196 u91 91),(R Z7393 u46 46),(R u68 Z590 68)⟩,⟨Z1472,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1472,Z1472⟩,⟨(R u111 Z2432 111),(R Z5669 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6719,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4468 u32 32) u96 96),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5139,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R Z5829 u109 109),Z2672,Z2672⟩,⟨Z3501,(R (R Z6883 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z6920,(R u1 Z14 1)⟩,⟨Z938,(R Z4570 u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),Z938⟩,⟨(R u4 Z1827 4),(R (R Z5243 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2709,Z5990,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z212 65),Z3778,Z7086,(R u65 Z212 65)⟩,⟨Z1113,(R (R Z4809 u78 78) u91 91),Z1113,Z1113⟩,⟨(R u111 Z2011 111),(R Z5506 u91 91),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2880 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4012 u78 78) u106 106),(R (R Z7277 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4898 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2220 111),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3027 121),Z6544,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z658,(R Z4368 u91 91),(R (R Z7452 u64 64) u128 128),Z658⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5020 u79 79) u106 106),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u111 Z2485 111),(R Z5730 u109 109),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3352,(R Z6760 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z6967 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4628 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z5294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6074,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3826,(R (R Z7144 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1153,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1153,Z1153⟩,⟨Z2050,(R Z5532 u106 106),Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R (R Z6345 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z512,(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7319 u64 64) u128 128),Z512⟩,⟨(R u90 Z1337 90),(R Z4934 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2256,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2256,Z2256⟩,⟨Z3092,Z6622,Z3092,Z3092⟩⟩,⟨⟨Z713,(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R (R Z7485 u46 46) u64 64) u128 128),Z713⟩,⟨Z1573,(R Z5042 u79 79),Z1573,Z1573⟩,⟨Z2582,(R Z5774 u106 106),Z2582,Z2582⟩,⟨Z3415,Z6785,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3694,(R Z7023 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4696,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z6150,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3863,Z7182,(R Z333 u79 79)⟩,⟨Z1174,(R Z4854 u78 78),Z1174,Z1174⟩,⟨Z2072,(R Z5562 u109 109),Z2072,Z2072⟩,⟨(R u121 Z2939 121),Z6410,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4130 u91 91),Z7365,(R u4 Z561 4)⟩,⟨(R (R Z1417 u26 26) u32 32),(R Z4977 u79 79),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5643 u32 32) u96 96),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z780,(R (R Z4452 u32 32) u96 96),(R (R Z7626 u64 64) u128 128),Z780⟩,⟨Z1712,Z5108,Z1712,Z1712⟩,⟨Z2646,Z5798,Z2646,Z2646⟩,⟨Z3460,Z6848,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,Z7059,(R u68 Z167 68)⟩,⟨Z1087,(R (R Z4745 u78 78) u79 79),Z1087,Z1087⟩,⟨(R Z1973 u118 118),(R (R Z5470 u91 91) u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2822 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,Z7218,(R u68 Z371 68)⟩,⟨Z1209,(R Z4873 u78 78),Z1209,Z1209⟩,⟨Z2140,(R (R Z5595 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6470,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z603,Z4220,(R (R Z7410 u64 64) u128 128),Z603⟩,⟨Z1476,(R Z4995 u79 79),Z1476,Z1476⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z5682 u109 109),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨(R Z3233 u64 64),(R Z6727 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z4490,(R (R Z7704 u64 64) u128 128),Z859⟩,⟨Z1782,Z5176,Z1782,Z1782⟩,⟨Z2680,Z5856,Z2680,Z2680⟩,⟨Z3530,Z6889,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6927,(R u1 Z18 1)⟩,⟨Z966,(R Z4582 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),Z966⟩,⟨(R u4 Z1834 4),Z5247,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,Z6010,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),Z3786,(R Z7103 u46 46),(R u65 Z219 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 Z2018 111),(R (R Z5512 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2892,Z6302,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),(R Z4024 u78 78),(R (R Z7292 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u90 Z1315 90),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u111 Z2226 111),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),(R Z6556 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z666,Z4374,(R Z7457 u46 46),Z666⟩,⟨(R u90 Z1544 90),(R Z5027 u79 79),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2493,(R Z5757 u106 106),Z2493,Z2493⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R Z6978 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4642 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5420 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6094,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3830,(R Z7159 u46 46),Z281⟩,⟨Z1157,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨Z2056,Z5539,Z2056,Z2056⟩,⟨(R u57 Z2927 57),Z6354,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4080 u79 79),(R (R Z7331 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1344,(R (R (R Z4956 u79 79) u91 91) u106 106),Z1344,Z1344⟩,⟨Z2268,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2268,Z2268⟩,⟨(R Z3099 u128 128),Z6634,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z722,(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z7530 u64 64) u128 128),Z722⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5047 u79 79),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2602,(R Z5779 u106 106),Z2602,Z2602⟩,⟨Z3422,(R (R Z6792 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z4726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,Z7189,(R u4 Z340 4)⟩,⟨Z1178,(R (R Z4859 u78 78) u106 106),Z1178,Z1178⟩,⟨Z2078,Z5570,Z2078,Z2078⟩,⟨(R u121 Z2943 121),Z6418,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4140 u32 32) u96 96),(R (R Z7376 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u90 Z1435 90),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2321 u47 47),(R (R Z5647 u32 32) u96 96),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3180 u64 64),(R (R Z6688 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4457 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5118 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2661,Z5814,Z2661,Z2661⟩,⟨Z3470,(R Z6859 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,(R Z7064 u46 46),(R u68 Z171 68)⟩,⟨Z1097,(R (R Z4749 u78 78) u79 79),Z1097,Z1097⟩,⟨Z1977,(R Z5478 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z6245,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3975 u78 78) u79 79),Z7229,(R u68 Z378 68)⟩,⟨Z1218,(R (R Z4879 u78 78) u109 109),Z1218,Z1218⟩,⟨(R Z2158 u46 46),(R (R Z5599 u32 32) u96 96),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2999,(R (R Z6490 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z620,(R (R (R Z4318 u32 32) u91 91) u96 96),Z7425,Z620⟩,⟨Z1485,(R Z5000 u79 79),Z1485,Z1485⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5693,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u111 Z3254 111),Z6734,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z887,Z4510,(R Z7737 u46 46),Z887⟩,⟨Z1790,(R (R Z5214 u91 91) u109 109),Z1790,Z1790⟩,⟨Z2692,Z5865,Z2692,Z2692⟩,⟨Z3540,(R (R Z6900 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z6935,(R u65 Z24 65)⟩,⟨Z970,Z4596,(R (R Z7842 u64 64) u128 128),Z970⟩,⟨(R u68 Z1848 68),Z5261,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3794,Z7120,Z248⟩,⟨(R Z1128 u118 118),(R Z4819 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,(R (R Z5516 u32 32) u96 96),Z2030,Z2030⟩,⟨(R (R Z2907 u118 118) u128 128),Z6316,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨Z440,(R Z4040 u78 78),Z7298,Z440⟩,⟨(R u90 Z1325 90),(R Z4918 u79 79),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2234 111),(R (R Z5619 u32 32) u96 96),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3073 u64 64),(R (R Z6568 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4398,Z7468,(R Z676 u46 46)⟩,⟨Z1565,(R (R Z5031 u79 79) u109 109),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5763 u106 106) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,Z6773,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3679,(R Z6997 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4656,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5428 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6110,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,Z3840,(R (R (R Z7169 u46 46) u64 64) u128 128),Z304⟩,⟨Z1162,(R (R Z4841 u78 78) u109 109),Z1162,Z1162⟩,⟨Z2060,(R Z5544 u106 106),Z2060,Z2060⟩,⟨(R u121 Z2931 121),Z6378,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4096 u79 79),Z7344,(R (R Z545 u79 79) u91 91)⟩,⟨Z1358,(R (R Z4964 u79 79) u91 91),Z1358,Z1358⟩,⟨Z2285,(R (R Z5635 u32 32) u96 96),Z2285,Z2285⟩,⟨(R Z3103 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4441 u32 32) u96 96),(R Z7574 u46 46),(R Z731 u47 47)⟩,⟨(R u1 Z1663 1),(R Z5053 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z5783 u106 106),Z2610,Z2610⟩,⟨Z3428,(R Z6814 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3718,Z7042,(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R (R Z4737 u78 78) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z5453 u91 91),Z1955,Z1955⟩,⟨(R u53 Z2808 53),Z6194,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,Z7193,(R u4 Z347 4)⟩,⟨Z1182,(R (R Z4863 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2083,Z5584,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6442,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4158 u109 109),(R Z7384 u46 46),(R u68 Z583 68)⟩,⟨Z1450,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1450,Z1450⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5651 u32 32) u96 96),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4464 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨Z1744,(R (R Z5124 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2667,(R Z5824 u109 109),Z2667,Z2667⟩,⟨Z3489,(R (R Z6873 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3758,Z7071,Z175⟩,⟨Z1101,(R Z4761 u78 78),Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R (R Z5485 u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2846 117),Z6258,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3994 u78 78),Z7248,(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R Z4885 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R (R Z5603 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z6510,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4330 u91 91) u106 106),(R Z7430 u46 46),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1497,(R Z5008 u79 79),Z1497,Z1497⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5708 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3321,Z6740,Z3321,Z3321⟩⟩,⟨⟨Z897,Z4546,(R (R Z7758 u64 64) u128 128),Z897⟩,⟨Z1813,Z5231,Z1813,Z1813⟩,⟨Z2698,Z5958,Z2698,Z2698⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35801 ok35801)

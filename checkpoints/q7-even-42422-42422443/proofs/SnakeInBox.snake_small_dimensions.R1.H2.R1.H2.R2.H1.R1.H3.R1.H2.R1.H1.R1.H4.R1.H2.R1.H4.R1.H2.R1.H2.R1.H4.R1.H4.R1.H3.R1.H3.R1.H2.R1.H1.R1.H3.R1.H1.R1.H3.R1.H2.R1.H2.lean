import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277117) (lf 7231916398394055458848) (lf 90117)) (node (lf 125906229469349) (lf 11544018988) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 9371972923417646891086) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 792710507210866700) (lf 614443) (lf 614443))) (node (node (lf 1253509) (lf 3359091) (lf 7010591501604692099110) (lf 1253509)) (node (lf 97318390292645) (lf 7896134299634698403884) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1130506870495608852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 1153022669206519822) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 927837189810274350) (lf 1153025970828460092) (lf 5435957261)) (node (lf 12148170915) (lf 9371873829932193398836) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650483863572) (lf 1022424878559035428) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 140754200477940) (lf 855765300040679444) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1270046982567772170) (lf 16643981317) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126003273486450858) (lf 9372080998813587701818) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1144036915530088654) (lf 124807858159686) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162383) (lf 1153035863883120662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335429) (lf 3457359) (lf 1153025968949411872) (lf 1335429)) (node (lf 127005338443943) (lf 14631026778) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 1144050653250650208) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1153035863212032012) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3441021) (lf 8191246172719034187814) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1035923578652377134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945543) (lf 1022425977131155478) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023635) (lf 675621309711040532) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1144013269854748679) (lf 8191291221909447508030) (lf 1812111379)) (node (lf 101716973740181) (lf 14362001462) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 124805710676006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675347516) (lf 999881586956779542) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282391) (lf 1026932871938015239) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091061) (lf 138552290541646) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 6789041407241773760524) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 140748494503962) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3359067) (lf 747687705076613156) (lf 565253)) (node (lf 7046832169) (lf 1026940572411920474) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1022421578413490188) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7231799294908138962958) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 136348368306183) (lf 8191210149419573297200) (lf 112711552835723)) (node (lf 97318524477583) (lf 9371864819434403758126) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 124808529051674) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 140747420680212) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 918836587625283642) (lf 140751447851088) (lf 12147957909)) (node (lf 34638441930775) (lf 1035945568885194806) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844703002698) (lf 1022425979412856888) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310257855) (lf 6494001593950499291158) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1297089471455625232) (lf 1035945571099918422) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650795946142) (lf 15435874400) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 7305586270103599759372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 855787287454646298) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335879) (lf 3506533) (lf 7674701308757696561188) (lf 335879)) (node (lf 11611234443) (lf 837764092583657516) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022421578547707918) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 720654012684435470) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938911371) (lf 136350046150776) (lf 8191201146618365050936) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 1135006070465806388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1130507970812559392) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1153012774004375572) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 14362386518) (lf 2214797335) (lf 2214797335)) (node (lf 136351858360472) (lf 125356808634426) (lf 136351858360472) (lf 136351858360472)) (node (lf 69825498701903) (lf 140754334220348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 7010609507207108591638) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 138547525812320) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 1026932871938179148) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 1153009474932572172) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 140752387293210) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3490115) (lf 1153018272367902752) (lf 90119)) (node (lf 8412526037914533249156) (lf 1026916383156109358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1035945568885276758) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056429) (lf 1153022669072302092) (lf 2056429) (lf 2056429))) (node (node (lf 1384593) (lf 3506547) (lf 828753597881057318) (lf 1384593)) (node (lf 103915728511141) (lf 9298122878036193493036) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 8191201123528620867598) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1144009971924451374) (lf 8191291220809935880252) (lf 9731956877)) (node (lf 837768498751226002) (lf 8486529193584326639668) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7986733143) (lf 124805576458276) (lf 7986733143) (lf 7986733143)) (node (lf 140754200477880) (lf 8191291198819703324692) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10404369013426299748362) (lf 16912449541) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570860085) (lf 13690994764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915261587614) (lf 1130525566220091472) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326223) (lf 738678302235164698) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3293521) (lf 1153030366995988512) (lf 1335431)) (node (lf 1035920284480454790) (lf 16644292728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 663625) (lf 9372081032898448162936) (lf 663625) (lf 663625)) (node (lf 8389501005) (lf 6493920524759159963662) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3359103) (lf 1153043561538371622) (lf 13624270987)) (node (lf 26941189316623) (lf 837765194645454894) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 1130525562327777302) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056371) (lf 7010438369321756573716) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1105974) (lf 140750239891518) (lf 10134659219)) (node (lf 101716973625493) (lf 15435874358) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 1022420481317765168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711436585663037500) (lf 6789122477532624715798) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 122608365609119) (lf 1135019265344110668) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 8190993956846249820172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 999890383049900058) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3490139) (lf 7010555471708161441828) (lf 1613957)) (node (lf 12416524455) (lf 139648580960352) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 1022439170599796748) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 1153003977508569102) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758734477) (lf 102265185689658) (lf 1153029268558086192) (lf 13758734477)) (node (lf 96218744414351) (lf 9298086850338686091310) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 15234564122) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980582645) (lf 8191075026037589147668) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256777027746147745798) (lf 981886982408585274) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 139646433230902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569931) (lf 1130525564609478712) (lf 14698569931) (lf 14698569931)) (node (lf 9445881521099197104318) (lf 7674593214670058078230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1297089471455625232) (lf 1144031962157006934) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 846753699786342412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 140750105313306) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3178857) (lf 1153029267752779812) (lf 204817)) (node (lf 12550758563) (lf 112161729380396) (lf 12550758563) (lf 12550758563)) (node (lf 14027432139) (lf 1130517865209397262) (lf 14027432139) (lf 14027432139)) (node (lf 17248919761) (lf 1153011674090078222) (lf 17248919761) (lf 17248919761))) (node (node (lf 6420178585566483398790) (lf 11543085063) (lf 8191210153817619808312) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 113261777895476) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1022431475360464928) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 1153018271562596372) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 14630821978) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487963) (lf 139650460008506) (lf 33539064487963) (lf 33539064487963)) (node (lf 69825364418639) (lf 1022439173955239998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 8191201127926667378710) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 1035953267681312868) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 9371981929517390020684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 8191093036038052151308) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211577) (lf 7010501426313609642016) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 1153022670414479392) (lf 286731)) (node (lf 30239321546787) (lf 1144013272002838580) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486430125394151096454) (lf 9298185951520720978006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056431) (lf 1153024868095590412) (lf 2056431) (lf 2056431))) (node (node (lf 1646761) (lf 3408249) (lf 7674692302657953431590) (lf 1646761)) (node (lf 130304812916909) (lf 9372062976718496792620) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232104501263) (lf 140752723279892) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 7674701296663068655630) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 12080701492) (lf 140750105673788) (lf 10805715085)) (node (lf 33538930286613) (lf 12482723894) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 1022420480646676518) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 720658405899059222) (lf 1007707) (lf 1007707))) (node (node (lf 12684894349) (lf 17046683653) (lf 12684894349) (lf 12684894349)) (node (lf 1423205656064065580) (lf 138552156323916) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6510223393) (lf 140752723771472) (lf 6510223393) (lf 6510223393)) (node (lf 3277077) (lf 882793492458504218) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3473749) (lf 999887085186564128) (lf 1597579)) (node (lf 2751782949) (lf 981897979068366926) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 1022399588180606988) (lf 14027399367) (lf 14027399367)) (node (lf 2072813) (lf 8191020979543525720078) (lf 2072813) (lf 2072813))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 7010609521500759752752) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 117659421818926) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 124805307432986) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056518695862450) (lf 1153003977911222292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 126452897726518) (lf 936856481612562500) (lf 14161207443)) (node (lf 134702322458773) (lf 927853678659469366) (lf 134702322458773) (lf 134702322458773)) (node (lf 991319) (lf 124806381764656) (lf 991319) (lf 991319)) (node (lf 69826975227999) (lf 7674566193072293806102) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592719) (lf 113258758144078) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911243935) (lf 139652339056726) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307497435301) (lf 6936642381429482881036) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326241) (lf 855780690384781338) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3375457) (lf 792723701350400036) (lf 319495)) (node (lf 1400875) (lf 1144050655398183032) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 140754333827084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2089199) (lf 855761998686928910) (lf 2089199) (lf 2089199))) (node (node (lf 9961448974183116652550) (lf 1294471) (lf 936845486496284720) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 9150566940944269787182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 1022408385615937568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549813) (lf 6936714443421567451156) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532435) (lf 13691297868) (lf 118208171532435) (lf 118208171532435)) (node (lf 94300641405253634983526424) (lf 1117019159478976566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2072781) (lf 1130511271226540092) (lf 2072781) (lf 2072781)) (node (lf 17249067257) (lf 6936768487716607623190) (lf 17249067257) (lf 17249067257))) (node (node (lf 1335331) (lf 1035947770123173978) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 6051252709085342334988) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211569) (lf 936856480001851418) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598057) (lf 3309929) (lf 140748495061028) (lf 598057)) (node (lf 33538124898341) (lf 11543511084) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980237) (lf 140754333843470) (lf 13758980237) (lf 13758980237)) (node (lf 140753462198480) (lf 7674593210272011567118) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7600842271574514024582) (lf 94567060471852) (lf 1153035866164822072) (lf 7600842271574514024582)) (node (lf 11879686289) (lf 125356405981236) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 124805308022816) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 1153022669609173012) (lf 17114783959) (lf 17114783959))) (node (node (lf 466969) (lf 786439) (lf 466969) (lf 466969)) (node (lf 94905178115550791936065562) (lf 9298122885732774887482) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099679) (lf 1022425980218163268) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293449) (lf 1153025968278323222) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 1144039658738401380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 963883576398102606) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 7010510422517748121612) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 6789149504627947126816) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 846764697855688736) (lf 548899)) (node (lf 56628540203047) (lf 1116994972773449786) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 8486529214475047567450) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 1153025967607234572) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3219847) (lf 7674701309857208188966) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 11677384750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 1022408384944848918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 1153030365788028942) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 1153029269497610302) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 102261024309302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 1022431475763118118) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 846759197344481302) (lf 2056411) (lf 2056411))) (node (node (lf 1548437) (lf 927853682484691020) (lf 1548437) (lf 1548437)) (node (lf 12685107373) (lf 13825212494) (lf 12685107373) (lf 12685107373)) (node (lf 811075) (lf 17181925480) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 855774093314916378) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 6936723459416915230756) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 117658348159062) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1022408384273760268) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 6051207674188580175886) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797121270329483268) (lf 1105925) (lf 8191201142220318539824) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 126455514972206) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 124807186710554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 991349) (lf 846758097832853524) (lf 991349) (lf 991349))) (node (node (lf 3556974613) (lf 139647037456438) (lf 1153035867104346182) (lf 3556974613)) (node (lf 9002839869819446395028) (lf 1035941170838618166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991329) (lf 1022420481854636088) (lf 991329) (lf 991329)) (node (lf 14093884496544365527102) (lf 7231862349700968775702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999903581619609742) (lf 1144027564110495822) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 105015844126878) (lf 136354072559706) (lf 105015844126878) (lf 105015844126878)) (node (lf 1062975421309026468) (lf 1153002877862707212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227941) (lf 140749299908634) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3375461) (lf 7674692301558441803812) (lf 1368199)) (node (lf 3959808043) (lf 810742497369554988) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 1022408384407977998) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 6493974567954688507918) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863866925062) (lf 117658348478550) (lf 7010609525898806263864) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 12080037940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 792721503602212896) (lf 14027448465) (lf 14027448465)) (node (lf 8121147495) (lf 6494001592850987663380) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191877664902) (lf 13825515598) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 113262180548666) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034767) (lf 1022439173821022268) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 6936804516513626652694) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 125351037239303) (lf 11476967587) (lf 11476967587)) (node (lf 5167947843) (lf 139654620758136) (lf 5167947843) (lf 5167947843)) (node (lf 66527500755045) (lf 7231844329804901122060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326257) (lf 999913472794427418) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1253511) (lf 3457387) (lf 8191147093527231856678) (lf 1253511)) (node (lf 33538393350157) (lf 138550008840236) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1022408384810631188) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753461969072) (lf 8191147080333092323342) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 3288473615) (lf 837765197262700590) (lf 7305766440476973973564) (lf 3288473615)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 5570600981) (lf 1022413883442593828) (lf 5570600981) (lf 5570600981)) (node (lf 8121032761) (lf 846758100785922068) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276715) (lf 9371927876426256826426) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579599) (lf 124807723941956) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1135043454599921784) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 981897974907617358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 6936768482219049484300) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 1153012774809681952) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 7674638256163890004000) (lf 155653)) (node (lf 125906229502117) (lf 1116987276192055340) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 9298194954321929224270) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133264657432618) (lf 1153018271025725452) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1384581) (lf 3391859) (lf 7231952430489609371686) (lf 1384581)) (node (lf 103915728511147) (lf 963864884700430380) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1022421578950361108) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 7010609502809062080526) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 8191237177614407335996) (lf 3288604689)) (node (lf 12148170899) (lf 9371909858729212428340) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1153025968144105492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1270064574753816586) (lf 16644087928) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1126004372998078634) (lf 113263388508236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1004422578034032798) (lf 140752723689542) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211535) (lf 999881587628425238) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3178833) (lf 8191237162221244547104) (lf 1597573)) (node (lf 127005338427555) (lf 1294432) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1144052852273938528) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 1153043559793541132) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3473789) (lf 1153030367398641702) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 1135002771930923054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 1022431474689376278) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 3422724115) (lf 1144013270459334708) (lf 936853183077679166) (lf 3422724115)) (node (lf 99517816152213) (lf 14630469686) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 140752723427366) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065756220) (lf 140747554897942) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 122606352326807) (lf 1026932874287022156) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091053) (lf 139651802185806) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 6936615359831718608908) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 792724797103849498) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3391835) (lf 1153012775078117412) (lf 1155205)) (node (lf 7046897705) (lf 1117012564959494234) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1022424876948422668) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 7305586271203111387150) (lf 8523735143) (lf 8523735143))) (node (node (lf 11611021453) (lf 139646903238663) (lf 1153025970023153712) (lf 11611021453)) (node (lf 105015240155279) (lf 7896134300734210031662) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 138002668584986) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 6789122476433113088020) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 927843783054671879) (lf 140752387375198) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1117010363385823286) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 1022431476971077688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 6936723451720333836310) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 158336117121048) (lf 1117010363385823239) (lf 158336117121048) (lf 158336117121048)) (node (lf 1597507) (lf 16643981408) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 7674521151578461880332) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260711) (lf 936852081955274778) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598023) (lf 3408231) (lf 8191210142822503530532) (lf 598023)) (node (lf 11745452195) (lf 11543167020) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 1022424877082640398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936145) (lf 1153009475066789902) (lf 17248936145) (lf 17248936145))) (node (node (lf 113810124955787) (lf 138549069316103) (lf 1153024871048380472) (lf 113810124955787)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 712787) (lf 1022424878290599968) (lf 712787) (lf 712787)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 14362001415) (lf 3825410071) (lf 3825410071)) (node (lf 1116994424494424216) (lf 126456320278586) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938767) (lf 1022424880303865918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 7231970436092025864214) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 139646433230853) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1035940071327137868) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 6789140486433576091660) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 6125057710773940551712) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 6936804522011184791584) (lf 155655)) (node (lf 8412526040113556504708) (lf 1135002774213197870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1144031961552781398) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 7010609501709550452748) (lf 1941707) (lf 1941707))) (node (node (lf 1646737) (lf 3539315) (lf 1153022670817132582) (lf 1646737)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271347279) (lf 1022439171136667668) (lf 61029271347279) (lf 61029271347279)) (node (lf 811091) (lf 846754802251038734) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 98959670804487) (lf 1153035866433257532) (lf 10805715087)) (node (lf 1482805) (lf 9150611980239078457396) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 140752723410980) (lf 6376054807) (lf 6376054807)) (node (lf 140754200461496) (lf 1153035863748902932) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805747853) (lf 16912523388) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 125358016593996) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 124808529248336) (lf 6510338129) (lf 6510338129)) (node (lf 3178773) (lf 792721498568917018) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3342673) (lf 8191291205416773091360) (lf 1597575)) (node (lf 1035923583082487942) (lf 16912728188) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 124807187226684) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 6936642382528994508814) (lf 8389500973) (lf 8389500973))) (node (node (lf 909820592747806859) (lf 3383707) (lf 6936804530807277813808) (lf 909820592747806859)) (node (lf 34637904994319) (lf 9150422825756193669166) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 124804636934166) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 113254932594695) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 134702591025317) (lf 16643981366) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1130506872374657072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050813) (lf 6936696430122569564182) (lf 17249050813) (lf 17249050813))) (node (node (lf 105014031999119) (lf 1144026464598868044) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 1152999579327774732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 91266444738586) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3539291) (lf 7231916400593078714404) (lf 1105927)) (node (lf 11879653541) (lf 1035953269224816740) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 1130525561656688652) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 747675606019424270) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 1294341) (lf 8191246178216592326704) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 9371873826633658515502) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 17180680218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712114405) (lf 720657311219318804) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546404981246148614) (lf 1144016568389681159) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1035953265466703926) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 124806918635576) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9408965512754617893054) (lf 8191102048734865047574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805829785) (lf 119855827910746) (lf 10805829785) (lf 10805829785)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 855760899175301132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408175) (lf 936853181466918938) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335889) (lf 3211625) (lf 1153030367264423972) (lf 335889)) (node (lf 12550758539) (lf 113261241024556) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022439170734014478) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919729) (lf 6936723447322287325198) (lf 17248919729) (lf 17248919729))) (node (node (lf 7600770206283894702214) (lf 11543830572) (lf 1153025970560024632) (lf 7600770206283894702214)) (node (lf 11879702697) (lf 117659824472116) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1130517866417356832) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 204821) (lf 14630838362) (lf 204821) (lf 204821)) (node (lf 33539064422427) (lf 7896134307331279798330) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913288357932668993614) (lf 1130525565012131902) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211529) (lf 1153024868766679062) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1117018059967332359) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 9372062994310682837068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757233557544) (lf 1153011673955860492) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227961) (lf 7231862355198526914592) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 7010609512704666730528) (lf 548875)) (node (lf 30239724216359) (lf 1294390) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 9298276023513268551766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 7231979437793722482700) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 846767996390572070) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 810743594062610478) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 124804636295190) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023669) (lf 8191210130727875624974) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 918833289090400308) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 31339638464533) (lf 927843783054671926) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1022421580158320678) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 738672804676976662) (lf 1007675) (lf 1007675))) (node (node (lf 1319053) (lf 17046741118) (lf 1319053) (lf 1319053)) (node (lf 103916399665325) (lf 139651667968076) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457250336) (lf 124809468772446) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293461) (lf 891800691847462938) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1153043561135718432) (lf 1335443)) (node (lf 3288670247) (lf 113260301647950) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 124803965206540) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 1153002877996924942) (lf 1941709) (lf 1941709))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 7231970450385677025328) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 119858445107246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 124805575901210) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 720657306387431444) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 136347495350279) (lf 1153035866970128452) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 112156629106742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 140749300326448) (lf 8120967255) (lf 8120967255)) (node (lf 14093884496544902529118) (lf 720658410730946582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771900802154638) (lf 1035941173053407310) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551866543) (lf 14630518874) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705543946405) (lf 7010429357724455305228) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506467) (lf 882802288551657498) (lf 3506467) (lf 3506467)))) (node (node (node (lf 581639) (lf 3408225) (lf 1153018272636338212) (lf 581639)) (node (lf 3154485291) (lf 95669054717996) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 124804099424270) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 999877188910268430) (lf 1958095) (lf 1958095))) (node (node (lf 9961593089371192508422) (lf 112160790339660) (lf 1153035865627951152) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 1144009971320225838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 1130494776672829472) (lf 14027448525) (lf 14027448525)) (node (lf 16443547829) (lf 7010501419716539875348) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 13690830855) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511308765289616048152) (lf 1135033558256894006) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913219788) (lf 1022425979681292348) (lf 16913219788) (lf 16913219788)) (node (lf 17249050873) (lf 8191147084731138834454) (lf 17249050873) (lf 17249050873))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 138553901154406) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 6493974566855176880140) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244337) (lf 107759119400986) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 6789194543922755797030) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 1022399588717477908) (lf 14027432133) (lf 14027432133)) (node (lf 140753462198448) (lf 1153012773601722382) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1187857) (lf 1026915279751708679) (lf 1153043562746331192) (lf 1187857)) (node (lf 797232803100295312) (lf 126455917625396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981902380672499858) (lf 137999447556128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7010609506107596963860) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 1106016) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 9371909862027747311674) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699612367) (lf 1022431477776384068) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 8191237156723686408214) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552483) (lf 1117019160485757030) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834058006599) (lf 8412679181188222074958) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 7305658327697637818380) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 7010510433512864399392) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1153024869437767712) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 13691502668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 9298276025712291807322) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 882782499758440460) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3375485) (lf 8191210143922015158310) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 927837185984872494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300615) (lf 1022413882503069718) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 1153035863346249742) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 7674737351848366751806) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1144016568389681206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1130517866820010022) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 855766396733440022) (lf 2056379) (lf 2056379))) (node (node (lf 1548429) (lf 963882479503720524) (lf 1548429) (lf 1548429)) (node (lf 139100906021037) (lf 125358150811726) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 5903597691702104670220) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 882795691481792538) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3227993) (lf 7010510435711887654948) (lf 106501)) (node (lf 3825541157) (lf 1117010365936238678) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 6124994650483552600078) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940491) (lf 113258623778823) (lf 846773493948710960) (lf 9731940491)) (node (lf 105015240155307) (lf 136351119769646) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125265038) (lf 124807320944666) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131061) (lf 855765297221812244) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 12483338298) (lf 1153043563685855302) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1117005965339246646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794649) (lf 855785090914435128) (lf 794649) (lf 794649)) (node (lf 115457101795695841518534718) (lf 7674584207470803320854) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552427150) (lf 981902375571374166) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796044462) (lf 138553095848026) (lf 139650796044462) (lf 139650796044462)) (node (lf 1099004218327990436) (lf 5903633720499123699724) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260709) (lf 855785088431357978) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1630343) (lf 3391845) (lf 8191201135623248773156) (lf 1630343)) (node (lf 11745468587) (lf 8412526040109193527340) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 1022413881966198798) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 6789122473134578204686) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 119857371365383) (lf 7231970454783723536440) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 927840484519755828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 1022418281220735008) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 13825064967) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136351858458792) (lf 117660227125306) (lf 136351858458792) (lf 136351858458792)) (node (lf 69825498701915) (lf 1130525564877914172) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 7010591492808599076886) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 125353386082400) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 139654889193596) (lf 6778593349) (lf 6778593349)) (node (lf 57731273498697) (lf 7674566187574735667212) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375413) (lf 114356189265946) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3506539) (lf 792724800862027814) (lf 1384583)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 1022413882368851988) (lf 15906480325) (lf 15906480325)) (node (lf 140753327751344) (lf 1153018271159943182) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5435957263) (lf 11678031918) (lf 7674701321951836094524) (lf 5435957263)) (node (lf 3959873587) (lf 9371864822732938641460) (lf 3959873587) (lf 3959873587)) (node (lf 958533) (lf 1022418281489170468) (lf 958533) (lf 958533)) (node (lf 13872496543863466164280) (lf 1153024868632461332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 15435874309) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1144016568389992506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976598687) (lf 140752723673156) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260685) (lf 8191246163922941165590) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 1144052852273938439) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 7010555458514021908492) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 6789194540624220913696) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 8191147090228696973344) (lf 286725)) (node (lf 6641602578041397330052) (lf 810743601041932334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 981902372954128470) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 7305739392490930634764) (lf 1958125) (lf 1958125))) (node (node (lf 1646725) (lf 3424627) (lf 7674674288259443916838) (lf 1646725)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 1022424877485293588) (lf 44535523139599) (lf 44535523139599)) (node (lf 974947) (lf 7305757407988951777294) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 981880385338818606) (lf 1153029269363392572) (lf 5436088337)) (node (lf 12550824099) (lf 9150566944242804670516) (lf 12550824099) (lf 12550824099)) (node (lf 5839151127) (lf 1022431475628900388) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315284664) (lf 1153029266679037972) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1270064576834265106) (lf 16643981319) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 140754334302278) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244303) (lf 1153043560464629782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3244369) (lf 1153029267484344352) (lf 1138823)) (node (lf 783718705347707014) (lf 15302115428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 598085) (lf 9371981942711529554020) (lf 598085) (lf 598085)) (node (lf 7315693645) (lf 5534689832924518449166) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 3506557) (lf 8191291208715307974694) (lf 13624254603)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 1130517865746268182) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 6051207677487115059220) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 1089590) (lf 1153035866567475262) (lf 5570207763)) (node (lf 103916265447589) (lf 786486) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 140754334040102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711436586065690684) (lf 6051252714582900473878) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 105014166282383) (lf 1035940073541779532) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 119861129461846) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 7010402336126691033100) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 846767993437601818) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3440987) (lf 6789194542823244169252) (lf 1220741)) (node (lf 11342766245) (lf 1144034162723766362) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1022425976460066828) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 8191029986742780477454) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758505101) (lf 95668115193863) (lf 7674728336952530599984) (lf 13758505101)) (node (lf 131404458762415) (lf 8486430111093989425198) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523155985) (lf 124809468690458) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564533) (lf 6936696429023057936404) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 927843786880041018) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1135024762163740726) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070931) (lf 1130517868027969592) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106302) (lf 7010510428015306260502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 158336117121040) (lf 1117010364392734806) (lf 158336117121040) (lf 158336117121040)) (node (lf 4765294659) (lf 16912449632) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 8191029985643268849676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 999902477677985818) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139269) (lf 3424615) (lf 1153025969217847332) (lf 139269)) (node (lf 12550791339) (lf 1116987273641377836) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 1022425976594284558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936113) (lf 6936714440123032567822) (lf 17248936113) (lf 17248936113))) (node (node (lf 113811198697611) (lf 138549069406332) (lf 7231979461982978293816) (lf 113811198697611)) (node (lf 1369121227842846736) (lf 7600896326860307644468) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 745555) (lf 1130511269347491872) (lf 745555) (lf 745555)) (node (lf 7986798647) (lf 7010555462912068419604) (lf 7986798647) (lf 7986798647))) (node (node (lf 204823) (lf 14362402902) (lf 204823) (lf 204823)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1022431477373730878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 7305757412386998288406) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 139646433230855) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1144026463994642508) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282128667113555558440) (lf 7010501415318493364236) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473719) (lf 6493992592248802672672) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 7674674284960909033504) (lf 286727)) (node (lf 8412526040113757855876) (lf 837768497341087796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 8486529212276024311894) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 7674692288364302270476) (lf 1941675) (lf 1941675))) (node (node (lf 1384601) (lf 3252619) (lf 7010609516003201613862) (lf 1384601)) (node (lf 130304007577765) (lf 9371972904725949218860) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784527) (lf 1130525562193559572) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 1153024868229808142) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 12080685108) (lf 999902478349353020) (lf 11879456911)) (node (lf 29140480991253) (lf 9371972909123995729972) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 1022413883576811558) (lf 7986667591) (lf 7986667591)) (node (lf 1024123) (lf 1153043560330412052) (lf 1024123) (lf 1024123))) (node (node (lf 12684894357) (lf 16912449543) (lf 12684894357) (lf 12684894357)) (node (lf 68723570810925) (lf 126457528238156) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338081) (lf 138002668781648) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 828750296124751898) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3375445) (lf 936836690403262496) (lf 1204363)) (node (lf 1035923583015338118) (lf 17046945918) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860233) (lf 1022395190134030348) (lf 860233) (lf 860233)) (node (lf 7315497005) (lf 7010429358823966933006) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3408255) (lf 828759095439196208) (lf 1155085)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439694991) (lf 140752723296278) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 8191029990041315360788) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 113258757996598) (lf 891820485338775620) (lf 14161191059)) (node (lf 134702591025301) (lf 16912449590) (lf 134702591025301) (lf 134702591025301)) (node (lf 794711) (lf 1022424879364341808) (lf 794711) (lf 794711)) (node (lf 9445872513900345131196) (lf 7231844335302459260950) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218043535) (lf 963883579015348302) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705583) (lf 136353804124246) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 6051198665889813790732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 140748628738074) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3162463) (lf 7674638258362913259556) (lf 122887)) (node (lf 12416524453) (lf 1117019162029260902) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 124803965845516) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 792711602964217870) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1294469) (lf 1153030368069730352) (lf 1171471)) (node (lf 105015105872015) (lf 9150548926545760272430) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 17180876826) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114357) (lf 1153009475469443092) (lf 16712114357) (lf 16712114357))) (node (node (lf 118207768879251) (lf 1144016568994218042) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136309) (lf 1117018059967332406) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794253) (lf 140752723574840) (lf 1794253) (lf 1794253)) (node (lf 141304359002361) (lf 747680008495218710) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10805829777) (lf 1026940570734198874) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 138553766936676) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 999876089398640652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 999903577189629978) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598033) (lf 3228009) (lf 936838889426518052) (lf 598033)) (node (lf 6862972516324592599178) (lf 117659287601196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 124804100063246) (lf 13758980293) (lf 13758980293)) (node (lf 15906513073) (lf 7010510423617259749390) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842263877932630150) (lf 918828891043889196) (lf 1153030368606601272) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 119858847760436) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 1022439171941974048) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7010591491709087449108) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 786437) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115739) (lf 8043708259921224646714) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245099727) (lf 124807321288766) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 7674701301061115166742) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 1117018060974129252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 9372081008709192351820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909421) (lf 6494001588452941152268) (lf 909421) (lf 909421)) (node (lf 3277113) (lf 8191093047033168429088) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 7674692299359418548256) (lf 286739)) (node (lf 56628540153895) (lf 136350046027830) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 9372062999808240975958) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 7674701295563557027852) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 3449251) (lf 1153024869840420902) (lf 1138699)) (node (lf 103915460010125) (lf 98967723868206) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1022405086409916438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056437) (lf 1153025967741452302) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 8191237178713918963774) (lf 14026940557)) (node (lf 33538661720085) (lf 963872580610506806) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 1022424878693253158) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 747680004065935382) (lf 2072827) (lf 2072827))) (node (node (lf 1548449) (lf 17046683655) (lf 1548449) (lf 1548449)) (node (lf 12685107381) (lf 117661569302606) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 140752723886174) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 87967909806106) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3539285) (lf 6494001601647080685604) (lf 1597587)) (node (lf 3825541159) (lf 1144027565653999694) (lf 3825541159) (lf 3825541159)) (node (lf 114362699792580) (lf 1022405085738827788) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941677) (lf 675618011176157198) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 7305757426680649449520) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 11677728814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 124805710135322) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 738671705165348884) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 136348502523958) (lf 1153043563551637572) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1035940071326974006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272537) (lf 140749300523056) (lf 6510272537) (lf 6510272537)) (node (lf 14093884496544902529086) (lf 1153009475603660822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999887088878010510) (lf 1117005966346223694) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 140200551866527) (lf 125358956118106) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178789) (lf 999895880608120858) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171591) (lf 3490145) (lf 1153022670682914852) (lf 1171591)) (node (lf 3020251171) (lf 98967589650476) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921925) (lf 1022405085873045518) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958063) (lf 140747018027022) (lf 1958063) (lf 1958063))) (node (node (lf 81605370723237347941498886) (lf 113260301967438) (lf 1153043562209460272) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 9150620984139798331438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858316945) (lf 792721501991600160) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 13691314252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280873) (lf 1135043453861691446) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826911) (lf 1022431477239513148) (lf 1826911) (lf 1826911)) (node (lf 141304291885304) (lf 792716004769005590) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 87650737709102135901454371) (lf 1135026961925505114) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 6789122472035066576908) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260721) (lf 140750642249754) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1106053) (lf 3359083) (lf 6936768496512700645414) (lf 1106053)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1022405086275698708) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723101360) (lf 6936768483318561112078) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1140973581) (lf 1144008872412823596) (lf 140749837238328) (lf 1140973581)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 680005) (lf 140752723378208) (lf 680005) (lf 680005)) (node (lf 2039929) (lf 7674692292762348781588) (lf 2039929) (lf 2039929))) (node (node (lf 10805780631) (lf 15301910628) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 9150566947541339553850) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245034143) (lf 1130517868833275972) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178765) (lf 882787997316579350) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130211) (lf 1135033558995271782) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630151028807) (lf 9150548944137946316878) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 8191102043237306908684) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 8191102054232423186464) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 7674701306558673305632) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 13825720398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 9372081016405773746266) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 1153029266142167052) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3391869) (lf 1153025969352065062) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 981880382318624814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945547) (lf 1022418280549646358) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056439) (lf 1153043559927758862) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1035926877187244039) (lf 8191246185913173721150) (lf 1204243)) (node (lf 103916265447603) (lf 13690830902) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 999890383385903142) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 882787994900316182) (lf 2072701) (lf 2072701))) (node (node (lf 103364831641740) (lf 112156629106695) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091067) (lf 126457662455886) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 6124958620587021942796) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 936838887815544858) (lf 3293463) (lf 3293463)))) (node (node (node (lf 172037) (lf 3277145) (lf 7674593222366639472676) (lf 172037)) (node (lf 7046766629) (lf 1144031963700510806) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 6936651389728249266190) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 125353386082309) (lf 1153024870511509552) (lf 11610988683)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 124807723647002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 999880487445151764) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 12482723847) (lf 140750776762438) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1135020364117164086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449786056728) (lf 1022421581366280248) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 141304358953151) (lf 8191093041535610290198) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1318945) (lf 1026938369496236039) (lf 1318945) (lf 1318945)) (node (lf 139650796044446) (lf 139652607492186) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074083391570215076) (lf 6936651388628737638412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 999900278654697498) (lf 3309861) (lf 3309861)))) (node (node (node (lf 139271) (lf 3424613) (lf 846766896878944292) (lf 139271)) (node (lf 11611234467) (lf 8486313016404165951532) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022418280012775438) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7674566188674247294990) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124972175) (lf 119857371734106) (lf 7305757431078695960632) (lf 113810124972175)) (node (lf 1450033) (lf 963869282075590708) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1022420480244023328) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 7010510426915794632724) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 13825531982) (lf 1253401) (lf 1253401)) (node (lf 136351858458776) (lf 119859250413626) (lf 136351858458776) (lf 136351858458776)) (node (lf 53332690001999) (lf 124807187071036) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 126452897726560) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 9150512914241415659596) (lf 6778626117) (lf 6778626117)) (node (lf 57731273498665) (lf 8191075021639542636556) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 140751447654426) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3285391) (lf 1153018272770555942) (lf 1646727)) (node (lf 59927477723173) (lf 9150503889449974857772) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758931085) (lf 1022418280415428628) (lf 13758931085) (lf 13758931085)) (node (lf 974965) (lf 7305739393590442262542) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 11677319175) (lf 8191210156016643063868) (lf 2214731789)) (node (lf 3691405347) (lf 8486430114392524308532) (lf 3691405347) (lf 3691405347)) (node (lf 565269) (lf 1022420480512458788) (lf 565269) (lf 565269)) (node (lf 141303956299961) (lf 7674701299961603538964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416458905) (lf 15436128358) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261234) (lf 8486529196882861523002) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 1022431477910601798) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293453) (lf 1153030366324899862) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 1144052852877934716) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 9371927887421373104206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083)) (node (lf 3195197) (lf 6936768493214165762080) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 792721502327144480) (lf 548869)) (node (lf 8412490009117514285188) (lf 11678236718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 9371927891819419615318) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 8191183108030599725068) (lf 1941731) (lf 1941731))) (node (node (lf 1253521) (lf 3473779) (lf 8191183122324250886182) (lf 1253521)) (node (lf 103915460059301) (lf 9150548925446248644652) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022425976996937748) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 7674692289463813898254) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1135002772669693998) (lf 1153030368875036732) (lf 5436219409)) (node (lf 12550824083) (lf 1144013269855109172) (lf 12550824083) (lf 12550824083)) (node (lf 6376054855) (lf 1022439172210409508) (lf 6376054855) (lf 6376054855)) (node (lf 136905708437688) (lf 1153030366190682132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1270064576834265098) (lf 16644104312) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064504365) (lf 119860458373196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530023070) (lf 1022439175163199568) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260687) (lf 140747555536918) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3260753) (lf 8191246169420499304480) (lf 1204359)) (node (lf 8486285992611741450374) (lf 15436333158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9372081021903331885156) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 6124985643284297842702) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3539325) (lf 1153035864956862502) (lf 11476787339)) (node (lf 34637904994343) (lf 8043618181331607306286) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 1022439171270885398) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 6936651393026784149524) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 442375) (lf 1153043563148984382) (lf 1812127763)) (node (lf 103916265447573) (lf 15301640246) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1022418282294476848) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347516) (lf 6493974572352735019030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122606352326799) (lf 1117004866700378188) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 14362083414) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 7305550241306580729868) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277083) (lf 855775192826560538) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3473755) (lf 6936768495413189017636) (lf 1351813)) (node (lf 11879653543) (lf 125354929586272) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 1022431474018287628) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 675618016410648590) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 10603642887) (lf 8191237171017337569328) (lf 112711552868493)) (node (lf 131403519221903) (lf 9150512897748741242926) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 138003608223770) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 7674566191972782178324) (lf 958517) (lf 958517))) (node (node (lf 10256632912558071889926) (lf 963872583899070522) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 1117012562409111606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967070923) (lf 1022439173552586808) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1297089471455625232) (lf 1135024762902249558) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 17046683744) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798886) (lf 1153003977374351372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326247) (lf 103361072824346) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335877) (lf 3457383) (lf 882795693897973796) (lf 335877)) (node (lf 11745452171) (lf 102266124582956) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 1022431474152505358) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040730801) (lf 7010501416418004992014) (lf 16040730801) (lf 16040730801))) (node (node (lf 113811198828687) (lf 11543814188) (lf 7674701319752812838968) (lf 113811198828687)) (node (lf 1369121227708629008) (lf 112162266251316) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 8191147083631627206676) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 14630469637) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 138550948364346) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 1130517868430622782) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 7674692293861860409366) (lf 3383707) (lf 3383707))) (node (node (lf 24741763391523) (lf 139647037456480) (lf 24741763391523) (lf 24741763391523)) (node (lf 918844288368394372) (lf 9150621000632472748108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 7231862344203410636812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 6936714450018637217824) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8191183119025716002848) (lf 155659)) (node (lf 1368103) (lf 12080889908) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9150611998930776129622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 8191201122429109239820) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 3375481) (lf 7305757421183091310630) (lf 1646745)) (node (lf 103915728511117) (lf 9371981911925203976236) (lf 103915728511117) (lf 103915728511117)) (node (lf 43435743043599) (lf 124804502716436) (lf 43435743043599) (lf 43435743043599)) (node (lf 679987) (lf 7305766415188206534670) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 12080021511) (lf 1153043563014766652) (lf 14026940559)) (node (lf 33538930286629) (lf 9372080995515052818484) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839052823) (lf 1022418281623388198) (lf 5839052823) (lf 5839052823)) (node (lf 1040507) (lf 140747421319188) (lf 1040507) (lf 1040507))) (node (node (lf 1319061) (lf 16912539772) (lf 1319061) (lf 1319061)) (node (lf 1423171021246464044) (lf 136353133035596) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332689952801) (lf 140751447810128) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227925) (lf 846764694902669338) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1153035864554209312) (lf 1335435)) (node (lf 1384489) (lf 1117004868378099788) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1022398488668962828) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 7674512145478718750734) (lf 1941733) (lf 1941733))) (node (node (lf 42334217707533) (lf 3441023) (lf 1153022671488221232) (lf 42334217707533)) (node (lf 34637770743823) (lf 113261375242286) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 140754333909014) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 675621314945531924) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 117656804573238) (lf 1153030369411907652) (lf 12013723795)) (node (lf 103915996881045) (lf 17046683702) (lf 103915996881045) (lf 103915996881045)) (node (lf 712777) (lf 1022431476434206768) (lf 712777) (lf 712777)) (node (lf 2089087) (lf 7305631311597431685142) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592727) (lf 981897977524863054) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672815) (lf 138552827412566) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 6789068428839538032652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 846773490995822618) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3318163) (lf 8191147092427720228900) (lf 188423)) (node (lf 12416589993) (lf 1135043456143425656) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 140752723214348) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 846754799297970190) (lf 1958119) (lf 1958119))) (node (node (lf 43433863553039) (lf 1294343) (lf 8191291214212866113584) (lf 43433863553039)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632502259728) (lf 1022407286104293408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980549861) (lf 6493992585651732906004) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171548823) (lf 13690830853) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 1144039658134208566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2072795) (lf 1022424880169648188) (lf 2072795) (lf 2072795)) (node (lf 17249067261) (lf 1153012774138593302) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521290481808) (lf 1026940570868416602) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 140746883809292) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457327) (lf 140750239547418) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335897) (lf 3260777) (lf 1153035864822644772) (lf 335897)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 140752723230734) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248690353) (lf 7305658328797149446158) (lf 17248690353) (lf 17248690353))) (node (node (lf 7600842271574581174406) (lf 981879285827190828) (lf 8191291218610912624696) (lf 7600842271574581174406)) (node (lf 11879686313) (lf 12080382004) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 8191183112428646236180) (lf 17114783975) (lf 17114783975))) (node (node (lf 270361) (lf 1089632) (lf 270361) (lf 270361)) (node (lf 94905178124558541550665770) (lf 8412679170193105797178) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 140750239850558) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 8191210135125922136086) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 1135032459483644004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 8043744299713359953998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893027) (lf 6936723446222775697420) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 738678306798600224) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 8191201133424225517600) (lf 548883)) (node (lf 30239724199971) (lf 12483543098) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489704943750) (lf 1144034160576036954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 8191210129628363997196) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3187075) (lf 7231979452087373643814) (lf 1006739467)) (node (lf 130304812884133) (lf 8412526041208705155118) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 1130491477466808342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007267) (lf 1153029266276384782) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 98965106982964) (lf 882809987549134910) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 981886979388424246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 792716001010728982) (lf 2089211) (lf 2089211))) (node (node (lf 1220749) (lf 17046757502) (lf 1220749) (lf 1220749)) (node (lf 139100906021045) (lf 119860592590926) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 17181728872) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 140748226035738) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3178841) (lf 6789149506826970382372) (lf 1597603)) (node (lf 7046766631) (lf 981902377114878038) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022407284762116108) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 5903633721598635327502) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270128132100) (lf 8925921287) (lf 7674692308155511570480) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 125356003328046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 124806381305882) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131109) (lf 792714901499101204) (lf 8121131109) (lf 8121131109))) (node (node (lf 3556941843) (lf 138547525812278) (lf 936857581124190278) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 1117004865827602486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794697) (lf 140754334122032) (lf 794697) (lf 794697)) (node (lf 14093884496544902398014) (lf 7010501420816051503126) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581619609750) (lf 1135020364855738446) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 140200551768223) (lf 126458467762266) (lf 140200551768223) (lf 140200551768223)) (node (lf 1099008066820260004) (lf 8191020978444014092300) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195173) (lf 96764002959386) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7010609514903689986084) (lf 1237127)) (node (lf 3959791659) (lf 7600869300864496861228) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 1130491476929937422) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 6125039686479826386958) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593105863934074886) (lf 117658348077063) (lf 140749300367408) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448521) (lf 1022413883174158368) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 1153011674492731412) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 13825064965) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280857) (lf 112162668904506) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034775) (lf 1130517868296405052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 1153018271696814102) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6936696424625011425292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 999907975236206618) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187975) (lf 3391851) (lf 7305703377987562766374) (lf 1187975)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 1022407285298987028) (lf 14027432077) (lf 14027432077)) (node (lf 1153052362329948336) (lf 7674638246268285353998) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 2214731791) (lf 95666571755566) (lf 7231979464182001549372) (lf 2214731791)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 679957) (lf 1022408385884373028) (lf 679957) (lf 679957)) (node (lf 8121147497) (lf 8191201126827155750932) (lf 8121147497) (lf 8121147497))) (node (node (lf 12416393367) (lf 15301640199) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 9298140900131284402234) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612319) (lf 1022439174357893188) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 1153029266813255702) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 1144040758250029158) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 9371909873022863589454) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 1153012773467504652) (lf 1007727) (lf 1007727)) (node (lf 3473723) (lf 747685506053357600) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 8191210140623480274976) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 14362591318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 598087) (lf 1144039658134208608) (lf 598087) (lf 598087)) (node (lf 9224444023323630321834) (lf 1153030365653811212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885804043) (lf 3416479) (lf 8191237165519779430438) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 95663954509870) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 1022424877619511318) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 140747018665998) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1116991671687872519) (lf 1153030369009254462) (lf 1543675923)) (node (lf 101716973740197) (lf 13825065014) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1022439172344627238) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 936831191234068502) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88521357582479) (lf 112159246516300) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058221) (lf 136353267253326) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 6493893502061884063756) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 999889283538255898) (lf 3326231) (lf 3326231)))) (node (node (node (lf 303109) (lf 3342681) (lf 8191102056431446442020) (lf 303109)) (node (lf 3825606697) (lf 119857371414618) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1022420478901846028) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 7010438366023221690382) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758472331) (lf 136348502523909) (lf 7674701315354766327856) (lf 13758472331)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 124807857881114) (lf 1712209) (lf 1712209)) (node (lf 1024117) (lf 81370839990292) (lf 1024117) (lf 1024117))) (node (node (lf 12147925139) (lf 12483354682) (lf 1153043564356943952) (lf 12147925139)) (node (lf 34638441930791) (lf 117654187327542) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 1153011674626949142) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 158331889188880) (lf 1026938371845161046) (lf 158331889188880) (lf 158331889188880)) (node (lf 1144019321196232862) (lf 15301640288) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 140749836845082) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204807) (lf 3457381) (lf 1153024869706203172) (lf 204807)) (node (lf 12550774955) (lf 9150395803058917769260) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 1022420479036063758) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 8191075022739054264334) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198713999) (lf 125354929872996) (lf 7674692312553558081592) (lf 113811198713999)) (node (lf 26941189365801) (lf 1116991671687888948) (lf 26941189365801) (lf 26941189365801)) (node (lf 941365585509941392) (lf 1022421579755667488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 8191102047635353419796) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 14362001413) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 12483035194) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 140752723607612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 1153022669743390742) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 136347495694343) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 720652913172807692) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522869) (lf 122052770775066) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3482023) (lf 6936804525309719674918) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 9371864818334892130348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480269) (lf 1022420479438716948) (lf 15906480269) (lf 15906480269)) (node (lf 958563) (lf 8191183109130111352846) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 11678048302) (lf 855787290273235004) (lf 3288473613)) (node (lf 12550840499) (lf 9298086853637220974644) (lf 12550840499) (lf 12550840499)) (node (lf 958485) (lf 1022421580024102948) (lf 958485) (lf 958485)) (node (lf 141303956283577) (lf 8191210134026410508308) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 50031738707979) (lf 15436144742) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004373065261226) (lf 9298185936127558189114) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 140202699514015) (lf 1022439174492110918) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326221) (lf 8191291199919214952470) (lf 3326221) (lf 3326221))) (node (node (lf 125905692598437) (lf 783720903766032428) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 1144027563506270286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 8191147079233580695564) (lf 811051) (lf 811051)) (node (lf 3244349) (lf 7010555469509138186272) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p36781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc04182f2a10719443a25037808e012481b90890b52420a948c64f0ba14a3e2be92328b6b167436585b4a51b0e64150485f90fe217a945c7170e360b0c1df45c58c861712944c7b1099d1db6446876d00e51ec641581c1100a1ec2932d26500e549a6039926903d9217642e889511414a1e0bb8092a50b0afc1135277838e49dc29e5275906e1e5644b8794a33747544234d9982fa3662441c89f11061a42605cc0b14ce0e2452a4c0b87160e345714c07838249d43cc478d91321e323bbc77723360b9a602d2730ed52ffe3d681c897ef047c0a44bf197e2155c2ac855b17ed2fc65f88bff0ac6302a5f8c5650ace2fc25fccbf90ad230125fecc070aba2ff25f7c55f0ac22fba941c565174d061e0c3877695472a8c5ed52819b0a2f6a93fc2f905f62b823f1c8950fc549f63628885912a2214348483b911a20ea93dc7a90f03225c3c05279838249de41d9275911a1eb26c2cd8516cd49ce44c87769b33045c0494d8587562cb2551c3ab075a2a8a692cd991a4a17046c252718232024a937c0c3053d273e3bb88990f2d27364e789cd012549b62b2856717e549ae03981ef24d31edc3b55265a4ca1db2933c83b24cb223441252638d3a1a5438047b9911a1ee2930c62b14e5497e174925d8caa0b5a92dd14f0d7e17c438f525989d20f4420751558732455292bc307060a47ba92ac7fb100e212a929c7170dde195c3a252518e260eac42a524f822e073a91ad2350e89493640387faa3ab21fc43346038c0647543fb51d18e260eac8e8524b881a173a454c8a90fe21cd638787350d120dba924d1771135491e27385570a814916356861ea4871c6c396869b06f547662cb91d8a4831b743218732a47f0434075523d87ee171243bc24f06c521d626984b69087210c43b8874a47712fc33847a1912e1e8291cc7af0edf1dbc03947eb911a1faa3f7c84f0fdd48de3198670a46b1a8c1bd487990f2180a919c6510e8548c631a8449242548be32a82d2a3e31bc43a1489d8e361abc182830723e2152a3b0c7611139478e388843b0c52478a916c2650c3d48ae21f922981ce12e2912c63f2449489e12f8399244b032414f48419156210239cc70f0e71488e38d826b070148864298592a43f18c43298670a43b192439c521b8ca21d2242ac6e10e6d1d963b28854a38701cc8e183528e4b18ac3928732a4331c6c1da874aa42f037417945298e3647a2291c5290d42148a90ac64b0e1e1b841d78734a427194c30f52118896111c01c520f8e1e1c7c3b1920d8e1e1b743218734a417165c2e452098c521ca635f87288e4b1d8c39252078e9e1d12902c2450b6d480e2cf85a3044d21d62a0868b0c051d9e3b388750c05480630182b310ee227c3e551ff8c06226c4558874a3fb18d48d6829b05d2089a424c765109147ee31491f98ace1c3c8fb871f11361d9c42088a922cd47de2b3843d0c921c3c33e86810e6645d42a051f5913e210a8f9c44f23e3113401c51ef888a110401c51ed8e6645d68ba884290cb219445751eb8b42168c01c51e989d215c42a551e78dbe15a4399481d90fe20728f2c63f2351478e4568761108622a43b3889b0e3e1a042a051e18e1e1cd28efc59d0d9e18dc2db51dd8b3a18ec8d44763a39622a2247c5970fe61fdc3b087630f96218c43c82b70b92123c3014865912a21928edc25905650d761ae8602a3b30fdc2e451d78c06211c8eac87f10f1474e06482a0a3a30bec1b747338e1e1cca8e7c8411156206a8e6c841239722ac44d47cf90fe1f3a8e4c7cf10fe22c2078c0f101de00b40438154a38f089432d8228a38b04a40a151c38fda1dbe43e876ea3830f24208433d808e09140eb820886670ccc34d833ca37f016412382bf0449061e44c87aa830b061c0078184a37b03f40df412d825a04ac358406780d6019c04c80b0a37700240058180a3730bfc1bd51b7885a10a481651b5808a05ec04951b38b3e172c30f51b183ae081a8d7c05b079e10fc20751ad848e091414d44a989520f3c20751ab83ba09b28d4c71b04be187a7fbcfe31fee08c47f74fe3846e08f47f151a7846609047fb519780b2465a8d2c241047a3f928d1c0590492024a8d0c23f069d467e12d863f233b110c30f519b91321f428ccc08b011201dc8cbc229006e104a28cc5190a261ac28cac32b06b61b2c104519386c20d64366833aa323062c0c8833aa31f227c43147b791321eda8c5c245231546360be81cea31701640eb8228a3130afc8c3c059048e08aa407c897101d46163b3918391361c9a8c0c7150c6e1b3c396517fa2fe1c9c44d87670fe222041b785ff0d2145fe2f785f30d220dbc8bec885112a1fd243dc81f0c061d9443d517b8cc212f28bcc6ed0a4145de45587f0a2eb1d844565173898610e42315149a292152a8b8c407007145662ca86c50c4e45628b7c2ff067545b60db82c3036945ae2ce85b4a2d31e644468784a2cf1c3c324843d0e661a1c2a05165a29621428b1c71909d215b4224854aa2c31b04315838d0e41457e456915d913e1fca8adc2f906dd45660f585aea2af1c3c42088430ece1d8444d88ad0e3e17b4399515584be0dfa8a9c70f0c96094c39a91518c0622b41aec89f10ed0d6e1ae808d06b5453e38884e50a8145361e4842f0d960faa8a5c8ab1151452627784f10071451e1e78416a28b157421c83f70929) (ReplayFast.packedGroup 6 0x202e44c880a8ffb22643fe47a391321e8a3abc8970ead202644b884c8f7f225c3df469191161a423d9c8890d211dce44386908ee3220434843c790120f1a0eac7b303a901ce3b980728ed71dc403947698ed601ca3afc76900e5006e3af801a8eb71d6c00d475d8eba006a3acc75900354b561ee86250d86119405682a103ca16ba90ec70f24390dbe389836e86e31c4c1b8471f8e1a1c7a39dc70f0e75150638885408a871c442a145ad8b2a16b22d7c5950b5d126e02d849aa56f015495b47c98e2e1f22841c717210548fe02a923ea523167c94852a189a64a828c2c6332309489e31f9226a4b3016c92c51558e36455292fc25b24bd486e38b921aa4671c5c91951f18e2e47c28e3c059238d48162ce9204a38b01148e251c180b647028f3c64923cd47a638c91e8a3731c6c8dc44a980b612a28d8c2452361089602c8224844f0164113422980b208a2116c0590459104e02d8412882f016c20b441180b61042207c05b081d105602d8414a28f016c8a347478e2e1d1a3a2c7170e891d2638b87488e871c5c3a1474b8e2e1d2a115c0590455081e023820687071c6c1c1454b8e32152a0f1c5a303c50f562d083d481db015407645d78b3e175a0aac05702a9055e02b815682b7015c0ad415980ae0562077c05501dd03a602a80e881d7015407540cb8086032a0a1c0450285054e02b81528b6f16742db45bb8b3a16ea2eac59f0ba9174e2cf85d28ba3167c2e845cf8b3e173a102c04704090836023820c8413011c104420b808e082a1f4c04907d10f9e02483e687db01241f643eb80920faa1f7c04907dd0dee38d837a86fb1c6c1be437f8e360dfa1c0c71b0701458638691608b7316742dc45bd8b3a16f2396c7150e594aee02a92ba96ef1c345bb4c1d8e1a3072946c047251916d631785b4a53b18d494e520380b2480a8a6c04922994b4e13c82751bd51d5e3ab801aa5a303a405392cf8152187a966c07302761e343b552cba1ae1be485752c9882616841e886b0a58f1ac409992bea58b186413582690d624b0e27584ed00714b0680d859122154afe30c8617015647aa95ed07521560d0c7a845c78c86171a95dc10f093e4ada24dc49b079e104295cc6970d3e1c0295bc0a901d52dde388871316ed3076388870f18394ad637686532497167c9254bfb97f6016c29144998872130c24c52b39d2a0aa484e52b18d961c025fdc6ed0a4614941e884108e1715842ad8bfa8e131c24349870aa54b112c07180aaa543194c21f84b8a53f2f4c1fb8baea51b01ec0148208a31f3a4c89084892239461632984d30ced460e32984d70ce11fee12b83ab23a21fec40392a48fe31c343f85097a2962162840c5970c8e1b94840503b84b20eb481d50818432171a81dc64b11531c3445448678d321c123edc7db062e0d2c38148438d7a188c38691828e4f1af431187218e1a1c822e4c59f256101d64c5870d009216d49318075253a17244ba890d11ce188c35e892512b224ec12b838b0e4e1f244c987f123a11f2637490828e4f0bec94e88e70716095c02485b512ea1af4311870d074e46122e4c075253a262c02485b5008e0c2c4ba88e7071a07ac94f807504ca498c2e487270d460e0a393c5c901020c2c041926300ea0d6413283830d361c0a2e4c07507622332247c87f0f9101d64c5870d009216d40228047091e1a5c2cf86ad00ea17244ba88fb127625f448686230d7a0cec19c8925070a0d2c1d482fb04321b9439383470fc622823f9c43d229d01d603a8083091e480c2cf807f0086011c47d897d0b9224344218393124a0bcc47382191a1a30e413b8cf68b93123c2cf897d11f601d4041920301020114023830b124a0d6410c8d0f18f20c4c67b448f931601242da804500ea0084023808324c6123c2e4872f210225d447d893b121a16543258259075a089449283bb25621b8417d897d0432425c81d85a90b8e218c433889f10fe1fcc3f291d1068e0e141a5833292b30e54421c045008e1b348b745c98e1a01242da80750042020c11292b1210225d447d8993127624944be85950c461ba4919908304b2191c37282190aaa0ee4947857f0aee25844ac896907ee10f4421918f0b9142060228047121a1b34950448f809216d403a802101060894958848f251a1cbc040830b01060d6403a8021044a011402383bb11f624ec492897d075a0864840528da51a25d2840d0811dba0c4c81d528d924a23ec4be821900ea020c0108225008e4a3447381eb2085123e040807f24c6123c4c986e92466420c0d481ce891f01d40418021044a4ac44c580490b6a498c95989930e1a1ba49199083074e0ee42bf897511f624ec492897d12b2188c1c4825922b6191c3728219091d1c8e3868722a2b709648ad52b3810601fc931928d05e6264c37492330ca2420c33b801d00464ad41ba861f0a8e4aca95ac04500860672959c49d08d21142958c6eb25214abe141861ea55b472c10782dd0565472e327867291531c848e588a8a5574aac87f482190fe2082955c5a921ed4aa62b28732a30b0dbc3f8d1850fe14a9e389825907520dba952c8b524194a36021804725194a8e022804725430bfc1ca833aa53f0e9482f529d8086011c174825b05394a6e3e787f6a2fb45f4348529984623482602cc0500e54a5e15e82c307054a560398c0501714a3612f928ca527)) (q (ReplayFast.packedGroup 6 0x4eec33a4a858c66134c3298a850ce94f3e0bb8360a79b4b0c29253cb8dba483443285c4a78b1a8c3578524950b2a1412793c52793021c1b053c5950a16fc31984d30ca64f149ddc24f087e1c5c39f873d09720b0c640851922fe120414280a10c3e03a49dc808f06c145fe217917e8a33093c02d843f276e101c200809302ee149434c86af0d564eec28c83eb09014f1e30f82bb077646a417953c5950a4ef29e1c28505e54f060e981eca77f0a2c10353bd8aa21d5228cc5190c3e12e41428c80a777016c2ce85b70a32187c35881d90972029c9614a858ea61d4437f86fd15094916064848099030b0c08682f2950b134c32986330cea16fc1d3837905d20bb464083e508022ebc5428bb11752354635e920e950b188c3158a84990310fc1bc82c309720aec127805b276e46d40498357248a0e941de857b277245fc30f8c8118162eba640cd5109fa3202922c43f0e36187c2d0859d07d610fc240819b24894ede024804309010de6127805b087e0eec1e0871b276e4ee430f91e506f20dd417992c900fe4da29dcc5a10d56104c2bd84b9035614929dbc24f0116023c17983590727097c1c993b585fe0e029d9c2bf267d4ec63708762a2cb1ce48b28592a48b1c6c1328661248a0e02994c38126520df29d7c25f06fd4eb635f8762a75705d40ac53a9821603ba9d3c13b274b1e343cb53a38cb2187a9d0c6d1072e0bfc396860d07014dde1329376a73f08f43b7539d8d6a1c8a9cdc6bf25c94de63129378a7331dec3c85397887611929cac6d70e6d4e4e3648700a7231a1c2fc8540a71f097c1cc837aa71b22cc45287390e6e17b433e871ea7171964925c6f324954e260f586c50b594e1e17b8884a70b0e2444453838c961ce299ec6bf0e45225e99e88970e594e0612d829ea6ff096c30f537d81fa02e29bdc65f07661d2a9bcc3dd0b5d4dde1ca91b8a6eb0e549ab537385fe4b148dc53718732097c31f91a926df1ab41c0536d8d024b629b5d2110c3d1d8e38f87630e6d4da69628380a63f196498f53678da645aa9b2c5fd0a814d8e0508038a6c318ac38f535f8dd6175a973c62925cd4d7610185b6a6b7086415953598b2e1b94442535785fe0df29aac64d23a54d4e135837ea6a31b04391534f8bde1c7a9a6c7ff26971e3c09d53498ee2226a91cd239037d4d1e3b68784a68b086484e53438d6a4b629a0c43f0b054cfe124822a912f18143068896a67b1a4c34d87450c2a0dea99dc5f50e654ce60be8360a66f0bfc19b52fb87324bea14bc2970c3d4cd60ba8152a6671e343b453318d7e4b648e6915aa65f198430f532d84be0dea995c2ff0d614ca613283c0a4cb499426653278c461af438f532583ee0a6a991c4e526214c8637585d4a63f1034259531d879a0f9a98dc6ef0cae1d0a98cc6c711094c4635f915797ee455c2a088ad26214c5e42988510ec2452c38f85ed0e654c568a58541262317e439945d58b9e1754302865b240a4c4411253138ec61c82988c1d70b6d4c3e1e4840ea05340bc81484891cc54c360bd8358a61713f47865309a3ea1502983c7010d9a0d62982c6bf25b10f9631c83e522d54c0e42487b2a5bf18dc96f53018252054a97fc17702a54bf635b85d90df54bee12f8380a5f30e541c052f7849e0d6297ac2d705b2098c11452f3846e1db2978c26506f53e4e2878f92a5df1dac3eb82e4a5db1764903c625240d4bae45691f522b546568ca9142a5d3143c7b852e7a39a1c82972c62b0e414b8e12182350b8d2fde8fa876117ed4b8608f814b0f2a1d7a96fc6cf22d54b763748742a5b710ec43c52d98c521c7a446c4c311194b5e35a92d18c524a3c8e6871ea52f043c07752958cba47c2947c4e7250b10ec2a0525b84960832923c6c90e0548f621e854085cf1dac3eb82e6a46b18a4907520787ba16aa8fec65d0e85474e1298870896b184c25a51958df243ca8bfc3c90825459e4248540a2b710ec8a747db8d8a1f6a8a4c03b25291c963868724a28b1c348bf4d9980aa4b425fbc70d24b522ae02c91fc913f1c648a448998dc648f244bc7172469225612691949127159c8b3488d8c8a45122e3c5970b8d219e350886691171c6c94b48898e26456a443c04f17ed17162cb85c491031c5c947487f80b24a1243ec24f1b3121e6388924690e705dc1ac40f180ae03c2437c63f23a521b638b920690ab1c3c42a45ab8b2a16aa09dc03d027507be01f81ee83e300fc0f841ed807e07b21efc04107bd02d601d80b4816f00ec05b40b1807602c2059c03b016502e601d80b88297013c0a54149809e05220a3c04f028d034602680d081ab013406a40d3809a034a06cc04d01b1035e02680d6843b014410e421b80a2086a10fc051043d0fee02983fa87fb014c1fe43f980a60fe21ffc05307fd1cde387873690b7227c42d477191561dc23adc87d0eb51f0e43e87c28f7721f43dd477b90fa1dea42bc87d10dd1f5643e87d48f0f21f43c3482790fa209a40ac87d1029204e446886c901b223440647c1911a1f023ccc88d0f311e3e446878e900f223440947df900e1f7a1e3c857078d20ce42b8832903f215c40f487190fe21e2427c89511251f7644a87dc905f22544174805900a21ca41fc805107d20ae402882a9033201440c484d909e21c2401c84f10051f5e42787d68f8b213c3e247bd909e1ef23acc8990eb1) (q (ReplayFast.packedGroup 6 0x223ea12888e841b093410654458b92472ca2082472889518e3c387a6a8c31b7c2739156a5cf4b9c947467ba6261cca33cc67b0c0a19e244cc5971131473638f91cd2479517e32e857f243151760198224a8b715bc3a5545982ee056244ec54b089e2272a2bc4e90a41515620686f30a414aa636f92a8a8a71db45ff449588721252a28c5290c3a0e0a985d30b2269513e8a59240a89b493445a91e0a897110c8f454498e9e1cb2a23c24b05e51f4612080ff05c202c493987d0a88b046c1795443a3c217ec1b7523ba4761182a20c64f0ce150fe4388772a87b217c423543b8b561184a1cc81f10c150de91e943590922294394543384ae0dbaa18c443089a0fa2448c2030c760a6a42dc85b112150be08c81cea85b452c8f0542b860604fc19b542985460a7c0fb82610071509e3508706a84b452c39954238d8250861c48720a6bb18ec9ae53738e364dcaa0fc6bf0e3d0536019802d029a4f32a0ec0f7037d506e18981eca747104c20791af274550660ab9417826204bc358537f887e19849bf5415802e003c24480d328270fe440c8788a823098c111865b05a5503ea01875e88ff1814309848088e311fc238861ea81b0c041ac540b860a09a41c0540982760d3c3f78792a80f170410e540582ee09241af47c78b8208741ff88190f8d500e3ca8146a80300ec080875ea7ff0ca40a153fd8da616f225dc8190f3d12d625a84baa7f7014c0278f7a8faf195c3a542e38ed61f5c17153f98b1a4042983c091011e4c1c1b053f7828e005410d53f5846e45229f9c65f076e1d22543c5390a5a2a1a9bfc63f26fd4fc609093c2a7df10843b6447988d611e430f530182e64c020a5c16b023e143c0a553ed88fa0f9a9f5c30306bd36360848d8ca7d3076c10453e7848a08929f2c13b001e02c29f1c7bd0ef94f86250851b081d4f7e23983e6a7bb003c05953db8f7a1e4a9e3c097278d4f669398782a74b04ec9d28148a7ab021c26f53d380f20204046825b04ce0814181803881ab025c06a53c781a64f1c3c153d1824e060c0a487990f494f1e93980b2a78702640588183277b1e843ba53bb8142042407547358e264ee443887f711621cd29dcc6850d1a4ede8f0915fa2be0dba9d9c4490aea152a8b8d2c3279a14840a89170a6e3092c104528b867649161268206a3cb045c8c651bf82c2316409387850f3205228bec71b0e2a3f8e6058af714f20e1c5b34d8d8142032a032c65309a618cc03286749aeb0eec07383bc9ab713a42924cf394ee0e2c5b24cd3871629b2634c5ed23c11a268be888886f31a241b740658ca6134c21f8379097212cc0328633049e04346408c6919a6187c12e93c7237e1cf42e893ba99a731a438a87170ea931a632984d3087e0de425c8065049e32048f282c30ea20eea3d8cd5b0b16355a1bcc0650c66134c329867506f206c4634437989a6194c31986750e7e019421f84b719a61bfc37e8cf306f21c6c1de93b3087e12dc2bd917f0f6212021bcc43f0c3e0aec1bc4cf3849e172415f82250776077438d861e99a7134c32986330cea019421f873f0eaa1c541278361010e4f1a64bc127028d31b607c80f72005316604e80d2950b041407d8e58905300f4020803f1da9019634f859f0b462a142698633087e4edc3298675049e01944148055190206c407181ab09664f348bf92449053194c2698633150a19d4032859f2766093c34f859d0b4610fc25b84b927721cfc2178481277e20a437a93bc9053134c21f8653096e167c34f93b9085e106425c84531fc501962ce85a1087e325c0328cd28a3310a46c540658906167c9d98c970a32093c2ce85a308a6044c9df8cf30dea20a4028918d00ca31b46788d8b1a1203ec0b78429007e3632032c051085a08dc2f48813109a20940328ce91a0a319c0b7803f01ee1daa032c4cd00d201946ba482999ee34646908c59047a10a407d85e9099a21344144cf38a3233ca6c6c23124c933ce127843f09721cfc2d1859d277e33cc3aa4d75a4ca03ec0828c5499e71ab434b835b077a0d841cb8ce582f60cea669c481085e0faa28cc69f0d4a167c21f84af021a0b0c28c80e922fe02842404c97849e10fc25b84b30586320439f9371077d2a162698633087e194c54284b709661cfc0d8867505860f02634c10d05864a2c6cc4a858b7e134c319843f0ca62a14281917f09024f0c9e886f50ea216d433a824f27664f5430f93d927a61ec621f8483097206bc0d48113049e114c06482f3054a1ec462bc425085a10a489847b198d21ec464b8cd319ca315c679804f02ca08dc02080fb268e035a634cceb1a3631a46ba8d8d02de014411b80f701ae01049a353d98e324a2c2c284b8a7ab10fc2df850322fe12049d9824f08a616842d18413277e10649ea84af1fc615342c24fe3890606bc0d48fe319d234646b98d051b16319c0b78051046e01042d480f727ad3f8e3d88cd119c633c47f18ccf192a315402880410b52059407d93d78ed621342f547b1820a05bc2c887b109994f562df8503049e10fc8bf848109724f4e0648c80a7a318cc269843f0b7e2a14281917f09024f4c2a893d10ea94f4e31984d30ca64f4a9e1c63309a610fc2df8a850a0645fc240865327a64f0c15d8674a7a7044c33a53c38c66134c21f85bf150a140c8bf84810ca619d412793c2a7a318cc26986530ea2) (ReplayFast.packedGroup 6 0x344248cc6ab0d5a093c1b1807902ee04cc8f548ab8d2e1ab41d19333051618f40cb833b0b3e1cb42a886190b4609bc177866f115624640ae816d02ce0d8c63e49198b3a16841f6891f2532533448c8c77191e321463c926b191124662ce85a107da247c94c934d0d2e1ab419d94fb29ee014448c831519ed247ea6c8d790846362a48cc59d0b3e014448f8919123a17646905299a9ba4a6468454fb8b3a16841f681051a0a35cc18a94baa9ef53343b5876f0f7a1e44a7b8315027600540f654f789fa3402a70c31527814d36a668d5d19fa31fc6a78d111aaa5374a6c816724d716a402881d3020a49aa999c59d0c7a0e8c2a885a107da1864a78826f0e3a0a7c14d80bd032e53dc99994e11a1a05bca7d8d4b191e09349a654fba99a53ec63e8c8518f231eca59842700a2040c18594fd8eda1ffc1c854fba69a093427e8d3ea69b16742d18209061653ec9a68121023e324aa7dc05723d604749a654f990060e42a7bc6190b3e168c8d6d1ad04515386a66859f0b4635746948d39197231fc6a7824102060934a5981670242109c185813b0f221dbc02882291a214cce356859d0b461a5c1a5833704124a3419e822f23d6047499994a998fe13f46a7533382da533499994f70622538463d8051085a52a2a7bc3910ffe1faca7ac6f906a54cce0b694cd1a6235e46478d2102060c4409d8051084a4ccaa79c109014203a2a78c04700860a829a6d34d072153be3b786f90fda0d4aa76cd5d0d5a16742d1869706160cd41c893bf100231343bd94eb81fa53a604c80b0a9cf16742d19370a9cb069c16d54e3a9c631fc1878c76a9c70c441898cfca9c334441888c78a9bf16446aa4ce586b633941b054dd847a08dc67b54db808200fc68054d98856109c6b9526983a649a2a6bc0fd020a311a9fac05127e9534ea668c891ae6311c68c8167084e03f4a6954d582ce534e028823729a31db43b4877927cb1e349f254cf88fa0fb2a66c03d00823212a65c329296553262c88d8aa98f02840764d0d9a1a34c41198d209a1b090411b8d0c99db531c676858b19d1531e2c8858d1b0d53162c88c8898e7321c2878c72a98702240438362a983023c0488362a97f320c27e8d62a97b03d43b754bb95e20f7457354b981fa026405894b7830e0702a5ad4030f5152ce2ce85a3233152c66a18d3f08ba30f2a57c5a919c552b60b08148a957014c0278ca0a953040c17354a78d3e1aac2cf85a10a4e14942508410a94b365c37c8d4ca947037425c54a189fa35eaa4fc4fd19c5527625293baa93716742d083eaa93321343b54d919b22164467a549788e6525621983e8a9270bbc339549186863252a02c11509bd4d763df875ea33309341044bf98e5e2fc45fc49eb9afe143c65349df8e9e48ca4e1c6d326b90cc602783311c912616302860d05ad16ce0ef8308895318ec8b543318952014c74c8985066238cc4e18e97229a0f244ec86d30b663a7a4e1c9c3066326140298e9909524714198832d0d9a1b4c7348e8113b23a5c74f86f90b5227aa4ecc3c907d526160298e99130a146c74e84a900a239cc2028431085e462c74f8e9b1d2e39a42c585a909fa38cc8e286d313b126160298e99130a023c21781571d2e04a44e1c4fd1c65261674f898502ae05dc74087090df2270c29689de930b12a401a81291c6626142d986d307d623022d9c4a900a239cca028e810df2247c27e83131d2e39a42d983ea930b014c74c914d118313f474b44a980a239cc25482490e12261474044a998de31c40298e9900a239cc2548e6302ea2304740919902ae00cca0b948f8b9a08a28ccc0511ce605d40298e9918e231bc4de81df045252141b048c18952398c0ba80511ce6014c74c8c7118de230408c8e9b2332146c74e858b12e146660ab91990b9a505a93bc449097123062548e6302ea23024c2c9851d3d23060288e7300a63a646388c6f118208a401981df137a055a460c0511ce6014c74c805718e231bc2e694851d3e505c37c81571182101404949bd8a2e147c35844a980a239cc0298e9918e231bc4de85170a3e1ac40ef84a90452092474f87011d02261637c89848953014c74c8c6f18e2147c28b86b10a0612a40288e730016017402f94851d3e49dc37c8e81280a0c2c1908e332917071c3d5878d027549de02e805f00c649da4dec0511ce6014c74c89bd0b7e1734a428e9f18de31c4a0b84a900a239cc0298e9900ba017c031806129163a0437c8157011e05cc71981c709fa1eb474b88130792179ca46c5a507d5522e0bb940502ae0c0c09886b0937b014473980531d3245fc74b948b231639a42dd8e9f0b5226f429889eaa917522c0bb8708a917055c0198709291309241145487825205cc0ab54858b9a1c02254c0511ce6014c74c8c7118de16442c68e9b1d3a10c425093e10a3612a420a8035006e172c0ab808d010e089426f86330ce60ae4a3651c582e647124bbc90f11d207ac4bb548383ae0812a40c2b120e951fe6f783451b7951f619e85d0a8f70c14134837aa8f3054c2948156a8ef18e41f185bca8eb18fc15054739c1e416c13b90b8a8e3044c08d8480a8df1bf437f86b087c318cc26d83e1090151b633686670c3d51ae02b8055037551a644e9467a8ca0e0a44ec6af1139519630e826904d6227aa1dc3dd28754c4627285672621509621f84d3263d)))) (q (q (ReplayFast.packedGroup 6 0x34a469580df217608f411b904720ea08141049551045208948e3863b2642096c1af829f0c3e023c23783e681bf007c019869301af08bc85d823720ea031e11491c70b9d007e117803301ae42ec11e9047003e1b2c3668208803f035c1178033217608dc83a82290dd6089411e9047003e34a4695812d01be081410495510c76096c2179541053e031c19540df9dc6035c1178033217608dc83a82290dd6089411e9047003e34a4695830b063e13b47d7955b00de01ac117811d006a0cac207848301be39d49a58c58803f035c1ab822f003e00cc69590bb047a08dc8239075112a081410495510452089431d825b2abe550206bc22f2aaa4f4c771933901ae3ff29e9c22f006634a4695817b025a0d7ca8e948f20e9035eaaa822f005a009c00f8033006a34a469580d72586551caae90750452089437990bb0d6208f49f58303208e0814104955127a618ec1f3955f853e11bc8d9555d846e42eaaa3c22f080a551a06bc06f00d600d4aab81c90f521e5406b955b885e556627e90b2aaaf16442c690b7217210c4250840eaaab55541ad40d7aa923d4408e80d72172142ca5640d7806a103c24195491ea201bc035822f023a00cca7c84a11cea42dc2c88147038e1ea43c080d7054a084c1129074aaab1a643498d291a560c7c823823d2175554e23e953b1bf1554610284a9041152d6a5a81beaa9308bcaa790ab02ee55241ac5271804e007c2199270aa9f090c85d554d847a411aa93d52702755526aa490baa6974d2c3c25549aa9204c41178d291a5608f41219047215605dc18f954b8dd60d82aa4c22f0066551e85d82372a8b08a483a554389fa0f9c8595541879210bc1f3553f88ea137aa9ec10108ba02caa9dc099016554e60c78ee2aa6f1bc42bc9508aa6b10741fc4c0782c2301c0a455338216073aa98c7ef0f3954be0c98df8aa5b09241ac552b812e03d406955298c5e19caa93c78d2a4b1eac0df47c98ea21f22a91c483094642d41e2851107f1548609481ab02a9547e00980b2aa3b08d411890ab0652411a9f7c05327dd0cae00f80270125007600e802501250c7e195831f0d614f9693993e4aa37013c91c48639106218c90555198dda1bac2095517863e0822196c14306420cb43585515879245fc20795138cb21742052c0a3014a187aa88c48d01a5543e15880d0a9070914a41550d8912034a253c3c50b820fea24fc49f094e187aa85c7a70ef602caa84c65d0e95541e35a8720a52b15e494a5505895612c430f42c7857a0b1c30f55038a1e0522235c11508d6029406553e3816e4f8c9e0550182420c4c09d45e3846a178aa7fc037041153f601f8165009e10b49cf52b782c2049c6038146895b12b495b54fb806203b2a7cc4af081d53de11881d303e153b612685b6a9c720543b7800707f1537605382bd01d9536621784af261d53561608227005e03b2a69c041084a1dbaa58c43327bd527e04e80d0a7eb143c655534d8b22311a999c5911ac949ae2c88cc0872318641c84d39945a285c1d58a1299932d7c1d58b2497cf093c4394919a9c633ec69c831518f922ae07b8c6690031d4c39643918542539c14f40b582d631d200bc3a30c7a1a5c39687530c7a1a5c1d1872d0c3216742d0826f0aa20fb400b80b50722338c4008197053e30d4455866f19d122ae22e8101017120061c880170b3a15442d083ed0fff527c63a43918c7a1a5c1d186190d5a064c0c782a1053e092ca739339066d02d600b863d07461864137871d0efa200c3ff880105420a7c12594e7016a4ce41c840b5861602d2400c19319611ffe3bc878f002e18f41d187ff032602f40cb8cdd18ea04844008cdb101b0c440b4813a90031864a7888012966246414d480198ea04843bc878f0d5a1a5c185833b03fa04ec0af93cf19291ffe3ff877d1006005c31e83a30c320a8414f8c350722092c99c47ff8efa200c31e83a30c3202b4150829f0496539c1c88329267206722eec15f023e051a1c8c63d0c320e8c14f82a129ce0c2c34b86ad002e09bc38e8337031e02d61c88cdc802f167431e8697074615442d083ed0c3253c4396859f0b4609bc38e933311560a8412594e7002e0ca409f80b51aba32e46a78c3f1a72010421380fd29d605b412187790eda01440258d11257e0b0411340b58c7a0e8c30c88ab05424ccca73871d0aa20c2c2ce85a107da09bc05a85dc8bc70cfc1a745dd997a310c07e8099072202c43bd8800816b1c7413783a32666167431e86970e5a186445582a10496539c2a880170652177418585a107da178c1c887ff10021ff43f5877b0f56167c2d1826f0cde0ba4113880d016a05b4121834f237a0cfc61c45e38e3a09bc1d193330c7a1a5c396861911560a84a7386ad25f60c2c3a7866f05d20e44400877b0bc620366198cc101fa117405c45e3877653ac62040b5987a52c407e809901691776a768cc8802f0c2c2ce85a107da49ac2cf85a304de19bc174891f044e005c6268d791b1603f422e85e2802f5334a6981050bba005c68a94d51909005e08285dd08ba005a2eecc2f1872059c2ee4017820a005c61785e3817253e43be40178b3e059c00b8c390bbb014411b94fc802f02e43bc878f101a04ec005801722920f7c2f185dd17cd49ae2cf859d0b420fb42d1826f1aba31fc6a78c3f084e059c07e866f05d23554113845d27ea) (ReplayFast.packedGroup 6 0x1e1462c950f092242c40d790b88297523c24182a31ea23ebc02991bf02523b8c01e8007003e53e47fe80f70eda1de43c2814aa9f3001ca69c08d0112073aa47c2a31ea2014c8df81291dc600f4003808d0112007c9ef801907f2203c3af80f7039e3ff29efd3df07fe170485d53df85463d447d7809d00a646fc0948ee3007a001c048801f023a00d4408880f0eb21d7c1e280fb01ea42cc85b8df9257b11d41f351bf85463d44094948e854705941514bff881e544c20942a385463eba195c097237d0a8e195850b2172143c85a8035000e0244281840f094242dc21494f91cea120c151804f028a007c08e8c590f0a1e643b68147007e411c126824525790cae1958ffd2a722ffc9e9c007012200d427e954308e642ca8dfc0f501652ffe85b8bff02be46fa9a5c6390b6d2ffe5ff91bf9dc60cac0c78ffc9a570f14a9a4bff807a013c00f8bff1a5655543b74d2b820237e49e9832b86563eba5ffc79b110d0cae08e94ad0f3620541958e7517fe42dc8df806d26964f7c69590b2a69703f49a58df8a7db074c10d53df894a548c85c534b800e0224048847709bd46fe5ff90b7009e058408e94ad0f36007c69590b300821dbc21390ba9a57001c048803527bd2ffe0278161023a52b43cd879724e6001c048801f006a041440390b327da37e493883e6900f0104211876e865703dc8df8483023a52b43cd8161009e001c0448091003e301c2c894d3216e42cc23984de8297027404480912ab242dc26f8453016611dc6fc4007a6962ffc7fe88071cea03dc00390b7029604a47a881611f5e013c00f811d006a0cac85a94b12166010421294d30ebe1e6c3c08d2aaa37120c207432b97fe3ff44038e7501ee001c85b814b02523d440b0804f003e0474a81841f0f361dbca69803b216637e408a832aa6972ffc7fe88071cea03dc00390b7029604a47a88161009e007c08e8431086642d4859950329a61e6a403c007216e052c0878807032e37e2403c14b065642cc0948f5117fe3ff40b0804f003e047401a80fd100e0704a69879b0292540c28195572169201e19590b3029604a47a88bff1ffa0584027801f29a61eba195c007216e052c219813d0655001e5ff8ffd029604a47a8811d020a546c02090b3000e164460385032695001ea8d8007217655545ff8ffd020a3ebc0198e752aba42d4aac84890f0a201caa283faaabb546c02090b3006a10bc1f3951b008242cc00f814b02523d445ff8ffd2aaa553c23e8df8aa37007c0a581291ea22ffc7fe95552a35556604e950caaab10ac85d554f8076546e08281612a3534ae62c81490906140c2074bff831e052e0a58bff02ea3b8c27e90b31a56014c02690b51cea10bc085832aa4e3114ca9d4d2b9dc604740a58faf17fe523c85d842d003e34ac01e876f0f2204ec185876924e600cc0c98df9013202c41378205208e0c4c43990aa97ff34ac85d948f1dc63ff493890b72ab2164401e801f2a9e10bc85a93ef17fd553e2c88faf006a550c99084531bf20264a5bd4b7016549c60ce8ee32ab23b8c01a92709a57052c771803509fa42cc6958ffd020a03f485b8df924e310cc9904d2b82ea49c4695549d820a03dc07e90b71cea37e4a00c1ad2939225627e90b3085e55049908473112a37e29f5c4310946103a0a5cee302965562151d54f086242dc082810101f63ff46fc8e75095e069c9dd414b9ea242ec216948f1dc650040a58ffd085a55549f582a2aaab013c01e801f086642dc082952f8b22514a9f5c42d007a007c01a95432642114c2398df9216e03f42c893ef104a1342151c42d2802013c01e801f023a00d485a842f2a824c842398df9216e03f49f585910ede42ac3c8883d027614f418582a2a803013c01e801f006a140c285850f217242d4217840f2a9e120c250876d216e2094296954308a6132a0a5d52f029642d42178f51009e42ec216948f1dc600f400f803527d642ac0be832b01e6042c3b48e7524e655529f5d0b5085e10b401e801f006a1be4aa183eb0b4a4fac23990b6a7d7013c08093d682973d4402790bb085a523c771801f006a4fac0a58795032637e4a0090b7086611ccaa153eba7d654baaadc81900e54fae01990bb1ea2523c77193eb044a556c08080f5216e39d493882cd02fa42c41a090aaaab7013c216803d003e1d7c3ca8886a7d73d4402790bb085a523c771803d003e047495e93eb24e20d6485b830b02024b32aa2c5bf0b825512aaad543012e554622980b2aa9f103c25094f9216e03ec73a55498f5e0702aa3c7790166547e22983e6aa3b02640808c052a79523e0b58ee2a7d705d40be92bca7a7064c7fe534b8a16143c85c94d921694c8627e954308fa42ca151c6f506b50a6614c860d054534ae85b81012a5d225608090b6838f11dca02401f803e553c85540df8b22071a06bd169028d007e1178033217608f4823801f040e18d406f8033217608f4823822f046e41d411291c706523b8c00f820704b60a7c01a8d291a5611c427e83ed216501c60e493e50f55007e019801f01ae1a4c038846f8c5e45aa038d0bb0066007c06b822f046e41d411486eb06c200cc00f822f217608dc83a82290b7e037caa4823d208e0ca4771830b216a3d44038806f00d6047401a808f07ce114c287847d1bf204ec3c58791101e1deca8f83fc81bf007c1178033006a)) (q (ReplayFast.packedGroup 6 0x1b6635c86d886e30dc42a155d784920b42aeac6e311091b662cb86d92b4107de18081f6aba7195c37785d0aba305ac00c41f784ba07da9bbc3b126ed4676319919ca70f1b6c9c355cf811a021c17955cd88721192ae5c113019557263168870ab8f093c17943cb879611429e4c08927915716132837eab87519444e8380ab8318741c055bf8706185430e874b2b7b1a842a555b78d860f74adb854389ca150aaddc6ed0a494b5642f881d25a9150e21d8542ab731dc442c55b7a87a16baadac24f06c156ce37585d083f707ec01c55a3a2d6568c1f355b187960f9aacdc3b12b3556be039882b099556b62db85bb085e0f2431c83e6ab5707942db440b80b6102c01c55a98c26152aad3c3d309e55696a4185b6a40b481411455a3812208142db55a18e22139444152298cc248a2984c26507620e0a954d2a909ce159498488acab3f18d433b559d84321f961a382b30f9e1f92992c25d2649566e13291b882ab04a40aa55998caa0ba4acbc6350ce516b631186bd0b5947ce357830323e6152aab6c05b2ad956561e8956c83ef07dc0f1559387260eeaac8c63504be0a6aac7c63110da1a4c396558d8bb24202956d2ad0b9151d612d86350c3d4dc631f947526e20a7a921c63d04be490a989d31323c1562ea119249270950ce17c8387286556261a686db0df5218e2cb8862a2e315ec8b853698e364da28a8c70f22a1552e048954aa7c708c49f1432d82f60cb2a71c05329c550de2ac9436a81305a4a0452c58e364b12964c05b25915136370944ca8ef0e7ca3b555f885a557a603c127180d561e0b081c0a82b03eca0a414d81020532ac1c16d28394ee62fa93b8aadb195cac15557808e555aa80c1692a01556607d9558aa1b03eca86551181f65442253c427094d54562179514aa070594a8154e184625382a6ac1612971524e08694d4a83718d4a4953c781ea4f1aa03c237280d4bf611d941a8b331b6497e41d58b3607521e3c599078d5486252956c818311140605517849a545a9e0c1732a41110611893c087c311041f043918c0e0e429ffc17b27fd22663228898ab0b18bca2053e188624f8206ac0f501a94efe12593be98db03ec6364a85820e2a12971c6dd25c5171e36e85c6910f057c44345c58dba1712440c6f1110121fe123887e90db194443654dd821a5372198c04d0661276621789d8a98f0424a6347d78dde1f5a987c42f261d126e218849aa38310bc8e051b1808e46c2a26c3ab289a4742ac1c6ef0b9d45462cb915124195276181949cab03495c1c0557f8e9e46029c0c2e9270155f692688a70e4546fe37491beaaf707340e58092a8ef1b4c101886f28ee098412e8039060604fc19d5579aa82173a1b8d25506e155de2f685f3276d55d61f48031019555ce1258204aae3220c3f08346a6970f9c9a583eaaadf10c42508414aadb06b494b556b8122023c112803302ad55a602781650ed94d9e1029367040d559e048808b0caa0bcaab2c1d303dd558e36585b6a59f043407694dd259d552e04784312a96173aab0c267059e4b3aaafc2432abb05c43b65557a362520c36983e4aaab18d433a55538c2a187425e5545830e46f2aa1d273065554e6154949eaa47181430a829aaa371f543d754f98dda14aa0a5c115029552761808038a7cf075c9f3548d879252c2a33c4a527bf043c26f53d38ca610fc995c6330c3d4c86314843b08c148ce3789082a37f1d4491950b78e364caa859c65f076e1d12855c633087e4a8483ac2c7021a36627d7c43908c13d4637688670a413b8e2d0859f0d561a7c29082d98862104206bcc59024e035a168c2d90c2a0b4245ac8b50e7137e6451885f0b5d2256357854528cd0306060826101550ffe32786748547060c3d0878a803f146c0aa40198ede20f429e40078032140c8df82a31ea204a4771803d1f5e001c048801f006a0ffc9e995430a5a42dc22993211bf20404a9d87790efe1db441580530996546c85a47c7a4e654ea00cc019216a0ffc8df82a31ea204a4771803d1f5e001c048801f006a1f1c85990ab048a41d402888952a861da422992732aa542ae3e390b3003242d41ff91bf05463d440948ee3007a3ebc0038091003e00d482388952a86114c23e8df92a761de43c7876d2a020144855824920e942ee31785b68b7318bc2dc47c785463d4409484fd1dc50ffe21690ba829711d406540198032108485d401985463d440948ee3000e052c83a8249215609148238313237e3ebc048801f006a54043c58791101e1eec1ff90b90f8e0fe400c83c5291a07c23e3c053000e02240168483092239d49ef80ea87ff0a8c7a881291dc646fc003814b20ea0914823824921563ebca8082a31ea204a4771803d003e014c8df87910ede52747fe81a329f1052e02991bf05463d440948ee3000e022400f811d005a052c73a93df01d603a424182a50f8e42ac85d85c107fe204440b878d0f8a213409d821f069a17a2a46d48d21651f1e0a58e75005a001c044805327be03a415280eb0906007c12690472176074c3e353dfa37e0a8c7a881291dc600f400f81ad033e42e47fe93df0ede1ebca47c58d03814f7e7fe82a31ea204a4771810527a642da0a5c2a31ea23ebc04e814b291e03dc7fe81a3034242e4858849105624f7c06c80192825523e1518f511f5e027402991bf02523b8c01e801f0eda) (q (ReplayFast.packedGroup 6 0x4a0c10792ed876a288a4b7c7b3250625cc4b7820f0dea1d5439f95c283f71b4c0fd5283a5060e14b488b5f05f6083c1d386b907460e845388aef069a50cc3fa87dd062e07940f591df177d4a0eb4c969123022efc2ca928316be0bec38986db0d7215445c49697176613944428771108a21648ad92ed0aaa4c6c5e05699ad221d3c94156978a9e5a465e28b5f05f6083c1d3836b14e24a0c38986db0d72288c1db8ab52d222ecc272934911122efc4e18aeead230edc55a8259074e0dac53887130a9a2e24444862925b22bbc44d89c3177e16549a4967909c24ecc5cc528396be083c1dd9691250659eab48c20f0dea2f143aa9690ad2b55dc989569389ca31a2b48c2fb074e0dacacc8a70a3a3226c2fd917723a15a3612c87f0ac7b009cb4655bd8ae61124ade963c8fe31fc41b7542d8c9e54a2634cc690bde17d4a16871ead1f1f7418b568d80f2050a8ebc5970c8e475ab45c24f23694d262ca9349264d5a2620383d4ad030c1c1be567380ae01540d955a58d265692a2ac62f28a9556e1d79646aa6b556ca9a544d84ae5132a91c24d2a46506ab08c2190fea1f8c1a355f1915e1ceaa2ad6110ba54d9631886cf22d50716450889b110a21049b241c3838601a40e25243a82e056a90fc17702ad35be274856d28a9225e2b795f086d7095c1c5966b24920dba107c36b041e1ece29f967a841f225c5e3820f17661394388968106d62c9436d86b9073a1544b44924323022e245388bbf087618b42ca83dd0f66212440f965108c22e6425f921e912f083cb40836b073a225a107cd6f041e59ca6b7cd6f178e5a041b58b25075e2ad49b9c2651a770e741bf420f97665a041b596890dea35bc5e384e50e225a041b58b250db625cc4b786b90db22f04379937315de0d6c1a68d3b041e55c2b44c39d05ea0df2b43c71304ae5a0e21c95c8ad035a0c5af9681250713945928bc707560bec36d86b90db22f04b43856717324e2c941568785f61c4cb42d251115e22142fa964ea5db1ae497656839766153c1b54d6f8e9e0dae4b9896f06d65a0c2aa94692d0615541b58bc52d022f1c59286db17664c445cc8a231ade0ebc55a826501ce0dfc0ca81b89adf5a045e38bb309ca2f141b586f50eaa2c9436d86b91ade31a49ba82f715dd5a0e1b58bc52d022f1c59286db12e625bc9918bb3144659cca28c571113a51421b5cbc52d022f1c37a8755164a1b6c35c8b5f05f60eac6b7967306d62ecc2728c6886d72f145118d6f0e1a15348b191e91f9e2e245cc84370c524b64324931311460dac4384c698e1a220c44288ad114231a2b40d6730de259742be8a22a6e71b441cb9372ac9f1c4439988af2c9e22b29dbc3ad0c9609649db567f910a21142a0567d8da20e84396567b8a9e2ecab3cc64d08721d9aafcc43d2bf159de30a829eaceb18d414e4c6998d21c7ab39c531174d59c6227854aacdf18d414f566d8c86482a51cc565147159ae1c5939a91130e24444566987da10d2a49c2472925599e08580eaaa7303e4a9c5665a2221be487156638c3a113422794f100715986309965aacbf1bc435841fb8b6e07eab2ec6510e955706ae08528acb713a42b7854aacb30bfc97c93290c3a14a239ac64908721cd2a2dc6f128b505560b98154a2a3190c8a85657a5d61cdaabcc64b262545ae327916aa403165c3238219240147b68f6915aa2d755e48b5523b8c4a0f7421d86510c62277c2aa915b108e207491d56559092456ab29c219241559462b387f2ac9f22148fa9364ac9b194c26986748d231c3c348564b8aca4c8ab24c0e72541591e32591e0ac8b192ca16d42d113555f63b08722a33f1c6432a919ea77345d491e46918bfe1a44442924d115e510a36cd20d0db222b22ffc5ff27712226abe88889467292451f8567146548b632a922cac87441427e8efaa8eb1954a3a56418a4a148c2758410ac7f091c17955e78a4a148c35386ab09da13ac02d95e6ac7b15cc8fe563b8afa13ca3a3c57d0e8d58e61da8748a3e315bc8f855bf8aee0ed4adf56378de215f490c5635873e58baaf3d5e70c3d48ae328857f09a648aab19c4d32c6310fc240562f85d2096c912562d88660fba5f0c62917c14e9e08f815f274d4bc61db857f2a1121ee20585ce87370e6c99643b387664bc232fc87b1f5d16f6378865f0b7958ae2be874aac3f15fc3eb45bd8afa587a2dbc049008e16f20fdc1fb0b6d58a61da9374ac4f06f40ce5625876a4552b11c5590fe5588632f961f876e1d2ab0ec0770071586e0bd8142ac33099497c56178b2e191421e8870841f083c9484be98bb22fa2b0ac6550781584e0bb8876ac2355048b554d182025342b07d1f32c1b185c358560b8dda1b3417f92c525f147ce18091f2ac13527435856078d7e1c3427195d487bf16a41ef54278d32509a97cc2ff25f15816215876cac070f747d7560184ca0ec41bf55ff8dd6173aafec69b0d461c1aafdc43910e157e63268870abef016402d85d6abeb187414e47c384361f0c3cd55f38122089aaf8c6f128ad49ee93d81c0a96f026407e94b6a74f4e9c0a355ef824204eaa45c12102ce522aaf6c03d00821402af5c56b1012208aaf4c3a70fad57562cb95d48ebb1f143ae55e784ce098c01c55e5889248a2af1c6fd065957863279554abbf50e49cb55dd8b2e191443855db89d21ac2aecc3e322d5) (ReplayFast.packedGroup 6 0x2b1e3668bac8da31a6436893b32e551b463668bb90da21b34b9097232e8a1b4cb9d872715561954451881d2e0e188c34c854d158e152c3058437159a2f741ee96d708c12b36451881d2d762e3a563c5710c462b1c2968bf4958f226c8a588a3103a5aec8f38bde95575c94b9086d32e465d14b9d87271136452c31186cd0d661a645689241158e2aac5a38b3b28c22b549c58acc958f40ec55d4aab96762aac563921d16eb0e9c9ba4b3b8c961ce41d3973695a35c8436997232e8a5cec393889b2296188c36686b30d3215842ad8ad1242a40ec59d8b47a7662d1c5ba4ad195a24ecc563573bae425c8cba286d30c461b34ba3941f1136452cba48abb16ca192c1d68739241a15842af8bd12e762e7aba4d7470d9a2d94b9097070d9a1b441c587552b3229daba3c3852e421b4c3119745283e226c8a586cd2e4a580455d921516555d16366970717b147461c591d0ae870eb439c42738c0209ca9c6d14f10924e325a3c3952c022d1c90a8ad086f31ce439b85fb06f15c9e27e8ef2ae0f5c1c36997210c461c342ca86cd0d265d0cb938a290aee588455d941f0c9a096445195fb0a9a2e3ab93d7272e55197e1ee865eae875c9c3668bb90d9a1a64b8a8b9eae0f5cfc366972717725c1c3668bc32e8314b45d6573f8d9a2d92b93d7270d9a5c8436986230d665c6c5e1573d84b257e2b93c4e52e4e1b34b90870d0da61acc349932711425c94a2f8b2b16ca0bec9a493590dce2f44b9dd38b17595ce699388a3103a0f74998858b26415cde9ba8b64ae6b023c0e757338dc21ceab98c4e507ba1402955d2ab20ad5cbe2b3921c88cb10ec272862507ba1c3c2ca96ff22b6211c422885f103a21c4417920708ca11843218501047a10ac080816b2931577e1ee95df26f15cb63dd87ec982714b4609572b8d9a2ee2b94c6e116555a163709684ac971b7cb2557278d9a2e7ab92c6cd14515c8e3668bc2ae431b343688bd6ae3f1c342ca95f911464c9ab8ec4e50c464732b8dc4e52e3547f62bf91fcae3715648e657198242549e0b395268da71b343699717a7722f2ab8ac5732e1d5c4e37091d0ae2319548ce570f8892152ab83c56f2e0d5c3602980512c655c2e203852aae13194490c57078d361a641ca83810c3a152ab82c63324595c0e32485670e655be621e96f884e709cc23257018dd24ac2a4cd4990bd15bfe8ad943d26f15bf63768706adf7478c9c6873710921a1c976526f8c6a49bab7cc64925515bde374874d23f95bd636b8732ade7156c99156f185ee1b1c44151ed8ab647b2b77c55b2ddb1ce4b75cbf711592c5625984b701ce1612589cb1516250ae612381dd0572089258ad38b16295ba6374874aa4d308c493453f78f321f049fb56e7812e0342b72c15902a61bb4a0b56e39dd213f486456e187325802b6fd02509fa3b32b6ed20707ba577ab6dc21917a9437e2c590deadb31d6c3d38180a4af18cc98486ad24ae48b2b47d161071a07acb4788a0adaf12fc3aa8670adab14e45e3532f84ca4cbab69c4e70ac648f2b68cc0529d55b3e21d8870ad9b477ca4185d0abb30e2457c552385de548a916c71b24590f7e21383de8c7318e4aec519d8e324672a30c55b28c1505620e9414829b01e40a6566d8c5e0ffa2b4c6df0ad14de63619378ac671b74b3647478de21d1aaf2c6332c65481e3619206ab1f15d4af255178e9e563a0edc1db2a2d503e028940ea71318cc339485b8c4e17649c4885b0b315b2e31296baad93095c529561185f6584495356c781520f2a503c3a9140d5b1634989de8bdf13940e287210bde17c4b3f56c389a612caad6d3e72b595b060ee822cad7f153c5d242bf857e58fa2dbc6370b6d5af60418047008a02041b08332ad770f747d756b9914620747d7517b81ce45ea32fc4390cbd3ebe2618faead6f492495356b5813a4f42b59c34d15295ac64209622a54f0bec95353a5823e4e92b57c25906dd5ab617483baa5071bcc94156ab85d20b52b54cb970ab62e62b53c2e92aa95a9616a83baad47097411256a187920fa2a72c1a929c95a7e32984b6ad071924b41449589861252a8dd51b037d4dae329936aad3b156c3b155fb8c5257eab4dc5950c4a5a66389864b04b221c2b4bd68f0fe9562635d9588ad0b0bec389855b09ca5a12b4ac56124395a460819238a77314e410752eba5d61cea925d24b0ace4ee2a2ac64f28a95986216876c9807478490686491805595e12d865505d20b4aaadc65505a94bb62ad9284a5071034295524b8c92159c39d45698c9215a439d47b38c961eca8e8c2fb075655dc39091d12d292b2630586130ce50a36140828d0c3d1ece3248ac88ba7193c2e946d98de6193c20285ce8b371924b4342fd8b360bf43b8420f964a083c94192ed24964a0c1ce87b3176613945e3870f24961b6494186db041e1ae48c08bbf144616541d88ab52ab622bc9c393a115dd1ece3d9924aa3e359848f855c984be0bca925d24b2d222f1a925cbc525061b6c10786b924962e2496c889b2296556c55a83b11445492e36c86db249615345d9524ba6222e644b7c65309a648da36cd2830db20e74b4b46d9a506083c976969712de2ecc5e386db041e4a0c51183b1156a556c458864b0e220e9c2a88b892cae10ec2b28567174e2e64329924b1782165c36c82f507024bec12895c914e15a5e37a87552d23))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec435c2fd0b822f5227dc60f0c0e093c33a809100fe13d45f480bb0b3e16840578413064e4714a5344f58b3e168ca4440af8b3e2f54a5086ab017601fc27a85db046e014430b84fb0aa6152c0cd8195295e21ac047809108620d64185839f178e05bca66926b298a048409d8a7b17261e4454780af0edd21ae2cf85a1082615b420844fb8c2e181c2cf85a1262610c4269841089eb1cac05d42fd9ae216a468140bb8d3e183c3038697017619cc38095b502f6528205dc939299602ec3a986f500fe16742cf915f084e4a2c6158cfd047a16a427a84fb184a2d3c61385eb0e461b9443588a111361edc9ac82fd05ee07c2945d15f127201fc30c8607251619bc14d8a7b032e52a413c827b19f14a2e945819729531674bb18c36a517185c30c8607015a0a842408a7b04f65e2c5c9515f927218643038d011a9e065c1509783188524e603f86ad0b3a1a5c49c833b29522f3c63b8d01190a0c5457c4c778b522fae27e8c76927301fc2ce859f0b46462ca59824d0616081c49c866f277e247c30b860709022a3c8af8beb1909457e13794cd17d634546b98051046e05aca684bebaf265d92547cc43151b13f461749398b46167412682070c32489405d87532eca07945ed915f172502ee356859d0b461a5c1ad8755002e4a2c03f875506b605ec19481972b6a2a3c546407f9af202ec03f808f127202ec03f808f06b235e45f596ab06525e62b55c59f0b4608a469086190c0e0a6c17496da97d7357405d807f011e1ab42ce85a3040e34248c98a7b04f6065c62640bb8c32181c126824f1a1234c405d8d5d053609d453d40bb9af20664bcc407f9af201fc05d8beb12735d3cbcc40bb8b3e168c1148d21127202ec5f5c17b2f3102ee05d83589273183c30c859f00aa5aac49c40bb8c0e1864a78860f01260bc4aaa8beb053501febcd817b2e9e0d6402285a30b3a081c03f8997012501fe6ae8d09027e01fc05d9794af3735e4bccc4fd191d24e649c89f704322422bcbc69f0d2e1c041ad5795af063132bc9c3dd17255e46a578cf0adab5b545ec56dbadb62afa63fc4fd18fd324627e8c90a6df18649b756dbadb62cbabc7c1a523195e365b483a9165d2a462ce85a32ebd2a3e2cf8017151e16742d0855115220fb41ee8d2d188609e46a74a8d802e1674546978d19f230dc13c872b19f95e3600b859d151a5e3461d82750e5630fabc6c27704f61cac694578b9a0a30dc22e8d00af13335c13a8cdcaf0f2f6cbc2d5d916d15e0e13d8a7aaf03183c3038674aeff30fc6a7845d1aa95286a508c90ac3b30d466b8277199d01fe2d185a100fe587265bccb3196e09dc61955d5abaa2282bbec0bd05415dee1c183a4aef308ec11f8cf8aeef1a7c34b870697d7011c30c8607053e07f408a809297d333dc2d48d1495232fa45f54a8f9522176454754afa95e333abbac18b257d537ea6f8cdcaee70be41c48316aee30be43b84c7b98f613f4696576f810a01f434f86ab0d5a1a9434b818f258d5db60d081ceaed71a7c35586ad0d4a1a5c0d092c6aed3167c5ea57678aae2ef2bb2c59d179d5d8e2d48bceaec316742d182892ebf092c10356d199c6310c65e80fd02ce5b42baecd031b0216a46b8575b8c1a1854339575981fa5d5e0b381beaeab10ec21e8b82aea7045cae35633a4822194b195751841e2f0aba7c32706b15d3674d849122715d2e89f913b09123a72adfc6f109d256fab92c4492e494db69208b62a50b47d43b0936d250921d6329805b00aa10fc43a56f58c925bd224ec6530c1612743385217a452485aba4d22923b245eaba3c035081d56fe02b805b0a5540762c5901cab5356fc35186af2b515d16283850f1f095cfe0b293d0acb7596c309945aa33710f443c919b0dc557e638894370d1657e2aeac4e72ba94a6e323929aae770e2c12b83ad2e6f192c454572b90821a2c91e537387624dcaa27d44f11355c9632e84bc8b8f483443285c6a3b310c420946838d061c82371c6e323b1582636687190c2e113cb045723831e0ceab06c7192c1a152ab07c6cd0e3213a42b786f12c1e596a348c4e30dbe1a42b90c6dd0e7507ee27784f10c1607eab08c6e52c214c662729318ae0f112c07184bcaba30404ae8514591361ca2346c68b0cfe1a143469144968f2d1c44d515fa60a21749bc48a991525c1c341915eae0f478433e88a8a8871b84a2156d78c6259f294dc3a9254e086494d82b2ad2f0be49c283890d825a5ab61c6cd27ce08941248334ad370c141348382a6731b3419d8337049a4ce28ecc64523b1576e36e867aab5b139c2b286df22ad528e3118d5098431c64aed468f8d1e1a042fd85ed0fe130569dc8c210a5a3052934c4d529452ff65f88bfc83f7113c0fd45d58baa56b42e845e1887e5b0a2d5c05124d10f6e1ed85e10b5548de3289236ab5356a43a55249a4921c9a9c0c38b14f54d7631a9380a62b0764136531383361202944c6710ce6046c26f503b821a0b04b1f45c58bb217125eec3ad17b92f7e1d68ab097bb0ebc5884b47a296485259dc3af26252b5632984b28b5b08ec2d64ad190824c52566d62322ea5c0a366d3b90d992b1e0b7810525112aae20384b28da710e4b4d46d1a6ba087a366d72515565c8436997232e8a5cec393889b2296188c36686b326ee5cfc36891f928c2156c9209251158e2e7c366938b16a1) (ReplayFast.packedGroup 6 0x53ac6b88d2d1af719bc6bd5191997a048492283510f1a4d1c671816702760c2ca598d012f42464411e8d78a48b0144922534782d65df409083510f1a04ec185831529663402945c16b027546461478cbd02420d443c68ce302ce04ec18591911a5a19bcbcb519199c6059c65e803d02061db43c2919118c6527c154924589ea34528c8c03d19c6059c081876d0f5a010c14781350d561ab42d185a100aa028401c81332802523c6bb428f826a00f435586ad0b46168448f84f51a2a0144532828f1a5a08cc8c88ce302ce49146b19347054a0aa4631805529b6010c08480a100724a2c07454dba32213d468a828f1a5a08cc028891f007a310c6b896d0a68f247c97752458466014415392eea3230a3c696835114ca49ccbb493471ae316742d1826f04ee4914680428f86a21edc27a8d1514ca49cc8c88c63051e310c04b94db19c602c41378a911ae23402a6dd19118c60a3c621809706a213d468a8a6500a2247c6b99273007a059cbb18d01065608c43b687ad0f0a034c26181c0851f4644631824f09ea34545328051123e00f42ce85a3277e044c680823129b60a3c1798cbd054a02740c88ce302ce1db43c280d0a9b7168c2ce93bf1a020d443c68d4f062a064c65e8ce3299b0484bb2519186a229943c68055299a34048c88ce302ce536c02180a123d604740cd8d4f2d570c5409d54db807a13d468a8a65299a3404118891f00a2464467181670eda1eb48de8c42a99b093c1a892730b3a168c10393bf04de310c9a3d4e9197946461a887b709ea34546808193188635c60ca8d4f04f65382532cd7302020414621819319c50d4627a8797026a00f468a805114ca327c0af835123221da46b88d73020253346214d7194ca327c08f93470f2e10c46b854cd8d5a16742d18107020a34b4671824f277e06440be9192a68f299464f8797023e1a7c35686a50b3e1a5ca5392c91ae3540c6b85191993e167c2d084191af210846b884130a06221a579c0f52dcd299668a8a651a5a08cc0bb8051007a35e4216816b0ed203cc08180f919c6318c56fc19f039d29966bd824f02ee3454028803d2f4235e41ac823702d61da4532866f1ae52996356859d0b461a5c082810119c6310c9df91908fcf04043b44351846e35e20c6c051046e1da2002c117000a0d0c19f8c9f2f3a358a002c0050df235e2002c7e706961a7c34b80050e0e34041a586ad0b3a1a5c5a68af305de29940f58adf031a0cd2002c7e71a02074c08b8005054a08d4179826f2f060d44b9681ec95e734041a586ad0d2e321419c831315bd1f9e11a80510b3a168c9df94e718860c2c1a887ed1af600ec3378d73123e04043b740059af61f9c002815d02da058c6718c9f00ae04a4b55819f249d00166bc8af30b3a167c5938b290bb219bc0024af3a99a1f9c022823500a2185c30c859d0b460d0c19f8c9f1ac6015c094930123d65e2c0d580ab19c6318c65e93bf02da2bcca4f94db268d00166b9834b0d5a16742d186972f2a0c2c00281050202338c62193bf03220cd2a66cd7b0cde247a3f3d7a10fcd2bce07b80fd18c6310c0d582c3014203cc07447e7af3e338c1a5979b0fce0cfc6b18c851a020c4c3568697067205a4a66823500a216742cf8a9515e22bcc1618c6301ee1dbc3f683530bb235e2bd0c42d1af15e7e1a5979b0fce0cfc6b18343193e045cbcec1752ed95e6e35686972ec20cdca7347e7990a05a411a8d0103a60c4c10d87bf0fce0d3abcac23529ce34040e9821b0f7e1f9cbca8ce32f065e6c6428169069d5e6ea7397952f33063c67157959ae604140b68d0103a6536c11a805104361efc48f875ea59b047c96657838616539c68083132f05001611a805106a21f9c3f687bf04360014bc9c91f0edd5e2e1a1833f193e358c0ba81a102a55e0e1878c85031a353abbec1911a9d5dd60d2924eaed3064c621576582ce04eabb1ca9104de02c2ba7c27b08815c8e16d949705ad546e081951b05c1316e07b810318b55b6e30c86072ef95aae0229774a9a3015402c82daa9530d1464e5333a666337aa4bc59f0b46091c1144a8f951e336aa48c6ad26111fc617d82570fe14a2e0d58132a2bf03dc61380d09bf303dca4f8c278f022f963d481be80ff5b5403f9776951f524466849e3811e02441b044fb811e02441ac407f89f601fc2ce85a10aa20fb2435cc271af920965f28ce689f72f6c03f859d13b213ea28cc42d0a3113eebb4886b09ea01fc6158c27151e154c307860700fe30ac33a824f09ea309ca4d808f06b22a3c20f805309f64a641eb86ad0b3a1a5c229882517ca0654b9148258b2204144f18824985716742d09496984f362c2e08d18983f16742d0854d07d92a3e27d84f50c1e1ab43038697097e19d41278a8f0b222f940be81952e460d625f2ccd10b8233c2547c07f0b3a16845478b4f88a60fb2547c54d17c921ae03f859d0b420fb42a6807f293610cc6be85a10b3a0fb423e8c450202114c27d8d03007e13d468b80511b0210b494c83d7104a022c2c8858b19ce35fc8c681a3034e5dba412c6bf183e305c268932709ca2094450876d105e05ac28044fb849a168c2ce8207002e079403f83d72eca2f6c05dc6230d7a37e4993407f817601fc057c325296501fe2ce8bcf0b3e01fc27a8be9017613ec49c80af10d524e60bd974e89f701fc27a8be90b3e)) (q (ReplayFast.packedGroup 6 0x6840d1815118c231ac3a5836717e2121c5b643db800a295c1478c5518565e04674859d0b420f6c08094cf18690f6e1ed8ccf0db633445a78cf119d210ac11e803f00aa012430c86ad0b4616846b98c35014200e408e8129192a0594a0783450686337c66d82c3049e05ec49c95b5298e0e043a88d749ae733440288cb119e233a42158ccf047a00fc2ce85a1013235cc3b492731aef55441f64d7399620264668817102ca336c64a8d7108a64714185832727c609ec66e4d718b3a16841f64b4f99e233a42158c751ac630d4080978102d60f6c66786db19a20144678823d007e16742d0876924e632c45a7953a9ac716842ce94ce87b733c41ed8cdb048630ac674842b0b3a168c2d081712f024efc5488c3504de0fb44ec810108a6339c029914887b733c46158ce90b3a168c2d0824d2966532c103830b064a31d40b594cf007a09bc21586190c0e30d414f810127ca06341ed8cd0990b1aac3568c849a9f1aac35681cf190b067c0994a579a9e21fe303860f0ce10a3e002887f14ae0014a4d84330b3e120c8e0828f190a023c045807d019a063c00280490d3e1aac35686a50d2e073c0d18193258d353e615800499730eac03f4aff82be4e9257ec4830ac228ca52bc59f09064704673848915fd21fe002887f14ae34fc6734a57800a30ac00281931a7e36042ce85a107da2b9421586170c1e033425b80fb14ad2b962ce89d91af921fe0028ae515fe063c615861707e2183c06684b70c32167c43f8d652f02525c4358d1905b60ac4562487f9912185c30780cd096e1ab42cf85a30d2e5e0443f886b1972350cbcd8d0506720c4c57e4cb98b3e26cc08b804903265dac8c64c05883e557257fcc2b19d12b96002841d15ca03ec2ce85a107da114c23e8c35012e02cc3bf882b09992b96002861707e2183c06684bf096e107407d859d0b42064c1f68a57819a18640ca86170156307c0c780490b4616842298551293601f4045808f01225dbc01c8ae514ae4f1c6174ae588a61a7c3078619244a493cbb6815103461d2c9e38bf900fd295e01e804d0b3a168c1038a57197230fc6ae8cfd013a02cc0b5823d1809295e34b86ad067618641c08a57062a4f1c61b4a5795ca2bfc1c58a5697f3311c624858b17f134fe2ce89d8925f0d0c4974d2d8d7a5182650c7992a05327e03f869f0d56167c8e0852b17e22fbe5f78bf8990b361c2448d7e93d727ac283850b19410a3e24684911af904969ec80b0800b00146428045051e327c680812502e604a40cb92bf035a054a68ac0fd180d340634f86ab19c7015c02d8526997b049c0a44c9f800a321464f81550249327e1478005190a011430b8619024a015c09481ad23d6065c0554125993e32f40028c85031e04946714c4380aa4d8a5f2c79517c904960b08005190a06640cb8d4f188603f409294eb18c749cca924a65825247aa52ec69f0d56161c2c08a5b835a149a147c28f1aee0014642858d2f310a3e0028c850332063c0cb8cbd1a9e338c621816f051d1fbe2cf85a123b10a5693994e8851f52e4092c26f04f609e46808a911a59048e9dc853c800b00141478d3f026a08fc11d8d2d2f363402002c123051e34fc0b48005193e047c3f78c43052a04ec5328124852b0a3c69f859d0b460c2c18983111a02353c14a820a8fdf001464f811f024635cc1478d3f02d204d430786070202049409d83131a025e6c33a4125809e0a3c69f8169007a5e4c3c84005824635cc00281250f2210a41478d3f02d200f42ce85a314b634b43f78d01197a048409d830b06220cf41058d4f1a2a35e41378295031a310c93981ec8fdf04943c8828f0fde34fa52dc28f1a7e04d4bcd8d010fdf540465e4005851e34fc0b480f3020e03ec08081051a5a318c6218ce3000a02840cf8d15058203a2092c12314ca049236dc24707b70b049014125807a048c6b98429051e34fc0b4876f00a234541478d3f0b3a049419e8d010626243a092c1350d5a167c34b918b0671048e1478d3f02d204d4356859f0d2e32f4090812506160ce409d979b0f1634b43c0812318c6462ca9c8d148247043c65e8121051e34fc0b48125061604ec3c987ef026a1ab434b83390246167ca04918b1a2a178c1a18d63193e0f6cbce8ce287b732f4090828f1a7e049418581350d5a1a5c19c816902761e343d5979b0db5049665e8121051e34fc0b4812502761e343d583db19c635ec36dcd2d020606fa1edc28f1a7e05a41ed8005292e34521edc3db1a0232f4090828f1a7e05a4092813b0f221dec69686db188609dc0f646db9a5a0f6c6808cbd02420a3c69f8169024a04ec3c987ef024635c436d82752ef91b6e2ce859f14b6297436d8d789ae30f6c30c860703220a6a36dc28f1a7e05a42ec835287b7046465e8121051e34fc0b4812502761e4c3f781350b3a168cbcd8209067a34b40468d1523420d0c19f8c9f2eda358a0f6c09901fe02c2092ccbd051e34fc0918169026a00f42ce85a306260c446808d4f2f36082c19e82951a5a35e41378d15188603fc02894e92cc21de2091c2431af100563d687eb0f561edc3c68169007a08ec189813b06a60d3c0058015024a048c36d86b90eda07b40f887710c4e21641ed4351853a0e92147c28f06a232f4090878d25150a3e1478ce3061652cc6808315032a353a147ccbd2322310c147835124e6) (q (ReplayFast.packedGroup 6 0x310416193c12a4214820f7c17f01fa1dfc07b8c2d0db630e4a6b8c4d102231142e080050b3a167cbb08c370b522f2200dc0fd02fe30cc3bf80f7185a1b6c61c94d7189a204462285c101e6001434f860f0c321ab42ce859f2c4e5d8461b85a900362a84620838316c6292c0d6874b19722d2a00dc17f01fa1dfc07b8c2d0db630e461b81d3000a535c62685a9185e04844088c450b820f1402e806d008216742cf809500361d6c52588190f4e06b425383fd0306158c624417f8efe0414002859d0b464efc0bf8d0503de16a46c541ef820a168c3bf859d277e05fc68288ab0db6346402a8043014247ac08e819b1aaa01a430c86ad0bc635941bd81ef0f6a1eec3c8888b19462994b558c88911701a41a2940283df074c03580f30b3a53dc0f7826f071a0e1c065855116fd178e3bf85e3049e04142d1859d277e05fc68288ab0db634640e98055008602848f5811d00d201ac07982c3154232040748ca304de06c40f78d870f6a1e543f4c50b0291178e0bf81050efe22ac36d8d19033635542d1859d277e3414034806b0d5a167c34b8d43066a0c3c58494f70f6e1fa41a785e3043235941618a96902f01a40368be282ff1dfc07b817f0cde31ba408c4a305b105fe02a8043014247ac3bf86db0b4616749df80f30d3e1ab42cf817f247e03b4161888b102e0b6440894011482588467b8d0319fe01fc2e08a4796c60eac59442d98b3e168416c4a41800a205c2d480a101e605fc076877f247e015402191eb0db61a7c35586ad0b3a167c34b8a6528020544b0696210fde01fc5208c8b18f2291c6434a41814248fc34f80f301da588403f86ad0d2e1aacb0680050b52015402191eb023a1b6c2ce859f14820c540cd8d591a22354c523d26d0b823062520c06900d6167409d878b0f221e843dd94f703e232d468f801124da060a40bc8170efd05fe3bf817f102f19bc6cb417f8b461dfc2ce93bf01422b9424184a5094603cc0bf86db000a1a7c30786190d5a167c65a8cb3192632fc25381d31542170440b874b070632ec5b187c500fe0eb4a03417f8b461dfc2ce93bf0142015402191eb023a2b9424184a509462df435686970d3e1aacb0686db00d603cc00283d70c1e18642cf881115421d2c1c1817f00fe03a41528a4117d216a417e84a719fe170440b8b630f8a0eac10f4a418b3a29042ad8a46954306ac16180e890231aac356886a82ff039c3bf8483094a128c35686970d3e1aacb06860f0c321d2c1c1807f02fe19bc6c1417f80aa010c05091eb023a1dfc36d85a30b3a4efc02e817f0cde348a0bfc005078a167c2e084a716c620440bf8cff075a0eac550417f800a01042ce859f03a616a43ac817f18312df635686970d3e1aacb06877f0db6017400280410c3216742cf8d1f1a0e33146538d7f1b26074c1e285a90b82129c5258c19102206ac3ac838302fe2df2572c0a100aa010c8f586ab0d5a2b925f1cbe302912fe61e283f88f871f0c0a34be38f3620541fc477f8206041435586ad18b62fe469780550142010c8f5877f15cb0514435c19702651dfe64d94010d5a1a5c34f86ab2c1a11dc6c680170aa50a3e20e876e80df10843b7400590d62b94630886b0efe08dc5f18ae5000a30ac1478c6b1a3216440374c6b89ea2b92038d1690bb901be037806b045e16742d184f518f230e494c94b3040e0c2c13780708eff2f8c435806f00d608bc572800518560a3c2ce85a32992323c3bf94b3040e0c2c1378c6b00e23132630c77f0b3a168c9df8c1f89ea34325f1c86b15ca532c3bfc4f5253113463bf882b09a121ae0028c2b051e16742d0886b299e535a435c28f10d616445728005185614646308c9f02de0d2c2ce85a1299e0fb46608c1f188e114c3e3c7c70ed121ae002886b08a635c2435c00518563184147859f19be041408188ab29ae34bc23e86db10d62f8a66fc005185614645728c61193e0a3c0b7834b18d6307c66f876900e649cc415953b185613446604cdf993e0a3c0b7834b183e01cc4158005185613446234c1f807a00fc01d8c1f185d327e27a8b6c98d7358c0024ae5800a16742d08c6b15ca327ca678c4c993f00146358ae50d3e1a5c383828f185616742d083ed08fa311c61e86f90b222f0a635c6190b3a181c2cf85a3045e31ac1208243047a08dc6938cfb1a1e081cbb091ac98d708bc2cf85a31a9608d41148d2095cb2b94147816f000a30ac28c8c6b051e03f401d80050b3a276464f8d8098d700146158c6b15ca0a3c07e803b02de146469f8d41193f014ca294c6b95ca1a7c34b87070df22f0a572c28f000a30aca64816f0b22350c1218ae498c334fc0024ae5851e001461580fd24d62b9404c803b0b3a16849f787791aed317e1208239047e3424a658d4a98a7004410d4c1f986e532c61e4a6580ae29925fcc10301fa30ea5b6c05300a2345a5a7d27b293d22ae08288aa896706c42594a57a7ea36021edcd0f295234f2147c3db000a30ac1478193031e307ca4d808f012210bc28c810b00aa012434f860f0d5618642d185a11a9e073c01c81a5033e069c07092a52956149c3a589eb240601fc64f8d1f17f2361c6538d931ad2322c11b8345007604040b592e0851f0f6c147800500921a7c30786170c321ab46158c670326065460f949b1a7e314c0558c5f070201f4045808f2ede319425b91eb039e) (ReplayFast.packedGroup 6 0x45dc3ed45b7843240da011c0231002008cb5e890d0b6e008c040804701060c2c4d38b7f0cae417c189836321c5195e4d3830b0b6e0204041865696ff269c18585b70046020402280831df6195e1b1865695cb164483749a78046200232bcc431881021685e8e0304f6414a011c39d134e0c6c011808515ca195c37785cf0e9e21b44ef83b923fa15f42074ae5873a0e144d386310e9e194433982dd063623ec4be893b124a2a8612c929a934f010c4c948bbad96473cb1143978c6219443394043934e262c5728aa101020114021804701060e5c1c2827504f230bc4008dad121a0d8c1888de2872f0e5c2dbc75311750e5e5508b7f0c9616dc4868c2f072e24eca2689248b6f16dc4ba8aa1008e07ac82f8c31073a24ea618c63116fe2a84129864b075a50cc61887f70dae1b743e78983255a25f2572caa115ca0e1461985b7185e200461c826f06360204022804701064a4c4ba836303d641141888ece98870114023830f06223b5a620c045008e415418a8ef098732b941c28c33185e2432572c9a715ca262a618c2f9276d2b965728aa10b6e09bc18d8047252624344ba81eb208e1cac8294ae595ca30ca616c39d10012a864d38c31131618c45508c2d11cd2a865bf83ad1862269c61c898b185e16dc486897513060be42ca86b70dae591c45695a1154130e661889a71316200631886c9100130c64d38c31131530ce4d3898a98630e8c4734c2f8c621b3440096bc98330eb460c4c0f8dbe303a616d4f104be24ea33dc6df0abe19ea615c64f2bfd306612c973691530e2c4544c0f8abe1cca4d3c9a71249303642e88e697d70eb49c249a78636269c47d4b7f863623ea4d3cb7f242a22b43b0930517d64ee42a689a697d748544568761009216d4a0f862312e92dfe5bf86e10d7e0c6c47d8969121a0ebc17b969297c71b349514b7f96fe1b3437086bf0636011402388fb12760ebcb23916f115a0e14abe4b7f85f60eac37086bf2d2625a25a5c2f7128521761ee885c96133b242c88f0892b318cc03a48cd89ca492a18dd29d11760c6c46688e7124a2d2c584898b12b22df637091d096971b0c35f89750b6e262a584c31b15cb22ec27cc7532dad0c6e45d8049121a4a7418d85b512e90c6e47381eb0636262c2a888bb008e01244a883dd0ea641a218dc8e703d61654466838d0e4e228c450889b10be1f748ac89250d8e1c3c37082f70ee213e418d4aa18a9e25a242ed16110ba456254bc6c308c925664ac893a951f1bac3804a8d8d7a4b622dcc047009216e2532c2d7238e0b42525c43b255129061a682f7062d26862b086490cf5250e2ca927c925709e482748cd9176264c46683b70f9123ce3788d5a918713f475948bbaea214e44c148b7812e03d409296e68b970f748ac45b78d9e16da238c05900aa187430982da8817102c319840b27f618bc2e588bb1efe01447a588b7081618bc8d88f3d08e2371422e89a10b523e0a45dc0511e9622dc205862f23623cf42388dc527f610c433696a11ea63e0c7b982770b5223ca45bc635081511c62058635009a3914205860d0c0a32a465384711b1917361b381808b973dcc24dc42f2d41102e0268e4500a23d2c205810d021e126c167867489370134722840b021e043404480511e964fec11585cb0ce9102e0268e4500a23d2c9fd8ca9194e102c24b950503ba08949fd80511e9632a40268e450816125c25884a3048e19d224bc0ed006200bc05380a9236657cc208440b809a39140288f4b27f6012c6548ca705920b0416682cf2ac254147b7861f01d610dc1e78675097e10c424d840f0b9a088c3eb840b11864f32205d3fb092e24ac45d83ab081622ac4a14497809a012c02984970c92208445887330dc222dc9e648ab860e4c22445c10f0862128ca7d8410904b0b04a8294930b964b3a3dac03b009a52f23bfd2fd27b65402170c2a905c1178e0b094b482ff1894a1d4179803605e40bf819319290f6e648800485b3128416c417f82f2065c0bc801b00d200141eb86ab0d5a16742d1813302fe0f6c63a8c55023e03e466b93bf292e333cbc88cd10336337418a813b27b653da1edc19302f105fe02185a30b42310a0bcc01b000a0f5c0bf80ff02f2335c0c78c7a82f3178c1bd87ef003600141eb859d0b3e05e4a4b83db192a33c44128ce70a1e3034a579761299606721edc17d0cde4ae4ada41798bc60dec3f7817f01ea006ca4b81790efe1a7c34b870707b6336a3bfc37b0fde063c3bf43db8b3e33c441286f916a105e6a4b8a8f02f20f6c3378cad0686348a1edd49718ba5dd41ed437b8d3e1aac1bd852682f31a7c34b8707011e05e4a53979b0fde00142ce8beb09fa4ee46478c730b52303a3bfc6970d3e1c1c00284fd277231cc5a145e382fe03fc07a8101003603cc0028ce91946319c69786db1a321dfc6a183430bc605e427e8c888bc7328c34f86ab039e069c2f1477f8db63464651869f0d5605f4bc781cf1aca069c1a285e39b0e14942858b2086f710c4a5342c384de0a94179417f82fe07be546800482ff006c0c78c34803701b400280fd01ee1dfc0bf94d7185a1b6c6268c39102231141e285c1003630c4619812703de0ff425d94ac83df20442878c44803705fc07e877f01ee30b436d8c3929ae31344088c450b821a7c35586190d5a167c619801b03de30fc1c08b6306ce)))) (q (q (ReplayFast.packedGroup 6 0x1fa609387e89267092c19a48558dc20de4424855b0e1e13942a085f90bfa1cecb7888ac88cb10c425193de86f3156c45993951daa2294589921d0e6e215436f837916aa2f4c5a292b516790de627288b30ab61cdc33e87390bf21504422882f2bda17ec36a885506f24e544008b4d0aa24d9459b893308c92d362ad939520d52c4eb7785ed283d0de68bd8483114a0e1499e855b11663b543fc83790e6e215436f8b130ab63b5429f90ab169a2d4c395896ea2f722941c2933d0ab622cc76a87f906f2487439b88550dbe2c4c5a68b3896272c4c5b15157ad0e211a855c39d0aa52d362ad93950a7e487439b873910aa1b7c1ce90aa88cb11945a650ab8c96167c2a98b5521561ecc95a8acea1571c6c13293d3167941ae2ad8ed510aa2d4276ac6432e4126468df8bc2824b54ac04b8124814b0294065498984c202f4952496d848e4a423aec0510eba32d24b3c43f28e204348bf84b692bf1c44b6749578686178a4a7c03b007e010401e8dad08fa3b52465c97b1302232c4c48753100200ec01e819b22ad232e835895f1196255c2a6894e92af18a44ab881d11464c124abd0ab22c6255a465c96720d6257c4b688cb132241c636e96f291971d4444088caa0d714b44b65043a0e241ac2e09042a2e3371c2878e1ea2df09341ac5169874e4e12402c70d09ca4c0c3f947d9900a1f62371c3af0dc5455e0cc8db8a25b50e48ac50b789ca57b2855c03b00825732834cb5707122b9a827c1270301411e1558cb2a08b093481bc17703420ee23ddd4e1062a1eec3c88c5a9ff708ac1168091006e1042010c0212ed53fc6010960e9f070084b044f7f804255ea7bdc02128c93d4e01092569e9700849b5487b804221ea79ec02128d13c2601095c29dcb0084a284ed98042579a76bc0212c153b2601091f29c530084ac04de3804251da6c3c0212939360e0109428913b008444e4d7f804245c26bec02126d135ee01093cc9af300849614d7780424b126b9c021258d35c601092be90fb008443e4d69804248426b2c02123dd358e01091ea913f008444f4d538042468a01cc0210071024e01080928dc708643714d4f9c2209dc82f4d438ca258526a0c7172cbd219601086a9060e0c1412f936a8dc71b8c43285689a7f4cfc3844d3d872a0cd2697c6ab0d421a9c34c92429a47058c0a34ac788522b1a2eac64f0ba9347e311971e8bdf1c342f7428f80a60a3a68cc7112631269e4d393e6931705f44c548258db62092170c0f905c1178e09385e2980b014c6024c7798ee00122d5c03f0b55345e31296029a231b0cb8e42738be609ca686c55b2df53426388973c9a071b04b474cf78d7e5c6a644c6bd191124ee029893a881b15ec2064ce98e364cba673c6c12ee52bf63978afc99bf042cbc745d18c261742668c43f24d13316361973099831894b6e4cbf8c4a577a65dc3a92c2132e631295b698b7057c62d4bf982422032225c41b17f1020e2258082996b08c49f648f38ade23ca1cbc74f072d32ce07b949e995b0ed4ad44ca989d65a22653c5732e49328e366933699371b3485b4c938d9a50aa19ac6cd06690cee366833a866f1b3419b440b809e102a648c56f2b7d323e3a7923a99131c349a44c878d7e5a4a0e2c711038931ee1ca965898f3194c8554c738e1a57ea637c70f2d052226360888898d7182cb314c678d764e1a630c55b22ad3176a88858f24f5316e08f813a851f0414147446bab9611ac051946c98ab11742ee4c459456310e50b838b140131065168561143930e63b0915d05f2508c2f9836e968f2d1c96c489580422252619c6f32bed30c6302860b096d30be02d805709d23036376852697c7016c02b84e929f12dfe7bd84891efd2d3e03c8077039d28ee8ad943d240d28ce9dc8a28934f462c3759599256246c24c9c1d30efd0ce636683389317530c0e74983a4f2048a4bec6ff0dfa505a4bad3b9178614b451d49698d9a47124b0c17702a6056428e9416808718cc61585c90b3e498c8e5944100860ae48d7946c83db09e40f64959a57603bc07584df014e1954995495189062bf45198559148924ee210831a8f8f00ec3e3492581ee2d3a486c787102a034c00983f891f709240bd832106b1239e01d81010ed51f6e2118041020a05b43b445d781fa0414710452b80a614ec2969534881b008433086f3081a175c8bd97070446484496181510a55177607e953a8b73108c215912c877321cc9e786cd2dc90c6e01f939e81cb05940a4408384ce039405540819cb63fc41548ffa809318bcab140478042015c943404586821772021c6330c9e008e26d8670804316e4010831b11f624ec02180230102020c1b04043924a262c0248045008e0ccc1c29249254d008e486898b00921af42dc80430636264c3e491bf00461f6c3a883b90aaa18d4440857711ce25844b4838b25cd24362dc893a809300840238049121a4ff44ba490d8c5e25d22dccbe3004101d67148ed905623b92011c0230ea201d22dbc61d0901008648680431326020c040895106c6260c2dc8975134e0c6c01080830b6e25644be45b7863623ec01080830b7e089c2db49a7863623ec01080830dde089c4be85b7924a0d342db498b8046262a4acc22525212546011898b0086264c02485b512ea1f6c011875100ea18d460647db8046010c4c989510ea2256232bd43303d6) (q (ReplayFast.packedGroup 6 0x4a7c5d04e6f80a601440268e6e9ef309341b14db5807a010401d8db49b5b09248964d319b5a34c27aed137083644c2652c053194937f6029804f1ef1376e117822b20e536b60818dfc9a6337f408380ff1bb534a601e803f007636b267cd7912c3a29ca61dc005053230ec6948d31148a33e27a4cf4921ce3db41a190989e9342147ae833f1e9142161a0834521094d8e04e8b78826704cc6b14807820a013c0b088072a91312e08480a118964eea40bc511024e205a71dc04f1c754cae0ef80388b7304140e087ad0f5e1db414785b89e8f013c7a34a8582062a1268dcd1b15094a0e5f294ac9a37041c68d52298f1a1eacbab51cfa77a06027a3c05300a23d1a71dc051009a38ea71bc04f1c6d45f602c8247012544f63509508969316345a4503d8c1a098c12d93669c6f013471b4f1f847a08dc81e4e77820203d474d4e5d84862b7a72cc101020a3782636c10518d906360c6907c949301545244e479f72380c62a90c8803b0074065418d88560632721ce432282108489c4e438856107489e4e398496093c1994e278d9a0d543834dfd9c4e03f40828dfc9c4f374c08090029a93352472c80f51ba5370e2e08ac498db03dc74d4a8598da2a1473b4d9b942e0eac5164d898496093c19c414b8866052a6abce391c8e24ec7214d4981fa03dc6cf414b822a052a6a2c65b2bed346e07c8e5c99df016c217809299d744b48c5833a998f093419d4cc39b863cec8e78f1e994b01347214c8d81f203fc6cd4c4bac4203b2613c2ab26552de661380d2829700740a54b1b8b522c5e13b8a7280df014c0374adf885a53ba553c2a70556389a54ec3430206178a518c7ab2eb125460ba810b15bd24c65ee8abe8f631de40938799295904ee09d858d0f6104ee09d8cef19d51ec62c88d888c230d0c498413b8c22162c3088a3108a6063c0c98195198e323462587b1024205ac080809901661de43c7880d02763524185817d12a20d62518c7190e2a154a4a8c3850d5209348d1833b22f918466c48a3112a21844661819f034a359c30d9229153a0d9c0ca8d56953b362454e8ca50e321c5c353871b16362de41a283412506346c99f8d44953b1c6438d855b146f28dc58b83af154d28de1d583ad153928d62ac8561177918466c4861b0c2212e4518ca310ab2158438b8719177928c66c487191462156c5cb4a318e2e2e8a4a8cd890e321c5c353869d146e14940ba95331b121c6438b861b0c2212e4518895114694d26211951ca68f1cfc3aa53378c0e185c2404cef8b1633ba997c1010ebe1db43c087792a56130c059532b84f222da191c6cd06461ac298cc28b2b95395e028804d1cad42260d090370e361c5c1de5073a63241cc1208233211141ce98c9073046e42b298cc235048608fc83d53038486581297ec2c10f27091c112434fabde0d9c3c98803071d01160af8341008a54c41a752e7a6a600e2008c2a900211d163a181a90e894b8673d848921994b4eba5848d090e3a62963cdab0912387a783ce3309123c1a11dc23b047e414a6a7c1951001021604292d31a9d4b1636195a0a39b17d4b2746818c56094c386843d0c9a47344388847114648f43409360a39b1a2c33f91cca587158432486290716095c39287290d0a31bc45146838716095c315868306dd4afe3a89700a55b1bac9c952a3a56a2ae2454c25711514a768bb914b05f60eaca21529b8c565cea949c6df0abe1cda943c127085242ae9dc90aa9d8705ac0b781711d853fae14182912a0937666ec82771fd549f608a84332a7d49ee16092cea4f300cc016826c962b198458a512d83be08a2881cf85068a42a27cfcfbd1d7a0c4c7cf4fdd8b022bf48904b418dc21b7436f8b409bff16447ee4b7996e6155c5bc4de98b223c2a524c10d012528e651b8a391491305e808859121e12ff678585911d992fc60f0826d005a0c225f7c3ab10a9195e17c83870cad2c36b6583dd225928fe36186c7161928e651c8a3e925751cc495827504f637fa495c92b1bd12d262c8913e9633440c27e8ef6948b09ec2d48a72947b142c8554a37946e29142ab8a3c946f157c2ad8a3695531bb43804a9f8c1a1814a68492192422dec5a483a915a524864908aa9075e2c62490c3ad07562a7a1a3c6e1068d247648e970d12412bf65f88bee94632bf42ad8a3097df2fbc5fe8c16a4ef16a421393d6a4eb17c43408540a4db194c93b526986f2212497652578d820e24b89524b8602081a924cd19108949162748d409a7b0bfc69e4f83889a3e0a921c5751e7948fe0438358a477081c19a52118c8e594a82dcef70626416a901c22504921c0a8fec43b07ba4de4b7f88610b16207c23046918d8e0be434851f39bc2409422e902ea3df30c433b51eb8c5250d496d51d9837206ec0e58156967f1b8436f8b3e92870be44a14b0b8d861b1c58551d1864a08128e7c27729d546ce1e683eaa35f02640c051ad84b65a8a8d1c24f049a0a628d0c6310ca21d3c3384405848e011c8c384052ad5464619a8301044945ee07a94e8a157059429e927501c941ae080953a98730e04a0586ad060e3d2a2fcc389187117d62fc85f52cfd2f765ee8a9907562a925aac12703052d4e2ce86cb0d612d361bc855b2ca92d162ad83790e6e1ce442493908b5b090c2d647c38c76558a008c23327ee1e14068800f00221f0a589c1a302a9) (ReplayFast.packedGroup 6 0x42c2ad6c6bd2b59127624e969eac9f57dc92e4bf58a722fd206bc0f501ad542ea0180f51cc5518e04e80fb28c62d54261950aa66f00141eb9336982714e4609564d807a00ec6d8562b849a0812b13c6ad15220ceab0ecbaf16b60e245755617940228ac1c68a0e9bff37fc7cb55f59bc216447104b17969257d23bbd2ab20ae2c5c705423f81fe08fc3bb561583b25d7a005c0090016060ab08c433263956c621995b0ac1f026404e8daaac173e5c2c68fe08eef09e43bb81ecac13182c3098674ac0b04648c6560384ce1112a94cbdd1459525626986532a525252afdc16502d63aa214bc2972aa957de30686150ce957d6819858b205d0a8e09082a32bdd57ce38c85470aea537430f55e3abc604aca37553382420a8ca66546381ea4ede5aa946318b1484e38c8449276e484a2aed533176215745d155e78226181405255df8682348aae6ca0f14560e2450b55cb9d920cdaae1c507083e14f25f0c62317c153fe1f783ed012253fa794c16502e23ca2adfc3112e3146d626b84d9236956e60b081bea6fb55149be46958d2a1a743834187a37a061ca7555b796821cca253c819094d2de607b8b789cbb05c472e55a996821cdaad0cb410ec55606219843107a932ae3158caa8447088c16a557d84924ff2447c6d7111e1beaabdcbbf07ba2e228acc5950e260be4adc9158aacb157cbb349438e26250aab1c52d0a722eb2ab0cb5d25b62d5a7f3c2771fcd07e60fc80488d0745743b08682a95f0d5ca57555d86ae0d54a9c5549abfa0cd2a9fc6990d421c02a9cc4dd09b6024a9eac08f27a95476331951caa6b00fc0269277847a49daa99c5610abe2e52a98c25d007148c638c9230a6c703dc9b1551d8cd2045405251f7a3ee5182a89caed071a29baa88d2db10920de2a7dcbc516be0e2457743139dfe43a418990629f0f198c7c352138c6a484a83ac3b11dc9410632984d320ea4612728c10f08d25c140764df1a7722ee26d2c241047208cc8204d9d9b4a0a9c1558d9c9b4b37c46d24e4b9ca20a9c1558e4a9ca339441548fa6954f2a9c76e82a91c5953e671982a91dc147362ad84e52399256608789589f0f19a430f4f4f9efa3e1c2e08f4ea28744ec8a185c1215153de32984bc98374ee460d4d81800a109c20d8d80a9e32c7c1a68ae898534ee461454ef93b60f744cf48df91be52b447254e194e22bbc5c4885d177d41d683a84b6916b493445a54db860e0ddc7a554d78242473aa68c6512c6d0bb617582ed0125533e95a8b62a9870bbc17880928adf15bc8df52758e5249d439154bd88d219daa5dc6332c9952d639386231a12228aa57c355012552b63118cf6912747dc391889b1082452c4494cab8c4629ca48fc00507ae247c6788d8b189a553c6554cc999922f1a9ecc32b27b22bca162c43f26250aee15d82c50c3d52ae02b8151035635c2a54d3130aa54ace95982a7055639ca30dc799110d01168578f571dd2011486146098c12186c240493197ba5e3449854a7813a3172a4ec3c508360ff2a4dc0fd25053ace4438149024e3acaa4bd1b1073e0cf2a49c887121a1e6a9eec1bf0f521eac3ca927327ba0522941c161024e4a0aa47d2730bb951de09394aca7a302649e848658d5a2192a39c0f7038131760828c5c804306940104ac78b222b1a3e1d33f0f854e460ba9390a8d31c44b0b47e982de1fa2a32c117288d46ae05391aaa783183c9e052bd88664af28e8c2312ac9178632985e09fe309348e84cad99223fc2654c577195921ee2238ca88f8f03f43e346f38de621ea714c61d1c51514636e9322a8872f1c5cc8567176550f6378962aa87712448665439a1863d5c1a090aea86b15ec25a45b38b660eeaa14cdbb04ee3c9251aca35285150ae2109238a8535aa45d153a3a74607745ff4b55813a2d526f8c2a91be137b66fd82b11bd938c66db832b1c6146ae16491aaa6570eec0dc4dd184ea09e46e847c3a7ce08b4180833483ff07fc3e1440980b6544c204932aa5a74b4cba6974aa81303ec0838e7a80235024008542381fa02ca84cc0ff0202434a6a4d099214532366468d48a81f059c0b08eb0a8133e04853834321e1501e6c3833aa80703dc07e8daaa1330d0c7be4f5dab2a13ca2dcc5b928a642647ae4ff9a0223cd41a18ff8a7fb0774112534188864d029fdc1bf030e177268dcd1b21ad17be35f85ee9ae71a5c35686ab1ae532360818c8c86670ccc0608d86a7ef05840b68f5e9a3741f42e090cc950b2a1468d53f5a35a4f9c14e475d83a61d72008d0d3214e43c47c08e9b01f2058c00853ef868a0d0c87553ed9ee23d3c19f8f5ea7cb29c41c68aee8b6716cc18481e105a94f7e11f9238a7b7106c91c53cfa7722bd29e6d3e706714e4e0b193928b6f18342db52e7832e4cda222c4450155492ea3d968125cd0cce9258332a7831864b9141338d5a1aac09953b784ba227a9d2c005273f2464a5d5393868600429c8c1a3249d32960278ca4a13316e484c9452a70f0c0419c4f2f80a6013c7975385823e4f0a631cc6301614abe080914885230a44957536b84962922197c32f0539470e0b691c28543181c30c82a08c0b0a14149861e852f1814b3b4287850e0a5a612c5950b2e30929b4d3b914ed4d961c68a689817302c1c38a78a53f2b641c68a62a1b33d6486c834520fd44ae30595f4a133109c210912aa10b))) (q (ReplayFast.packedGroup 6 0x21cc64196a50cde15348df94bb19db3b8c57e4c838a324ae43378519123e067495c88730a9a1864356859f0b4631fc1c194890ea2320a63fc73f297616042c394ab06f521ce002869f0d561ab42ce859f0b461a5ca7785532c1a1d4433784f52912320a27ac60f0c321ab41c1873f18fe13d443981af01220f04a3382d498ff1a7c352837b1ae612940d88588923f146423b97a48a335e04127859d0b4631fc6c88519033a4efc3a986ad0676537c30c83811fc65b6c48f81772325247e356833b0c320e0469381328a3331fc6c88ced2f02093c00283d70336146402b817710e61d4403f891f26662f749e082ed035a10d463bc51b02b1247e0d783bc90e70e544394519aec213d494c8519016a1bd4002804102f2326448f8c7727ad4d369a68c3498ff5e0430c86ad0b3a168c1ed97a3070231fc0ce93bf06761d4ca7d57a9a77e0672503ca0726655e9e00283d70c0e168c1269366af4b1674abd8004af4700141eb86170b3a181c989957aaef306bca2c43518c32181ca598350933700142ce899b07ba26fab52c005191713f46454d8b884a0012693c93f12220e244c74c7f98fe001267dcd272ef208e467d4c9582de3252632c053009a3192641c60f0c32320c1698d55ad4a0ef2641c07f07762f7464140b582de02d2678c0050fff0f5c3ff4c83800a13f46414c47988e362c6828a451aa933766678cdd186a29146784cdb82e205bc66d4d27aef2349a64ac16519293266028804f19315e869dc8980af3f29bc5668a6aaf330a2ca2354498c625122bcbc979130e17644bf56a58c1e18640d896a4993b327466d8163192932760b0816d19395dae32a92f4a7db098c17952658f360392797c48924c939c62c891249caf01440268e570b2239c26fecdfd0b223cba1a0d3ed06825daaa5ec633297a187aa0cc6cd0d465062bcac51d290d4e1e98a938704d95e4e30681dd23952fd62968bf4940f284c5038a16af1f283c514834d14255e3638d95c90cd6187a7a5c02f004a00b41308f4aaf1710c40e353efa13a4fbc7b857838cca0a42254c69b0952076abbec43309bd4b7ea2e8152a3bf477c96f8205006e0f9abbac46f041539d632886530b0d0a9e1538e74aee708dc037576f8dae5b52782c03d00823c12923c6ed248d5db6b7897290ab253c2bb5c34521155c8eb918ae6919b5b54b7888cd29e15da65eb8af7069a2cb2bacd7292daa156c2b096f122c653c286cd75921b23d841a1908caecf500ca858de0aecb449c2c59124856b192c15a52b3a566430c83e82b11cf55d8e04b950ea397472c116575f883e10948975759a1b20d0419f8f42ae5b1e6407255e1abc208b26bec5252e9a1abc6be572997865cb45774daf807a00ec6d746d78dae5ca25a8c6d70dc22d42ba5c59120255cf6ba58b188a4f1abc29343ffa97618cc23983ff23815cee01e876c854f0a9cb9d5017a11a42c41548e82a02b405480b50c58b224312b68c6332c121202aa9c16f2e7951ae984826505a25b448964407a8d6492c1bf84072aa55c2e01c8d792e1535ee291805b1af5597e4ec914d19de4704a76965eae9b1a4c34c852483ff27640ff8ceead672a64b598aba96a31b745a84a5b94b61482ba5d6f129e2159cb6a573d82d60594751422b845a08ac017808901d93b4601e803f1da13ca60b78f28a88703b41369504a4cf4ee45cf44cb8852132c9339720946b28d4a214e3d809e013471e4fe782de05ac7624dd79bae3f9c7fe4f8f8b223e3ab9dc2ab1cd54d669ac8a7aae6f09248e357318b224a1ab96c34d16495c965b2834d162139f6029804d1cf95c8e5c7834d163953c6a788b9eae4310a429e50158b1a162c80a571fa84e1492a40c3b50f9139d6a408e74a47f022491f571d82ea5062b8dc16b1d4d09fe0f5862704fd5af6b5e9650ae270eec89356fb8aea11249d986532df61aac7bd861ea55b1d4c9565017a212164480b5249a4921fca0eac84903a922d61d688b52d5d5c362d485e6973b49048f38b9cabe357c45ed439b876a517c351839a838b139c2ab81c4ae0f22245595265883a4992b82c62f0ce1497e073925eae031b2c1f256fb80aa016ca7b56f58aea3c22441c88315594d6653183af14a5220e5c983af1639218e2cb864712bd1f8610c83af0c86165c17b86df26b2220c43187e10a220d22b78caed16460d345dc4b438dbe2d0aaf8cabd075e2cb29acc64b075e0bdc9ac95f0adcf18ac9aa56e58c5229a253ed39b273a482453e56dd8cb657fa5a1c6e116855b4632d82d6ad9f4ee45d656bd909222ccb7a56a987562c7a32fc5950cbd088e13182228cb31b34b5444038cb2100caff56ab844256cab54d4af0e095a8e0bb941896871b5c5a1468989c61a22b50c3ab16455a4e9dc8bd68d131c4c17c86c70d115a3e36b9646a96b1654a5a5689abca45fc2f054918cb256ca7a9d49107625c142388f5287c707e42da83e300715a0e024962b0e1122aea4888ab076248b4b4d844f089a11c401c567f8aaa0e9ca358f3cacef3dac285910eacc7079485d526191122c1a393c72724c21c82b2fc6eb0d961c1aae4c2652b91595637382fb1109567e32a82e92b3d302636f8c08a0b7416c87052038d561a7cb2a41df83be480ab2cc269060a078ab2ac6ad2c194e4e07c9392897b183c3f784bcaca7182c30986708e071a8c38147778eee) (q (ReplayFast.packedGroup 6 0xb64bcd823502f10b6617e89e310f90a7605782fd0d5a167416c83db002e064c14e8c3b06760d4452d87ef1232297c29c8a5887b70b6430c86ad0b3a181c1c8829f053a30ec19d8c6506a10e460c980ae85b3065405742358cde4cdc4c540b59b2a163467a40af803633c417e96a50b1a5d4200dc0af016a006c0c781950326321433791e502f35e6c627401b82f202bc05a86ad0c0e1a5c33783db032e0664a52936f0e5a006c5488335187d006e16c8d810a320e441858c931ae21b6c11a8005008233d46a6801b238505e605780b502f213d43378c63097913d630386970ffd12f60bc819d015e02d4337817926de1ab42ce85a3277e11dc25e4179816a02bc0cc800507ae19bca5040b5816a06540c9818f015e32148f2979b05424cdc9b781170d3e1a942cf85a12722073ca6981331ae6023cae780831902262c208886d0a9e297205ac0af0e56005c54886ad016a185c19a855110fe065c8e28b1b2f4a05e464e84f490ff02bc395801715221ab405a8617066a16742a893a48e57185c05a936f05fa02bc00283d710fe1d54395819725ce262ca738a9119264d7417885531ae215dc2b980ee931700141eb86ad0b3a0cd41508fe318fe5dfc5c5472b85fa1ab4bcd833712324f3a30bc0af016a31242ce85a32f520bf412786ad0d2e339205ac60f0c0e02d43958670816b02bc05a81992ec21ab419c82fd10fe32549a3875525f60ba400283d70c2e181c98994a90aee281cbd240b58fde0c2c00283d70c2e181c989819b033202d4a54853f2f4a4d3463a8c8b24d632c23ffc66f0e5913d6a6f84f5269902be057818f015e065c25387ff0c32181c14f8005008216742d185a12f020b646c5898b19b6266c105820723620c2c09f8091045e2db401c8d710ed20254a33927308a602cc6268e5d1879266e30c8607053e001402083d70b3a30ec67d835114b629cc17380532eb9262e05787ff032e5e0416c8d8b094e1864303829f000a01042ce94cb193e0dec61d8c5f06a2296c0b782e686f71864303829b000a0f5c2ce837a8fff0664057429d8d5a16742d1899b041502be00286190d5a167430385a3015e4dbc14e8193053e32143ff8551131630da5f4c00509fa31f24c5c2fd0d5a262cbd3833a8fff1864303829f0d5a16742d187ff066e082c61a47ff8c1e181cb028674853b02bc00286ad0b3a168c14e80170aa230dc05786ad053a005cbd3833b0fdf0bf41ad429d8c0e183c0578be90cea067423b8ccf0aa507bea2d9562815f2fa4bc082d903360654253872b000a1674667855308a602bc64c949720e62db43ff8d8b0fdd02be25380b5000a0f5c30c859d0c0e02bc14e8cf9183e07ba667c2fd0eaa4d1c307945b199d326630c86ad0c0e0a7464c4ccf85fa558c65bc2fd2ea1326619c8c9585fa186435693472ef5322e04c82a298eb531463a4c4985fa05ecada499baf4e0cda25ec33b187e1ab42ce85a3277e0cec17e8005017a04ccb09939e85fb12f430c82fd032a064c0c792b90d3e181c34b87070cde312225ec4bd05fa00146808193266e266c2ce852d29dd312614f86ad097a01ec2d1859d040e01e48c944bdaeee0bf462480050c1e1a5cb02818f032612f40108c851dc65ba49018afd1915320e5228d5898935ddc17e817d19061a5c0c78193266e31249278c85240620042a94c4985fa064c641936f031e1864356859d0c0e0a7cbd38c3b06760d446a78fe2948b00142ce8d93189229146834c858d3e1a9464a44bd8d3e185c30c85a3254a358c0998d7f190a068c25e4c95834e068c6b94c83832a0bf263fc00519fa16a46ae4235846a090c11b8d0e846b352c11a8d2098cb4dbc7f14c63a996065c627c2a1000a16746af8d97189e29146854c3f9fc6357a61bc33704164e7a61acc3b1fc60d423f7c00500821fba5f4c6070c1e19ca52dc27504f230da3f7d23902ce05b463e42fd85fa5dda28ccc650db62db227ad26b0a32026413d8c6286f7333cbc8978914e50bf627a82fd29960014020859d032e066495c866f163630ec2538c5f14b647141bd8c950fde327c5f44a5b85fa13d40cc819729964ae42ce866f18762c6c62f84a70b3e168c09f948914b6325461a4a5b8d3e1aac02b9487260235c44088a5a986b00140208c9917d3362c91c487396be29c41c58bc489eb13d417e94cb000a1674439934d0332537c1508b1b2992291428c4b1b854200142ce8cdc90e713d400283d70c2e181c240859d2af514662c88d0489eb065c17e4351800a167461f8cfd1636357217ec2fd10020bf434f86970e561c0217ec51905fa067423b855306a21ab434b86ab0d3e583495c875100fe18643568381000a0f5c307859f0b4652246aa82d317ba52fa17ec51905fa0d4633792b885fb066c4398519016a4ae425382fd0a9a33c41a8858d2d490d4622986190d5a167c2d18c7f07060d44192948925320b640f7c0050082327c6c5876924e607bc05c87c7196d0bf60cd869f0d561ab434b85532c1a1d4417e44a78036335c07f8c3485fb01fc37a80050082183c30c859f0b460bf41a88325291235541698bdd19fe35b4689805124ed0bf6002804107ae0e5427a94b300fa015c025805900b601dc680899b2532362c26f8a5700e6120c9eb8be9094e0bf248fc583076a1602439c91f033a21cc39583da90e7247c0ce85192572) (ReplayFast.packedGroup 6 0x364604c973e92b31294219895881d703cc08280eb094a434a6c5c16102ce3d5c9808ee89ae734dc08a84750866565c6b94d81832e3ba26b9c0a50c5e55d26b8d4f32576230c6c64d6d8e1246545e14b7f96fe39126b4cd632ea10f961cc940b07c9358e5128a2b143a52b45104d5f81fa03d472f4d5d84864aba5a8ce7722912336711858d1bc10f96064839904be4dc471491dd244e18fc38d915525f60e9c15d86a30ca2199495896d5073238a4064825f26e24774913854d08a609bc38d92fb0f261a6c35188a90cce193c1f2866508fe530c95891c102ba0d6c5a88e43119a43d487690f11c12422c11b8053255d356657c8ad9242a22b43b0854d260a2b9a6aad6c52891353e318874f2cf93536370969c9a9705f497b411382265e62036c06d03811a2604e811f0f521eac3c087950f421e34a4f88870302316c373868898a71e043df8c5301a1075e8c581d7238e57fa672c367209d051e0938345028d1986155915e8cb7198432d91c080e30d14038950e8bbf39cc1a18e48848f091c67243f587ea177c9e54d478e1a5b9a6a0d2ff2bf93486450882f1146207442f862907ba4de49038cc526424e5c11e842b2ba1344e1078bc31a1f1b243a6c74d0dd21c02685c3c122a9341e10080489a0b0e8c4004d018dda266a67fc199067133f6a2f83b50d460e741be4cfba522520c85d4cf989d23e0c8f44bef988e2c7440083a1073a153c5738b5717122fbc5c34cf5875e1b84abc4cf1aaee4a748a24ced8c9e5b32674c2d1126133969f3919099bb199430f4cdb850257da66bc93f131e0e2c4754a9385f62a4a667c2612a61243607d8489121932de0da81b7076e03b2658cb5d071629ba64fc62b2dc932769c08b6899374e9c7864c99871a29ea64ac1550339008604b8020990b4c745a94c838c6a1d72555cd69155600e2624c6e10c96312261fc62f187d31fe2d9833698fb445427e8efe98f35a845ae4c7589c631a2632c1772a59129e25392fa98c74ee455d463b8d9618ec8b54c5f872a328a627c6e1163931363768d7910d931261d792ea988f4ee45c741f580925a0c38481f509f6477a61fc2510c3d00160028f4a987b0014a5e4c3b800a506261cc0052f0530de002978c986b0014a214c21800a5c7260fc0052d45302e00295e697d300149094b6d800a57ca191c00506452c6e0029710960b00148204605800a181256fc0051f0d2b16002923095230014a374a7f800a578a52fc0051ca12976002951c94b70014a6d42bb800a0aea52cc00527450a460028290850f00141434a57800a4222522c005248928e6002927a942b00147f54a07800a40da4f5c0052089029600280a4877300141dc4961800a25824bec00512f911ae002846a93bf0014674428d800a0a324acc00512b126f60028d4093370014610498b800a48b24c1c005233d259e002937e923300148ce48c3800a51d245ac005259d22a600293d290ff001463c486d800a326a24fc005093d0b1e00282c690cb0014a82431f800a0c7a196c00506592046002946c900b00144de47ff800a505a23cc00508f11fbe0028d98825b0014096475d800a46a230fc0050c3d1ac600286b08cb31bb432c472d8c5618a453f45678ace1fcc8ba972e8e57159cb5e4703aca22e8236dc63328810ff61e283fc8d5b57ac26746ab8c1a185433846a58caa5a9a34fcab3075e2c8a226c031006e113444f4697807a0b8a30cc62f0ce9185e4618f90865f18d412d82e9065e4d72307c6490c862b12303cdbb1e62117479645f785b2415a2faca19075628522d9c69b0e05168e2d982d68043108c01045a18f26472a2cfc7932bc1167611e970c8a57192c45a449d893a12d228cd4950cf113d6362915889ab0ae4bc944d18e365bea25ec0ad2a15049607a8124816b0d9405a44a78c6a2192111c65b0445102632d96aa87b7119cad8428185025852199c333066d0e46026932e86f71074295435182de260a17ec03d26910b6601f9276854313544b3429d8e3630e211ac5f70be905e635f880482671a8c20440b58616302a057c62b1151020eba68aa880ff00fc3ae402188ba0404268953c803716a44f4401784ea16aa002c0051a020bf402d80570b3a167c4b2979714ad001630386970036008403f81970332063c04180170e5a2a4458d866f002e320c002859d196e163c62340838d5a1a5c355801b0d3e0084b06818f0332065c03f80af0cde0bf434f860f0e86020c12794cb236a0a846768c82815f00840cb80ae8107529405a8bc280ff00840c7807f002e008400d800507ae1a7c35586190b3a181c2d185a10aa2153c0cb8199094e5e044ef813329964d9c10591b119b60244044822f061604fc26f80391ae24a94408852116da28e4041407f8042063c17e802100fe18643038199053e02bc35686970d56006c34f960d000a0f5c2ce85a302664d9c105808d027e154c6b895e510223b8c0ab89eb2d9d04ce30c8607053e16741bd8c3b19060d4452d858d14e102be35686970d56006c34f960d266e154a041c0050082364c56f8d4680ff065c010c01b05fa1a7c30780af053a05e400b8a91032615442a781952c4e0b6448c97a5010600843a5807f1906156c9dc8b048107005c54882d905fa589c00283d70d3e493c0ba95cf17d204cc4ef80832eda2914b9e4179853a02bc1c8819526de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a43cd95df215e089499f969b022105a606b8503003e3d5c28790cd21ae035486a81a92186069c02281690862434ca0494fd27ce414a0b4c1a9044a00dcb4d84130223494c49840d781aa43547dc801f1eae049c072879701ae434c94381a71cf61e6c3c3809d2812034c261819081af035486a81a92186069c73d811102d2016406b416982d201147bf4169803e3d5c06a90d51f72049c072879b102a069c73d809d009e011420c8433086243248668041078a0ff43ad85bf1a3607441144111803e3d5c06a90d51f72049c072879b102a1e1c0d38e7b013a013c0228111083210cc21890c9219a01041e283fd0eb616fc68d81d1044e0a945798d968223035486a857b0232007c7ab8fb9024e03943cb84df08a6064206ac169003e3d5c7dc818b21a60464285812701ca1e6c3c387970f4606440c984531c06044466f8e7b2a56063c24180d509bd05a60c781688317142c2c5928682d342bc00f8f570a163ee409380e50f2e1e347748bf91b29035e83e82d10562240a022cfb9008a114c0b4817101ae3d5c1a7818b1c050d3e00f90092a8a17720c5c47d032e5b8a06bc04508a605a406b9009069e49cc2ee8e0306964b2c3848bc308ee062a1a7c169008a114c06b9009024e013c0b8822f0f2e1fa4aef8d2321aa430c1a181b120fa39ec12280f721ae414c216803f0ed1035e093817103221e5c0a495df0a16035a0c8d2730f46064c701832b1cf60694088418b8b22434a06bc423218501161ef81690112024406b900902da0114701819121aa0d3c23290d30b1e52dc22e818a869f402404c8e7b18ba434c26f848316f106460c880451c06035c80483df045e11940d690d31eae10a4aa7419181ae40240228e0301fa00ec0b4816d045e0cc491c8e7b2012022404891bd26c61eac241927309be13042ee404581ae40240b4834b045e06440cb834f03363ba485e83112e32011407b81b11cf506460b480d7201206441a78f568323435406b900907be08bc0a281b508ca434c2c788070317550486440d782d2007c06c8f5701ae39ec0d290c32bbe1e5c3c687a30222380c0c8818b217a2fe47744111a186007c7ab80990f7d035e0b4801f1eae058c06c834b045e022404881931c06044486a81a9218650e4aef80d70f2e1e6c24192730f6a137c19584c18982434a088c01f1eae063c7748d95013a058c5fc83110f162bfc151878102210f7e1ef90091b2e3ee404c803b02d243341ef9009003e3d5c09385190f361e5c3d181630b9a03d473d81a521861efe6728d948b9b08bc03790d68a33007c7ab81632bbe05248618511084706a486a43dfa19a0f7c70180fd0076435c0b4816d00a608bca1543df88463d5c0b48fb907be0d3e0b6819b032e42f477483112e3203dc6c98e7b04de06ac1a790c2884743340b4819b032e42f477483110a1e2bfa1efd0cd00a605a411783df1c0600ec2119009003e3d5c0b1851921a6426420e876f0ebe1e6c3c08fb92ab2049c73d95df034a430a28cc423201211cc0c796e288470f7c7018453219a014c0b4822f02da146486984732192106c2114519a19a014c20e84238f8e3ee21efc453219a014c0b4834b045e11dc23e90d32192108c02085cd201205b408283df0a321d7c829848325c2121c3df8245298e435483e8d1b054a06c40d69439043d173686683c502d2007c7ab81630b9a1464a0481a721aa205c7dc45cda19a4b8424381a721a90f7e86683c500a605a411787db10160f7c86b451980a6108c020822f0ebe203c695852d2b5d05a685785cd0a320934829803f011202440468d5320fa01440b49009140e434c082822f02de54ba503c5cd0122071c85785cd02d24024241824d0a32414c01f8089012202346a9907d00a208bc8c286532836364c6c68fb91cf631643c2816f0ed927ae93e86531ae5146686b842b084e108486990c9219a49f41e485188b9b435c2e6842b084e108486990c9291a43322e6c22f215e0224048808d1aa641f4028824d20a600fc0b490091c0603f491c816f2011158e0b7966082d306540b4418d81ea01c20b4c01f1eae09348298089012202346a9907d217a063c77487bb03260212088c5632a55036600f8f57024e3ee206ac4332dc501a63768705229a3d4200fcfb902ea254403481a12f3a022ca1790d3003e063c7748d3729a6281c85781691cf6044470180f3007a048406c80d5054a065485e880d0f1a435c96f818c81b3063c7748d3700d20684a698a07215e05a43c2878f13d6365200fce7b0906123497090d5003e146cba3406992a239ec0c78ee902ea430c2e681a31f724354090809d039a065485e836703021e943d3878f0f0e2fe48578069091a124486990cd0862354c90d975b05a20dfc4984069813a316406c8069056257bc83e830b2a5917364a88e7b21860cc40c78ee9007a05d469b815329a6073ca1793ab1f7200cc08e80f30222434c04e8e030b9a435463b851d219a4b843ff816b0852543409286cd0f0a09bc1ac82050eda08ec85745cd813a123462c8783032a1e8c2e690bc8d3f1a7c5de49eb9a6e57bc5fc8315215e27ac8294d9381fa03dc7018d8d1cf5117e0b394a688af0cac579952b012e115c22f93550161301e08295870f52301c3c085030a1e5b8c6c990cc9b2f064c7014d95832a42f26c9d4d9261e39eca04848318b1) (ReplayFast.packedGroup 6 0x502c10540eb82524bfa06ac0fd01d6380a036c1990336380c07e806d070a034c2aa80451a6e34cc77493b92dc613fcba889750b2214b429b90d31f7211cc4ac8433145e0f9caa083ef1cf60f0c86680d5092650b452681110a9e0e741d18a431432280c8ab9622822328bc2a98a4f23e218a4aed8a5081d7011407b8e7b014203aa036c19b1c0603f47dc80d3033201b42c890d3008a34dcb71852d0a6e11ccaa08959086658b48668e7b07ce0f0c06a848325624afc376858881ab504c62c406d9dd2048404c80fd01a615540228d8b1a6a34cca4581c1296e52e403684ff09ee1ea43d6862d219a1e8441d841f0302060c091825705f210ec2868235287d034e86a858d008a288a036c0451b1652dc22995412dc501ae3cf8795107e1ea40368122808b3ee40698e7b024a434c03590090222380c07e80d524e601147ab8161024e17742298465219a2f94a8141258222035493980451eae034c73d806b20123ee472397310316140c28790d529b24332088c06b201204448698591024904460698e7b022201147ab850f219a11dc2324125822201147ab850b21aa3ee40359009032e301a088c06b201201147ab816102221e543d4816d01a639ec0928d8d02221e6c40a89eb08ca4324866844b09065664a63412580d640240228f571f725cc423b90d2822301147ab806b0222402206ac0451eae01ac804879701aa0446a3b8fb881ab1e5c09290c3008a3d5c06a834520fa04443d5806b201205840698e7b1a6e142c28790d5219a12bca6382c9059e05140b6d0d3020a037a0a2c47908c903560359009008a3d5c06a8fb8824b01147ab80d31cf601ac80481b11f721fa486a411180d6402470180fd0f560114adc8f5681af043c23284a30c66125a022c0d31cf606b486a8fb900d640240b7858d02220114869842901ae380ca5b835108a6117428390c92a82433206bc0d71b01011608880d31cf606b486a806b2012163406b8ee902e60154022810f0126106421890cd0a0e0d42088c06b2012035c77480fd032e380a06bc0d31cf606b486a806b2012035c2c681c281af01ac8048167026a034c73d81ad21aa3ee43d6883b2dc616349dc95c3219a5504229847d296e380a069cfb9024a3d5c035900902c203dc0c8806b024a3d5c804816101ee06fc06b81251eae049c04e818104b22d54109830b00d640240b0816d074e051407b804d0f521eac3d687af0f021e543db87eb01a651dc06a864d0dce139c17d81d10dce193485787e50652044401f905283a301ac8048161054a011469a8d3312ae41f48ed822527ce1f340e89053047622140f886b706a5084e0359009024a3d5c0b080f7032201140a2806b201205b40928f57261a42bc06b82130c9a049c1d3809d01ee2d540c0843d04b20a940359009008a34d469985e312ae41f48ed93fd27ce1f2c829915d06ba4a9c310827d070a0c3c14d8a54842701ac80481251eae05849b141918f465492092c06b201205bc0b681af21aa05140948d37238a1b340cc81971c0606449ff8321243e0214402943b024906460a281971c0606648e2816d035e4354094817300d6402469b90af2b064d8c3d5849124e643340ab94eb0a2e147c191808482db01ac0a280cd037206cc06b90c3056241f41528045290e15f4112969b12610516035900901ee3ba49148ee900d640240b3936300d6402477480f72eae035c32684831dd201ac80481672bde05147ab8121013a033469987a90f561e849398181030613940b683a7037215540c892e121a65b8c4f5923d1c06211c2ee968729d5064628d930f2dc505b6035809d1dd204843d487a1030610f406b818104b21eac939864d090605147ab90091a6a34cc86181af21aa117c24890d3219a5e2c70185dd29d618b43019432828b3ba4090806b2012059c01e80d7013a03dc02680cd1a6605140d983a702da1ea43d587af0f021e543d0878d01a651dc06a81810c9a1b9c34482fb022209645fc87e482db3ba40359009028f03dcbab41118a06120c10982170ede1d6c20c83f30786103c86640d780d6402465980d71eae05843c087a92839035e035900919661e043d480d7035e43540b7858d28e5035e0a380d700d6402465987810f5203dc06681b902225e540948d3711f6487c28a89690d61051e035900919661e043d480f70321035e035900919661e043d4816d00d6402407b8cb301ae41f40a390530f0a087c3dc8227069e0c2c220819701090d3e0bd804506b1089e0228938843f1e043d4806b032240220a3c06b201232cc3c087a901ee051c0c8d7571dd1051e035900919661e043d480f7028e0ca40b6d583215d051e0a38f57068642bc0b4c17b22dd051e035900902e645bc088d0af02da06fa06bd07d00d6402465987810f5203dc0df806b201232cc3c2879901aa3d5c3e08cb520a6059c0b68ee9215e0ca48e240d582c2325a035c01f1eae035486a81a71f7206a486180d7022241f41a28e7b0562140c0b2850f028e43343ce879b0f8a1e1ca4f806b2812087c86985bf2add044606a90d50352069c088816903ba49720b4c059008a3dfc08882a501ae007c7ab80d521aa3ee40d38e7b0352013c02284190a1e4334218842f21a6435c86494090082527c3c2955f2ad242bc11e973720a640f416b411181aa43547dc801f1eae049c0d490c3008a)) (q (ReplayFast.packedGroup 6 0xd261db83a7072e0a3c2bf91bf07e60d2455e8abb154a294c64f86b50fe10d262bf91bf0692108c1fe975088470e5c11d43fd87e60ff4953924d114e4cf21fec349072e0a3c1fe916316b50ff6147857f237e14cc5b24349872e0a3c2bf91bf07e60d241fe845f14fa226c42091770845117e5b38b9117764a9c92a92da87fb0e5c14783f308be0ff42208bc488bf226c8bb92a716bd110664f950686930e9c1cb828f0afe46fc1f98349088229f4b494441851e0fcc44d9177254e4e2c5ad434996ee0d245b38b5716ca2d8c5338b5d193e10ec9a185970c8e094c8ff434989060bec95382590fee1fd492687cf23aa1f8c45384410dca191c840821919760d24121920b056e058c21080f929c6117c3f6830b29e9117e953924d114e5da464f872888832f4c9ce8bd088474a9cab0439785ba0e5a20dc74f27e50ff62bf899087e715fc8df93b916550f7e4e18a62870f5adc391435387165a321a7c2f915250c3e3668d870d610b3e31f825d0c3d0b261cf81f727161f0a157cb67051f0a3ca2f86a3076a587c32e96370afe10fc26985e10c6645fc989837c851f32a42a9427d95d62c841a68bac843f2aec5588aad1566155c96b41f199fe0cd20e8d4fb2b9a07442b8821e83a307c47f1838503a21c6405e8261089e2044b3741d183a208ecbc3854d17223f8c4c78213174214e45eb85610c9207c425f8d85165a1b8439d88b1103a345c5e681f90b6a0f6c44f41f183a207c4ae6823b8aee08d68df969283e33f8c0e8871903e218d4562800504ba263cae68227889215d444f41f19fc607440f8823b046a2a8c11342358c265a9a113c1d103e2153411395cd174208d4bc38561157a09f42b883bb224109f6bc38ba10ac21924b0e8569116220843698495179a0fc48428c2b0eaa561211dd5cd23d2087a11ac4c3044f07445c841f196ce07460e8838903e25e14a7d93b916ca15bc10fc52d2c3907c60e8838903e23f8c13786c116b2153483494fb042f18a4324870d0ac24b64451889b103a20848a591730932487439988b7055e1a14b3c41f19a4e085c2ba95cc83a33f8c4888af715c6070c576871903e211244618a9503a257641d6864b042e155439c88ad0ec215349829068842f3f8c109c7190c6a00145f441d183a207c69e781f115f2070c57691bf0aee57320f8cae903862bb438c8af71fc60e14397864929f635642b08a951306230c9ae9069086e02b431484c308c6206c40e914b11461ccc33e92d88387084c57495cd15c62bdc7f1838529f615640e195d923f61924573962f152a0eb4b7641c395ee070c57581f11101084e57b94fb15c61afc0e895d92d0a2b620e8c1d103e31d449e741d1a9f64a542968aea838710f4a7d91f710f22be442488a5264e2bc429992bf15e905ce7389020828b1b9c6444111817e580a05cc0b91d1a06540a28dab01723a340888e8100ae392403c807b1cc612f40b081bf0f560d6449c878d0616316c71941458172066c74640b9828a398c0c981451cc6063c6d581111d02016473980571c9201e4719814b1cd223048b780571c9201647398e33029639a4014802b00f601f4638830b18b61e443bd8173040e0fa41378453017239dc07f8467003e199c14641739c66015c724830b18b61e4442b80591ce6016c74c85a51d3e08dc2e084210bc9052e13d87ba828b015c724802900f605840a2814b1cd2081413781c31b56500cb1e8e331182016c74c80591ce60cc474f8237084245242298172838705140a58e6900f600a410280591ce60324145801f0466040c0e180571c92058402d8e99066200f40b993db1d2d05ce015807d07cd052e02b8e4902c2016c74c80591ce601e403d803f046205cc74b81d1032e38cc3dd80d904de1e440a5828f1d35074602c8e73028a015c7248dab04f61eecb1e8e3282e701647398231007e015c724816100b63a64198841b02e636aca01827b0ed249cca758e5482e705cc0e1c1971c6505ce02c8e73046200fc02b8e4902c2016c74c807900ee01ec03e87bb01b209bc3c8801d051e11dc74d414580b239cc02b8e4900f201dc03d807d028a38cc0b99403020631b400f81c31cd21eec13784770039070e0128477263105ce18580571c9205147198c5b0f2200f40b0805b1d32016473997731d3d051618580571c9205840888e8100b63a6402c8e73005601f41948e69028a065c6d5827b2e9e16ac3dc841b0ef23a5ca8f80b882db1e940c24145832e500a088c05900ae177c49440eb83522d3a06cc31518b5011602892f2803f007c022806d8a5a288a00fc0eb1dd201b480480d9003e3d5c4438aff0f2e49cc3c687a3032a064c7dc90bd1c0602645fc8ce5235e42bc861838719be45ec73d40eb80da063c80440d5808a34dc08280fd01ee434c7018e7b01a711dc6b8406d81d63ba47dc81112772034c06a806d217a06f40228d37028a2f0ca4584fd033a0c2c18a90c920a627ac23e94ff21a61b2c60389611ead0516075806d037a1644869814513d606720a2c0eb2dc504460758ee9277201b485e8045215e0c445148c7f141d03ae7dc8045144601140cb81110d9a03ac519852d0e0a1bb450f40eb9c0601b402280eb06523d5c042812729d61de4092c52d2e5904460cb8e0301a6035403690bd008a362c0df87ab24e653ac042826f141e585c1c39181142e) (q (ReplayFast.packedGroup 6 0x1924387805b00b2015c72185d312f627a42ca86230b5a0ab47c08611214d0ab602a80b900b60164025805701f612242428f7d214635241ae8163055a1b42138c6b523aa1c3c0e780550172016c02c804b00ae0fd49718f4f02c6124c45e8479092e44e407d848526061dac3bc87850f7a115c138872688af073c02a80b900b644e407d8059214619e42cb802904de474482193bf08ae387a138c05b00b200a403d8cab040e29ccaee82712085125e24485c1214d11e623c93ca892717642e2847989124502145c3a7243a22bc4278649130e016c02c828b0d6a223c2e997968517016c02c89ef0b32174c4fa4011931e073cac2897f01d600444c3421581d6261a008c62f039e004403b805b00b201ec33c8d252ca60aec1794011874e4874457884f116203ac0e78055017201e402d807b0022270c1b186f9019f43c424490ec8023073cacf83f50d6a1b742cb91d50c92015405c80570df64f2c2e3834b25c605c42448f81068623dc23c826f039e015405c80590096015c06782ad002216ac639906f16a20a2c71040eb839e016c02c8055185603ac25a92d3228626ca075c72f042a154424b872f01d508560e782150883015402d849c842b1cbc0e78215092e1b242a78aa90b010856397871d098e154a0e7c44109261c7410a8755039e131c2a980eb81d6131c1d3805b1856155431988750b02149c06485690b6a120421b856d0c464c9c44d914b0a6a279c4eb8cf7137115b603c807700f601f44f8938d139915a603c8027005601f41f580490d96270c0f28143033a0e1414483992dfa19d41a586410caa15a439c88ad0ec24cf22b4c923129a5a5c4844527932e149c4568535a48248744d945278ec21afc5fb936111dd131e2a683a700b630ac015805500fa0f9c2da84c70a4e151cb4f8c2f0b11149e2b885350a4e14b44e045358a5a2722293d4a3099314b44df44c793ce27745f086bf241d073e03c80770882124c10a84c7039e1c743aa84c90ae214364b9852d12c9132602d8c2b12fe25cc4b59071132d131eb3988d0842b110410a857711a108563a884410e7e55b424980590096015c286852711a215f42b48bc3117e27cc4e989c5126a26d47a4919b2da613242638215108e212429a876b23aa22944268899264e17aa2b4c44111a215f42abc9730a662592293c07900f60d82286c493088215542bc88750a1a259228cc8e111a64b5c46e450d930e1ad44b592d112a9124e9dc849289ff275c4a483ad120913de02c80550caa0b6a260c05b00ae1a8c29344bd8a725d42249c441092627e43a8849793fa016c61589f50dba278429689c7092e21d44db8acd0a9a275224bc55500b630ac4fa92411162207432186dd005601f44d483e723da16d44ea89ef0ada5b2c4db44938ea6261a23cd5891251119e5f789a888c71d444ba44418882016c02b852312c911062968972883714b44dd4413935a2f8c4d743fd8dd635121a9d3b90a5a27121a4c1af12c10b3e31496b9283d0abe27487190dda2d4a11dc065076e497a10fc21f000a15fc32e87430d4208d69d98552843f15fc03283a31aa9001603280c910ea1c5c32e8065087e0b3c31a8005043e1bc46bf421f80ca134c38b89670cba10fc167859f0afe574cb444065843e1d3c032421f92de087a032c21f0afe4a8407185e10e2e22a4319922b0cba33441478c3503c2019411a95c7297508d698a833503324e1a032c28f00ca087c269857f254246fc1ad83a51fc608d4a8481a5202a5d4211ac21f245615fc95080e30e2e197466885e10c6630d401b88a9235649e41f986ef12de104c39e808f02ae4362032c21f0afe4a8407185e10e2e22a4319922b237e197466883f3252a54dcb1b94250e9e0e9c8d58c35262a078403283a51fc60d6cb498c63279e2224b928b63043241fa032c06503e1087e1a48235055e08d410f857f0cba08ec5ab874f2c7108ee2bf841b06a60fcc2bf865d19fa08ea1cbd2db0e2210ec12991d68477299c5ae8aa50e9e18b4388843b04a64c6c3a48b63074e480211ac235069208ec1a9c74f2b7908d611a83530e9e4a521a9c57f046a106c2bf82352dee087c1f9839706a637c21cbcaad0e9e355498d838515422e321a9c43b0afe0fcc32e874f1aaa4c6c3a48385074e0d4c3fc8849072e21e4689439797562a84558435385f64a9cb64836e846b0d242bf823486934ee41a983490afe46fc1f98b8f14ee0e2c53e889b22ee4a9c55d92f10b7a1a845d693b323d62ee21a9c57f237e2f0c1f9834905f6327c38686b506a64bc42de86a10dde29c45e08ba727660e2c22095d517650d4e1f982fb156a29c41d4835286931c741478a670afe46fc5b28b57043e0fcc5af934311461f3c2998b5b2a6e16f41d38aa504a64e2c5b1864726b50b5e335861e843f15fc8df8397051e0d24a9b821f16ca2d7c2998b5a843f118c2bf83492a121a84a9b91bf043e2e3c53b8bad17860e2c8f5970f1771087e1f982fb08c6327c1a482dd0d6a0b5c1fe821f08ce2ad210fc3f305f615fc2318c9f069254243509537237e087c1fe846787525a3210fd70f043d0b5e2bf961f2a6e197407382d70c3a5d2401a91d888c715fc1a49537072e46fc6098bc486930e5c2bf91bf06925a4a22fcd8d034a06721a4c3970afe0a3c1a491bf07fa108e9dc8b6487fb15fc8df838b26d1) (ReplayFast.packedGroup 6 0x1d5402a80b900f601e4008836300b6015c4c389111252495c1a68fbf1ebe43b404e8127030232843d24011804e0094008801b074e13dc5ee4011805219040128027003600444c7893f125202bc37088eb23c222b43b08667073e0162014c025004e006c4c789292772261c0a1897f005248341cf88ad0ec2012c02cc891244a25e454689548097006c49493b9130e050c014897f0e5e004433782e9125201641dd934511fd0096494802700361cbc012825b07762f74137861500b2012c02a80570dc222e447f893f0c96485417d8077116222bc0a187cf23aa1f8c4bf90810432484421091db1cda3d141a380f90482058c173414380b601649af407780f2016402b807b0eaa0d849f74025804a24a4013801b0053335c475893f0ff625fa012c0250052009c13683fd2772261a013c01b05fe4bec97c8265131e23ac47f862b283e226c8a592151251006e4cb801b11a201dc01381430de2338a0a1c7510aae261a013c05b004e00ac02b81cf0a4613ca03bc01100ee016c02a807d0285073e013802b0aee58ea0a1cca70043153426f401b802201dc03e89970286137c2a6855108e6073c2da8021110223742da865125ba155410a80211102006c2da88de842b278413889b08043194496e85550b062574010821504e3272c68889da842b106c68884c8839f5d441a988810a7223820a1c01100b6015494a8ca709a6087c2a98d0f12e9027e14d819b225501ce9429220804355b44fa805b00b2015c4408937138e0fdc8518f7d00420d141db911e803715e42be88d48023073c02d80550022006c039809f04e2114c0a192330f92486c156830d0aaa0d0c2b98214868724b448083a912890ab684186a30cf24e3c067414380b601544ae86532d3e47bc238814300ee01ec8aa82f28287015402d895d2d3e11c422484ff0286253447c864b119250d452589468287015402d895d2d3e11c40a183ad11fd09c600d895d10ea25520a1c05500b612744dc409f803600440e7805b0056015403e80b9224a447c20e81431e0609c4229809f07ce44620a1c143061600440e7912500b6447c02a80b901f6016484e80571ee200f40af8c5b0f225dcc89441438022073c892801b2c7a3c0c02d911f083a015405c80fb055a1e140a142ad80ae3dc40af803d00b24274022912884e303ec26688230f02050e62c8fce813f11740cb8e1880e7006c00881cf00f2016c02c804b004e00ac02a805700fa02e44c786312cfa46841388143251a0fac41482ad1ee2449484e911f1e06419488c80fb083a047c0af81d304620f1403987691e5e1d6440c845507ba116c04f83fb22a227c2156c05b00aa0ab4186c4712d3e2572156c98f2342265c47f83af1251006e1568011003623444c78801032a59ca00dc2ad0036263a156c011039e14344689233055a015405c805b01d60ac4969857111fe567c2388a9f1316265c4b5871d19ae224a145c62b23f103ae8928489223d033e03b807b2b9213dc179401d84a6218a008c1cf00b601540088555096a4b4c00e91bf137226c42ad855f0825007602d80550aaa4b4c25a93b913690046075895d002203ac1458343039e007400d88e52ada22044e380cf126d00760e782ad002203ac14583432ada0074acf8d05004327d44838219126d00760e7801101d60a2c1a1865100ee01ec00e85510c6619dc17983b711c900760e7801101d60a2c1a186512e0a016c02a92d30e820e9c00e89a9134623b4318967d185a1b2448986571281007603c807700fa01ec00e802b07d200a410381cf055a0044075828b068655b402d8027004244e4837913307ba363c4f789e90c6259f42a785c30286246c4e68f0b061a4922010c0550172016c24484c3258e00848974343839e016c4fe89b90c62006c1388c2b0aa2200461689f113ee26ac1d1894d13ce189432288f50e26095c261865e8517234402d828b185603ac0e78343076e2574156897f1252086447f43438022265a156c0550172016c02c90a30912429a145c011132e03ac0e7828b12ba324402d805525a615dc47088d90a66288a145c1cf05162204468428b81d625740e780eb00f619e44b2828b08a6015403c807700b6015c96982ad03520edc814836105e64fdc13780c926fa45c2156c05b00aa160c96940cf80aa02e403c805b00b2015c03d8361019e35241fb897e851701ecab686790ca21c5c3868077004a00ac228828b138a26b45c289c10d6a10e431492d911465774128861f0c6a0bcc1db88d8851755b402a805b051626644d292d307ee44e446981a9133e1644814428b804a00ac228956d00b60a2c4d789d107ee44e426189ca85171944ab6871725ae4b4494789b513e619fc35e88470c8a31cc61f89ec842b15fc28c896481d7073c2204011839e1104075801112ba006e0e786312cfa09c403e802b07d6009c03c814300aa02e402d801b09123c1c27e912e8037085400d4271acfa00a401591810d9e0e8c2a895a2803700ac03e83eb251a44cc00d906e842b015405c807900b601ec3278c3306be0d74067401b80b644e402a80b900b2450424b801a802303ac0e7805501720e9c02c805712ba487445888ad00220a2c10a8271055a12247c090a7068624da156c05b00b2015c6a4893684e31d8442f81cf074e09c4156435d80b6016402b91391f02429c287892e855b)))) (q (q (ReplayFast.packedGroup 6 0x642a8813915f22f6c5b48abf0c4624c4ac541398b4a006404d855109a610fc29f8b1513b257940648af9015a5e1c2d28a3f17b629ec5b486230e42095c451848f04fd04de2698653087e18cc25c85e1027621944ec85b72626064c80a409b8032154404d932717b5026e5d1889b108214fc51a87f280335b5410d809b0dea006204dc29d17b5006610d80191726149c272809b25f60bd48ad86c5026e42dcb9c9327191214244f28d20826f0e6412f843b106218d496a401980322da204dc3dd0d8a211c422884910be20bc45293790a020c549044019843604dc29386c504aa169c00c889b01360a74a108bec8137006444d882d103604dc12a85a90a4e07a42d3803f05f2086c137843b09164e5c662853508c2040418a842d02721da493994e90162026c1b84139853a27ea00cc5271726210417c86c50b2a1c44272915b0ee21424293813705f209542d385a9172621048ad86c50b2a1c442728771052a10ec37b801908c22074451848b17b5006609b842d0a4e09540f4803f05f20d943628019027214d40b888350fbe5e1c18c40198b1614f441b88090ad613144f28018852b0a7410d425597260f1c12a86010be6149c17c821b04de04dc36285950e2213941ee91fd19724de465f96ff0ee2218428486f7103e20cc230853502020a54b90425589ca149c17c86c50b2a1c441e382550ee10f1e10d852710b24de41e3448b871248221e3c3c7053a2fb21e3c389108509565c981370b2a1c4421d86250ece0f748fe9379197e5bfc430842d0a12207c230810109161ab210dcb930c4a149c53d81eb23fa2f1a0bfc21b0f8a239a09bcb9309ca149c36285950e2210ec1ee8625198228ec903817f10b22184214858b108220cc2a18cc50a6a026409b89e504aa20f43d381230a125dc40c04255820200ec413877b099e02c424584870ece0f1c12a875a8a6b05ac662452795f62c1c9dc852d15ea2c0c3769739161e1b243a987008a3306ec0db810b01d9143621f89de89ff2ccc2b08b30828700c401680bd028513de0cb833a899b01ec0ce44c98b220d42260c12d0339129e2ad916706f10a5614a8838874715445c7429d853a3414ba8405780ae40342c5900e853b0a746828a32853b129c68283a30c7a5b54bb784c122aa15442a7825f053a0e9c51a8737115a47d46f89755229d130668284c1098f153c6f844c19a0a129cbb796d5159a499c2608b4d0aa2311a260c3a724be2f7225acbef1725129e68283a30a9e545cabf8d550aa21d046f88c47191e5c5a24ec175285d0ade375863a85671b345474219a3aa1f3c32986dd0c86094c1d7821924220adc15983f1019a0b746188674892f10a421691368927192cba144858b1a4382187c12d2c350046008830e8427004410942278022089a1f2c01107c911e60088cf888e30044667446780222aaa231c0111899116e00884a6889b004422644578022572a22ac0110cb11146008970a888300446be443980225bd21f1c01107c5106e008907488270044b45440d802255721fec011295d0fee008953887ef004452d42ed80220bb21fac01129850cce0088332878b0044a03435f8022492a1aec01124850d660088f3c853b004414e4353802210321a6c0111f050d1e0088f7e83f700440fd434380223dea186c0111e110b9e0088c6a855b0044772427180223b5a10ac0111d91073e0088de282c7004444a41438022360a067c011113902e60088d7e812700446bc407d802235da03dc01110f901e60088d6480b7004444f4039802200e2015c011012500a6014802b0e7e4dd2015c0290ea218cc3288717005648649bd805b00f24f244f187ef254201f4b2080290ea201e401587170d9a4dec2ea86510c66486403d93c90fde4a843a78d6880fb1944015921908c600a203dc0111ef6246203cc02b26f619443a5921900521d3c3a8871700f201ec03e92a129e65a2203ec0112ea221b43668c5f025a02e47bd807d079a11bc6b140b98c662464ad3861e80f701e4015937b0ca21d2c43682ff0e2e565403d807d80220bfc366826b04d20dd401c812d066d01ee36686330ca21c5c48c861f1eba174409693cc80f300ac03bc01105fe1b346bb92f880b700ac328886d24324c0409892ff18bd01662c890ce80af16342c890ee809716342c89120805700a439e937480530e5417f86cd009600a44de953f0055015679a85911f0100ae015804b8ca24e22014c2ff07661b343199375076a00ac37491bf008621b49a087c30a8a00a2015c65105fe0ecc1c980110c66573cada8335049654e433840298e2e1ba48df87510b92160c8c192c91609009e802858b20050096328861e80375d1489d4011804a006c00885510a9e01f449486e100560f9c01397511396341440085b509ca23c41d094ef13b613d448b4027803600442a8854f125200941d593b90e3a01e403d802710021d4c1c283a106b2491c2338b4d122a1a444dd4027971e2d344e94025803600444948973127e00941ce83a7075e571447f4025803615442a78955169a25aa008c98f0022006c012891124ae24a2012c025004e00444b9891112fe24fc00d86dd0c861b04014895510ea25742b08733115a1d842a6916112d623aca3092fb09822592014c9290036015403d9235168e0e9c47f915511a2033ca35402780b630aa012c01b0e5e) (q (ReplayFast.packedGroup 6 0xec0098f6b02c2013c00f93df21c64ffc0428299150d01ae80d80670aaa3f240cb8e1100d24b040098f6b1ac201ac281850f220e55bc25084310dd6103c01a83d1065a1c22035c0fd00264a0c7b54069813203f401d80131ed6049c0b0804f2ea252dca6a8d15256e0704282852f00d21ea4a2991050f4211641ec818303021d5c2a0825705f608440f381d480d3004c7b585030a1e03448834067a036443c2c680132cee406c0098f6b02c201aca3b8fc88083031c80d401380ce406c020910f0b1a019c80d816f002601a4020910f041e5d44a43964301a2441c20f85072b8620dc41e880f104e0fe41e194b101f2442a068d30f22fe4534a4294908027019c80d8041221e35842c68013220e147c28b80d1041e590c8e28bc302521b34196870481a30104887806720361634281806901a2114c09184732215048e0b78105041e132a068c0d10027019c80d816f0082443c2c6850300d2107c09188371072203c939844b07f244141e1801302e2442c21983e72036114c23a94231c2105c62818069083e019c80d816f0082443c2c68123107a209c07cc105099d031e07e82851c2101a6034848300ce010488780c7033a03e48858487220e4c3cb2140f9a4fa590a063c06720360104887858d00d201041078bc30dda590c063914d0e01031e88791070a42121c27594b1221501a603491c50d9a521c554975080d3019c80d80410b1a443a033c18f01f201040638fc91df605ac281910b0852443c2c5812310721e34939883d2bde0c2c0c996432ea2384403486ed020241ac03394e908a6021495894fe81f3010408c849d033e063c07c40c7a7563f24020910f033e3a340c780c72216055608c80f9ac860f6c219847309be5504a7b40d1aa82441a063c58b085203ec246831918b1010602081a3018e03447088101093a442a063c0c71c2203460c98040818f031c02080d1220e146c1498b130076438c0b8964305c6536424595411d1a1da4229954281a33f2404c803b018e438c0b880410346014c20f80d1180a1dbc3b587790f222134a7480b304de114c9808efb2c865404af7905f061653fca4193b92222169484a85c10bcd034624580c7808205d40d18d61018e425407c80d1220103e60d194d314ad031e4b0869304924bfc63b8033018d03460aa8e8d1f92027402081a301f20cc415881d701a21e149808efb222205ac216973a81f303e48f290bc83af08dc888415592a2010680d842106461014960821d02aa5de47e49101008206b4a008c94808305dc0b783311d1a027433090bd049e09fc08d8047220a4444218804106a2527c3c280450ac6425411e905f03ae0d821a8c2a5056255ac84a4155a03605bc21090e302aa06b419881bf0f5a4444b3287091302557a0aad01b080a4b0410e816f064610840aa819d280211dc1988350880b406c19184051f925de48808461220e10840b781c10f521e042478e8d013a2494823950f054a42f484a824f28ba487a247c4af035a4eec64a440588c2441c1918405035a53640aa9642880b1184883829320360c8c2108331290e1012230c323290e107c80d80530646108420297792c86406c210816f1f9207043d48781220211840d68e8d2ab2411c885827f217911861919458880b3bec01e901b02de122ca294351a1c63bec01e91112cca090c3b5884d2c8658b42d285ea86470d441918efb007a406c210840486a3123c6b0835112c21184191851b220e107c029901b02de140c210964308fa1b340919751107a1b2c88894ff0636417a247c35108c20c8c96092ff2c8600d495e435188c2146c883841f2036147428184210af60d449609307038d11860ce83238252145428e8d6120361084191832d08090c8e6b0803f20be0c8c8e24421820a03f407b910b1c2250047464405a1c6146c883841f00a6406c0b7840524710a4e214846127c2442a10ec42d2221052624184a3220e12948878511024e05243cd881508964414888842107f20f0c10e42859ac2041408180f7221642f4746848f1b1a0a14149849f05d2531a247c10508ee442a245d0e3080b090c88842e380a60cc4a6c910685c319541638672843b10cc1f3406f83a600fc119805101f201bc3e982e30f721f048e885db043901be11e82e080cf44443c3910b1c22040403d806720be101477d94fd1ed604a47e4809900de441421791072ab23a340cf92fe80df1deca9e406780f6093c033806f0915019e883824f00ce3bec037c3292619019e8858e11020200ec0b5806f2ee642547e4877b0f0e3844033955904de40ec746448b885e590a202c10100f6106408b823d02d653f43da831b12763dac7468051220e4254160840488c3107c212910707924412222c16b007a10a43f343c7a9ba20421b8d5030976143ca4e43198f1220ac26742958b1a288a13fc24f0866046c02341c59b360e641ca827f070a288c5108a2d14562804507855b0dc2224c360916105ee07143928a1d143e190c51393b9256a28a213fc39d1b350956b9390f6843716dc222414590da0ef209cd1e12cfe1cca09bc1271479026e2788038803328b400c85a5013604dc09c855109ca2be45978bb117b60bdc0a241e999322be209cc71b115209a413584d30ca615ec04985e108ce2764183815110d6579209bcbc70b4a006404d85512f0e04e42bd81368273) (ReplayFast.packedGroup 6 0x8d420f8ba1172a2e8c5cb8d2d1735107e20f8ba517622ebc65591f8883f141c20f8abf17b61a045de441f973a22b43b084b9083e2adc9938abc89732c9c9938b2c883f0ebc3718bd3176e2f2465586bd1a9908d65928bc7156a2f045cc86e3174d046604583550e121d4417f94270122022440084df046a4ca208ad565174a156c5d8408b90020bfc36683fb011634042a9408b81160fec400830d0aa5022e1fd82ff0d9a1c6c045802b0866135c2da84bb0a8a1ac437485892b360e041c982f304d212e491d408b8aaa200437a82ff0d9a0c2c38d808b01e6046408a810f09b2046c25d85450d6212e436a86e90dd6328c19a8589082a521c8c5959b07020e4c6528f2904d20df410383a70b4a16d41eb8ddb098a1414465841f0a02380220fcca5083e369c6e08df32726381220fc50f083e5a446dd45059bb61414283ca5314c629ec53586e314e9141601d8f29194a141c13c85050a0242b48038fb712ae41ea283cca50a12141c85a45098a1e107c79591c31eb1141e742908f21ba4e4c7b245058a023d52262cb85098a18b45d893ad175d13162628a828a0310b49eb44c595020b3c54444bb8b02247c3e444b985fe1c6c548975b0701118e124824506691186127893281ff4be430a860d05fe0ec497d833501fe108c33840ff99264be4135826900724e8430e8ca302820bfc366871b01fe06bc0d0815728f2118c402809307aa5d4458b84730aa503fe651818f003e0bfc97d833508c2328c1858365002603fc0cb84b881ff03fc13c8a63071e3fe43fe93f72a4912e67048de11b8e373c54e8df68847046ca2343d187a20f3421a436386c621dcaeb43a3809e00f496643a1aede5b541d18df12de60e84b4943a3a7725b54bb78b6516560bec1d5854f2d261afc5be8c6909c24ecc2a69267042e311a1d0c42327722cac1d58b4d0745071651184b900da0e845138a331446071451586bf0976288427284cb098a28b2265c6dd18c112ee8b1806d9466288c0368a1b143a12ec95f8a25117614b4510856f143d12ee1d08a2714460714515806d143628b462084afa89e4c121d0ca3314460714515806d143630acaa085b5144a0f741d082cf14390e86511938b097107165118a33038a28b495f83a0838b1cbc257875310025b5c2a78a13141e28840e28854895f14e451443a1895e283c1d08801146512be5118a25053a28040368a1b03d609fc2a78a2080db15340368a33097612bc50e84c58af246fa257c4af0976288c5109623109222942a88a2b0052283c8b081d7140112ee5108a2d1446154451596f30dc2284a25cc52d143d12be03685510a9a12bc5118a33237e4afc2bc8d62895f285c5118a2d0aa228ac35f854d14425a14509406d80da287a256c87f2975129623993d4894302746d0449d8b5217aa246cdb309fa384a243c48d090e3a3a24bcc8507dd123e75b84fd1f65122e7258fb0890305f48b7447b8dd6462a23acc5709360872230d59b27cd11663198480804b1c5c012444b8096407480f4421846e074c0bf4417882e59a220ec07b2ea6559c16d440781ea0b62075c0eb1d291016498971287f3431480043f787560bec3708cf087b71b7c2738ad111361ca42f685f125510f66024861903b20a34ab943b9874a3f8c009439b8a8a016a1c8c4d32c590dee587920915f503be07786530fdd0d4665596450e510d0627783d4867f1b3438041df8d36077a191c7132ca9027e305809e86330d9494042e389a6297a149c6a907ed0a3e35d8a4082870e7c0a140d582060352142c4270b3909fe31291fc843b107c24b42118d5230ea107c39b051d079e35c8b0a83af0e4c1f241d585321dda0b8c03b0721055601b8a58829315ec20341238e1e1f8207cc711239903960bb83b881a343cc19f90a8810b0d049f740699e7e09ec6e34067941a0eac508404188ba4462009c0850082021407980131ed6019c77d815f2c86064c7e48e11020203d48858e8d086601a2042c0131ed6019c77d811f010a034474680f922164b0429681931f92384407287970f3649cc3c3906b098654aa07cc0f900ce590c219927d08e6137c08c819c81f3034474680131ed6019c77d848301f2048c883850f2925048e068808500ce1284887858d02aa406a07cc5370109034604280d1221e162c885810f0b1a406c00996771ed6019c77d811f02be00f402780e50f3614dc3b7964308660752068c0850a6e021407c91070246442c96081a702163f240eb8483032638440a480d1010a019c77d80131ed6075401e809902e20f0c1bd41d78216004c7b580671df6599c9dd8031012a3844b21814902e20756117848b02fa00aa0b8c03d2ad2551a0a4c10b2e69048e08784a500ce590c239977c81f3021403384af01f24b04087843109be11ccb2140f9895e042c0d39667095a4ea40538d6101a2196c30f847b2a8103460339642810b0344883841f00ce3bec04280131ed6047c85540d180ce3bec042964300263dacaa0845308fa38447e4811f2a76031e4e780e4810b004c7b5850f220e140c03396430a6203445e1406b883a2432034c4730292137a033c18f20363f240098f6b032e384407e928300d6406c03385551f92065c7088069258208740098f6b02c2013c281850f220e1284218840f006a021408d841309be438c888845304861f1a042ce1101fa))) (q (ReplayFast.packedGroup 6 0xa5649881d4804313ec91f808b27660082095c66909f648fc095808a83c301640e8812b89a20082045c0590e3219a4331856f0ea2581404581d10eba262c1e0854d02c62974069ca7f0339022e2bc87512c0a1bfc37e8719183e19a4331856f0c3e13ec337808b1a720ef485890131ec2040c0698a910a8a0a5487e40d3877a34e438c853f03c204ac0e380d31f82120c9db8e82811701643a887190cd2198c2b7861f0cde0d2c3ae898b04d609a4045962b078255f40249681054e00e42778a9105ea281450489ff1a06282a2bcc4fb247e15348b184de82570c24095819c8adf13ec2248443247e137a2b6d5290895129664d8f8487a70f4c27884a48ad701645e2456980b22eea2b1c05917ad144628881c48aa314b4ba8406b80d65054932454f887a4584451889b2e56351a29bc0591b0a30a2283c65505da19ca27cc059193a2f6a1dcc0590771131e02c9692897701645d743a1a29a1c1a13cc3a104f237ec13a8de484f309ec13c90488743415c85882771c150a762838a6c84ff2ec459083ab16b509ce7c78fc281f3521c0d9405981f2016414e936881f3016414e80f909f229520fad1c9056901662a88059098e016431887532cfa153c07c8aec80b307d46a7827f00b214dc0fa82732da909fe27c81f484e71cbc5a684f916ea0e8469c41f581f214dc25d805927722bd413981f515e109ce57a84e525da2114417884723aa20742ad872f0d860f7413f95ed04e62a5c956891c897701642b180f915d612ec3788c8f15e207d49e745378a6e13e4ba84059988e03e427c8ae6804f009c2c680588ac714b4ba8852d09f214da00ec62d0039155e12593e8853f337414f453d876a4cb229bc0f915dd149e2968a8a863b0c742d944c58a920d3225dc0f915f112d654883368923449c2c69020891714bc23844878eaa1bc4b2e4447a31e121c748849122350e7663c8bbc85ef4bec2a380ce828312ec24540f9888e1b243a681c501f20bdc22340f981f25afc07c852d2cf503e60a080f905f20d9422387530aa212d41ce8447053a29c4534855b0a6d12d62238551061607d45df8b8b0ab614f21cec0f90aa2050426284b485ef1d4c3648aa88283111c18581f5003103e62238527088e0c2c07c814103ea2efa0a0c30b088e03e42ab855b03ea0e7207cc569088e03e42ad8c2d16bd03e62d284470ad607ac0a084470ad607ac362856305ee1b8407c456b853a30b45334569888e155e61685568ac71544b7f8b1c873b2d842a7839d2c0215445da8b27156e31245c5453d888e4ab42a78bc9176a165c36e8d19108a456a29ac2e50fb217a20a0c54f0aa205020fac551053a1d4c0fa4527985a2da2099c1330b9d111e14e93b906161c545e18a770a7a15542a8854f171e2ee48ad884710be172c5e586370d9e158c5ec8569169a09442938257074e39d430f85f50b0e14d4a3d84472b45158e0e293b90a7a2f0c2be97408a7b4ee414e8bc3038a153c5dc85630a4e29dc2a88b8f0c5a456c423884b249a15a45ec80650a7a2e7c5b29469286657a45e84569a7722e3c14e8a7710be172c5e586cf0c6e18b4185856917a233b4ad294548ad3165c321895e8ac7156c2ac8bd900ca2e7a2abc54f16b9083e10780648a871c3c8a5933b0ee114f61da839d1a760df430a86a3243114de27286c90e22456c38096ff108a1b540f58b4b128614da00cc019179d14e610688668a6f0a74530411181c2044229ac39d16c914c63ee95ab051d14be019802d00b5149e14e8a7704a6095c55d937316c9147e78584fd2265146e0da916d1169145e70b858b1c29145637684788a230edc63142a7854e405a284c2ff26710f1e26983c68a0b0e7c179450182ce1984007952689eb049caef42a98d9a0c74358406f855201ba26ccc2b0ea9016602c900489af04fc0ce44c58b2a0f7421d862504ae139438985cb03d613d442c96ff0e621d9a228c0e308a112ee7258fa30562393225cd05b06ce3e7a252c44f0071108e564854a87474b0c10b4391957e48341c88ab915321b848f08649155e2ad42af855b156235bc5594391a41a2ae49ca8737243a2aec36f8aaf256a2ac212fd15d0bf250cc55e829d14a5080625f858b161105ee316915282bf057c1d14141977e2e24b7f8bb282330bfc01486ab0701043e17f92230d9a1c6c1be838128160c3430e839b0e821ac2077c2ff08c2043464095c92371022e38d92bb021e262c0774029811600a4049d5632ea100a617f86cd012651240148a450aa5024e17f8381038a024c9ba40ff9b3a37b46cf4093828203fc0458141194609ac13480930c3a04fc01c958102320bfc19a825f04ca108c1d395c10d9a01f436a96c30c1a12fc3aa90730aa205ec04480f3021e13649b383c91cde5d44b6a8a350e6e22cc3b297a10b2614ec29b923882f700ac26f8201072221ea0a0c6cd01160464ada860d0c2a0d8433982ff049a0ceca7693c913c609a41358755027e154401c84df07de21ea08cd3b504ca097c0a080870232571cbad414185fe19a408c817b067605041c0808d04be09a4252936682830bfc08c817b02fa1c6c26992fb14ba0672045c08b06ae04660a08ca2811704642a6808a88c72adc5298abf157a2ae43138d508117022c1aa86cd2dfa0bfc23185c908c20464a5d93b504ca1c243a8833503fa341c400841f95fa) (q (ReplayFast.packedGroup 6 0x4cf435f88a12c0e01c20bfc059074a18d42a693b30e32152c91f84fb0c26137cb0486a5116a4caa0b8c75100b200041d28549025a066c0ca854509de13c423884e9070a1c641a58adf0c6a30e406f867503ca190432783bb01f6112c0b8817f0a5a2ac20bfc3ad02d105c602c817115464cf445087dd19ce2be207dc92101f605fc56940fb8ad64cf444d914b01f505b602c8aa502da2e1456182cf159d062656582cf158105fe02c8b7b24c2308a0b8cb7b0a5a2dca0b6c6df23c222b412f8a9482d32d6c2968b5e825b1c6446140fba41a30248f040df987259d2045c8c315be0efc2b6407f9d223f2cb5a8f6c80e32e145b9821716d501ae76285911de9013669c83bd03a9012e38c861f006a106429f81930a96063c5b6964d1c76012c13682a5009a01fc0358dc91b7a368c6d88def013a03ec038407f9f863d9c77a905921223a1c04e811f00fd01ae06c8e3b00d63e947a19093207239ac76d8b55047a1e8c222406b811601aa06cc1652e35022e11b823120b901ae080875f02fe314c0e98e64809b43ec87f8e0b20ae4234afd8420809709bc174804b1242382c7e08e831ec23bcc07a93848097012c0268fc31c1a3d9c77a90911d0e02740c6404d809a368c7158e4f02024fc2026c0fb009a37246de8db11bde0274038404d916e0ac47d294631e85012e87d8e0b1f823a0ca318f60806b0fd4176826c8043025c0b840078a1e01aa001c58b02ca142c7e193d11c19000601086ff000e022c02596092bee0d9427d923f0e3214fc186940b06fe0d2401a804d1a86194c32797370a5206c420a8197150a3d1c1b286f52aa6000406c821d0005036606c81850f461eac096900701be4342096c233234e56e47a640d99f6e08cc7d540039196000c3b6816c80073edc7ca88cb2d210006aa98a851e8e57dc1c0940b06ca1bd4000842d000600f4465876f27ae1e6c2d291992b2201bc06c812c80df3e4c759403d848208dc7d14003824e06143d287991026000c0ed85a50bd6090411b950320ed000e3d387a50636232c022876d048240d2000d553150a3d1ca0583650dea077421680010b4a4664ac88003030a05a43d340039c6a3c5c78c8f131e2a09d403740018bd64f5c434803d0002000c3d081891d41077612082371e8105a6aa986f52c5601246ab81f3013a07e406cc47d2ae90136afb853f0dea2464aaa86190196065c6c695752c560254aa98a8518ae03640b481dd03f201340f941f99ec63aac79c8f2d062a54ca0f9d55305b213f475241dd9c6a3c4ca9a8f1c82d3554c027812b025a3e2416c8f90825b013c414812d05b2057627e8eb4825b3e6c7d9823d2d2104ae0278829024e06243d287a70eda0c6c1208ecf09fa412a06cca8501a60364083cebf09fa3f4a06cc12703121e943d1878f0f5656e480c8ecb01b23fba069ceaf09fa3dd2026c04f009a389427e8e40814b38dc05291a5293102967308f952d6a3cca051c2412931022e91f8665049e30dc2a3830c80970084afb8007247e0c341bf8035061a151438c80d2806b06a48c6400780b213ec91f80210ea21c6437e86ff0dea074404580a3006a00cc09687ff000e012cb0482970a5e58ac02484c10a9a46341a383ed03520924917829480971c6427d807b0981001e02c802d03a213ec91f8719000e1994335807b1232187c05284492d5a0ba407689310a8e06cc511804b2025001e02c802d0066074427d923f2c12001c09583bb126243ec87f8f611de610a408382412bf6013c01e93d70b4a4664955854d07dd04ae38c8b1b1186032a051c08b247e00840518655163604ac017815d2d4e032a0aec1690256028c04581dd26ba1954010861928220b4c1068249225a05720eec4fb247e104c26641698146195427d80210ea21c641de958f02d219ac03d82bb17ce151c28d41698ea20ef4095802f0116028c58d8655247e0084b0495550c32032c106815d0d5e168c0d8854a82bb078c124952d261a05f40ce412b80b2022c0518b1b0caa074427d80210ea21c6437e83091522125c27783d30b6a00e430f91990cd604ac1de958f01c2496416a8c2b291104ae92e80e1014234e40ea40a380b2022c0e884fb00421d4438c86fd0dfe1bd41dd893121f643fc21480a32162041c120812b06122a444cd84ef183e3d84027816502ba2464aaa861907d258ac2fb90f682bb194c327973724b2423487c85c112f65262095d0ff21f613ec91f8037005e04ac0ae86530c9e03b499f84111d06423415390f90912370a0aec9190c32032c1f4820d03a904ae01790ff2162090487d8107085213ec91f826f0c6a5554562829b03e6193c076848102d2462c0238e3d2aa63bcc1538696814701643a883bb03a224c404584fb247e1c64332866b0826571c30f8ef305ce07e4a1884fd21ed022e91f80212bee093c051808b04ba4fb2051c059004257dc97b817702ba13ec03d861d0c2a07443a8871909e22a4405183bb12622fc487d8fc1202609bc30285912972382a051c61d0c1a0aec15e81b3144634e4ba590fa8117093c91f871906122a4427784710072099c17940218256198c33484fb0ade48fc04581e10dfe1bf438c8579183e187c3378751004213c427780a303b20774131934b17fe0eec49890f721fe3d848468fc121f217040938370814711c401c962b04ce028c024934b0776) (ReplayFast.packedGroup 6 0x3b44542806b04e60624af782a30f22027418d8e8a809f19943358c0a809b183430a8c0b2bed012e0e28001009a0c9400186ff0dfa1c6410a899b183e01bc22681b7009606d2026c00100de1bfc37e8719042a266c60f844d0a9a000c02681b7036a016c22f404d8002000c38c86fd098a153437f806f009e01c40ce83290a96111480a866f2c2216ec3a8804c80e3111452e901480df0e54186404f8dfe1bf40008719042a266c60f854d0006013c6c681b51445013e00086ff0dfa1c6410a899b183e11340018a23036e06d4027819d00b70ca4025404f80061bfc37e80010e3208544cd8c1f144606d40db844d064a012e3a883bb05960b3407081e3008b1c6404d80108007000c0e2403d84ce02aa001c0010006011412d861507261874130825d00960eec1aa91ad2b66094438c86fd06960654113851507362a4418f803d05ea0b7411a89310a5a2eac5588b210c8e1b94ace404b8aee016a022c0030c3a1854306800106aa06540c78045042a113419d81d900b6081c9b3826729625d4c30c40458dfe1bf400087190a2a307c0c9854d031e0d541a381950006187430a860d06ae0c2c29f85770aea15140d481a710da2a4418f830100920114afb82b92ea656cc1528267082e0f0c027807100960364a3f806f068a39ac7d28edb012e0a8a038c4c10a5a09fa027c04f2a82001c260853b0a5a2e1403f84c31729001e7418f6121f2001c87d404f891a013c12a848d0616130413d852d1da62bfc79b404f94e622dc9558e3f1cce38b40a58e6c808b00042bb87190dfa151418f886d034e06a42ba851506aa0d1c0ca80030c2a19bcaa592f50079000e00083550e321bf42628045000615dc2b885750a8a06a40d3886d15220c7c154925d060208942e4803d9262064c14c82790539000e00086fd098a00f437e8001098a0114001854a808b1c6433282d6807b1c6456f40038dfe1bf400081950e32063c2748c1f061a0d54185853f0dea0d1c0c98419052e00f406c80450006013c037cea71e32322c6de404f8a1604dc57f8eb88007162c0018f66808b3da4707910d1dee42e488481010482057a01ec4c1007a14b45ad403d806214b466940318a5a12ea000c001032a000403881c50062058c27d923f09d213c490f83750dfe1bf438c830f0d5e4c242778ca906ca14fc37a95530732571c2a285490a9a066c56f83e71a6216d462b820d007a16fc26c92590906011402781c10f521eb43d787a11026209c0c284cf1fa23e741428fda809f36d462b8d312aa601bc8d29499009e181c4ce406f98ae40c406981371f2901166da8c571a62554c37a802703120114037804f014640c4816818b1f2901be79684fd1d45011601380450b1a102a022c2391b6a315c6989553014606340698e1b2a9e44c201ec20d0e320c3c6da8c57247e571c698955309f60d9429f92c9267e2b547a3806f1b6a315c69880450aba00f2022c12b008900f66da8c571a6200f402285b91b4a08c483c403d9a62009c6d2923880631bfc37e80710e3207140008a9106e60ab460f80cf032a06cc01886650cd62db2018c719038a01c4654800115220dcc1bb80cf0a8e2b7c2a686ff09f60c141cc8ff100920fbc62b819b033234a437e82ad183e06540d99553060e48fc9d983650a7e1bd469880ed00620254070840f09b236b47a3803d00de041c095c5b91b4a08f4118907a80df3d1caa98ff70ebe1e543d0818500de3c42083cd3118ae34a4aa9818d053a48e41fc82df02d900f67a38d3118ae34a4aa98107008a05c40bf812b007a48e2083d5531fde3c940958f88808b16e40e08da50f5a40d4022905081db34c41f795530a7e1bd401c80ed06820a9420a85bf03b6041c09681c10f521e840c2815d1f3504b66988c571a52554c7f78fe5090e028a083cd3118ae34a4aa982d9020e04b480042d99a5207043d487a1030a04b424741db9a62315c69495530dea05b40c481db020f34c4aa986f5090e0b648038107205a377c765823905f9121e027800901a63c9c6dd94290fa1016602c848689b3016426c446380b2118a20fc059083d15b602c978683a301640e841c380b2070a2a9c0592ed1146e02c8c028a1f016438144cd80b2306a260c05910e512a602c8aa2892f0164af8431980b20c62244c0591825120602c8fe2816b016405a444580b23112216c0590f6510a602c870a8843016460e441180b249fa1f6c0591b090fa602c88e287a701643aa43c180b22f321dfc05914f10e9602c8b9086f701644c6437180b22cb218bc05915790c2602c8bd285cf016459e42d380b22d9a15ec059174109b602c8b8084bf01645ed423780b20e9210bc05915c107e602c8af683e701642a941dd80b230420edcd3112ee063662b955305b2041c0c287a50eda08e42c890d0831305c40bf804f014641342c88fe482ff3cec2c88f2482e33fbc2c8906c82db34c462b8d292aa60fe40968f391f36379c8338099025504b611c897725dd01c602c8001038a0e940b893b30a9a01c414195f701f748fc27d84de80e3016400083a5038a05c438c8a910c6a1d4417a854d276609bc1c2834b032a066c0bf85550ae2151c09680df0c3e079425486410c9e0f5c07d893102da2d8c038852d16e105b602c816d03125abc3fa924d0fba229c1bd86c7062d062602c818915ad05b6295816c80e3))))) (q (q (q (ReplayFast.packedGroup 6 0x70620581ab22c606e6697970e8137026cb84418580322ef2082c76f0f2257bc30b40a589665a7a042c261010a0f4c654820f01360ed4b1494d12cba15540829751014a2ee42998ba4814b02945ca8ab115d6153c25d40a5814a14cc57a8b9f0a9e2aea082c08507a65894a688a872ea10346b5985532de253c413e870d0d02139cb698a63108a21244528a5514ee0464633408584c20d9413c8085074e04140ca81a9034a064c0d0818f0a120c341ad80d11f7e3a047048f5f2c1e03d409381810f4e1decaa881f2820b02141d3827904c202ac08280d181a25ca2082c27904c20214055835b20220414b6a835b20223efc1b28185037243cc2ad9750830b0d6c8088fbf06ca06143d187ab038243cc0d795b91ebd07063d187ab0f4e1e1c0f081ab1d0231642b0816f038107863d187ab0f4a1e647af93f728ee157c0e0410581fa041407b8e0921e23a0423b94c708b636320dcc1b1035e3a047af80f7013a049c0c087a50f4e1e643c394772df23162068d6d52d66192c2a996d52dde5bc42a680d1115a1d84982972281a35b5409c87392eb22d0a042c0850d460df40ca838304d609e49ba975104f607cc06881b905c61aaa0dcc1b90a3a06ca068c35b04e609942698c16810b098413c937522aa5d44b4d80d1037a06540e581cd06fe0d7c1be968100e2183430e826b09aa1aac34d86af097e56040f08085079211bcbba81f303ce25bc51a859310a61d840f5828599561c7a042d58106b60f5423984df0172055c042806a81a309848aa827904f607cc06882850aaa5d449ba835b12de305c0b996b30aa65bc4a78868126b10a1658b975081a30984b4d827904f607cc31985a108a64dd41ad915508ee134c1428a35009603448934285aea24dd41ad827904c216042818285051e154cb7882938dae5bca147d0eb1f7e40448458e0901fa02642ee87790eea1e643c094772a1e3d7ca908e80850b09e4b6a427b855a024a13cc09b076a420a139d6d50aa65bc4b25827c83d70d6c2a9905503f20efc0f583c084cf0af4b7c856884cb2bf42c090f284c309847a981f284c35804b7093771ea64c241d8969b04c21abc17a838519520d649d988ab0836155431082650e52228c44d881d04ce2e145758a6d10ba2ea2133c267178e2e4c5e796bb1745099e35f86df09c6150a132c3b12d364c2435793b32c025b849bb8f5304c215ac15e81f9077e0e9458683c084c31a8c34d83b10caa09942378cfb0c5e4814455898b05265b1c16d425d8c5619ea120c67108664a220dbc14f036d013e02790fc82033f647ef8f211d7a3734080842b02bd08fe25482d284730c5457f40b79ba63ff41948fe504f60a641858f8b013229c411c81f308a602dc9f1877d10060d2c66c8cd5077e29bc1c786bf09ca0d941b483671886298cab886e10dce29ec536857d00ca40142ac8a6a84733ff419482991ba63f9413d8a71064208e411ec52d14d908e63668d0126d108c68d18480841b05dc124836083c71224ba841db8dce1dca022c26304ce01120c6d4b108e611340f941899096229c93a410f872a043a0c3c2f124dd05fe57e9103094905c623b819c82db070c57641638b223a6a0aec27b030d0516213849c826f09dc3bf412d8b2a1af4191412b8aca0f6a08cc67f269d009631a848b0049041e047808708a9005e00b8d6681db192ca2640d38ae644f4b8a40c3a3ea1d8493a40bda7ca15aa04dc6e901365d42025c04b06e102ae1ca8118813714b404d40a58a66158a051c62d072d026e37786e90de21a8c349809b16422eac5d686b5014629b40528ab107660e1497288a10fba0e5413e8aeb10b60a3cb318ba8814b026c37880a314da1ba45d686b50dde2eac5908693014a0e1497288a311424754ac68ba90c5e14c41ca8aea814b1bc4051809b014a1a8c39e837c814b29b4009838d02322baa051c6a3073214f40e2409b8de212ea045c70700021c0203fd69b06fe0df430a826b060e1bca038c3d3002501b683483a480d74a7c1b8404fa1823f34874823f1c2d01360d5815280972a6458f8b230d02298a00bc59119c1000e9cc95ee8003005c000839f0096000c38c86fd098a15142a6831f14fe067406180bd07fa0044ac08635009e013414d404b8ea2012a02dc1b70389012e000801700061bf437f84c50a5e012c6808d5b08f23502025c3930e32131446195930a5e307c2a5871909de11c40db808b1445005e00180010e321bf40258545055229fc2a6819d14ba012c00b803f8aee15cc036401780061c64025854514fe1bfc37e8001007e554c2a682a9033a3634548886d098a0134027805b002e130201fc71912c215c460f401780b61c6418f8049060221b41aa830b002e19540354017950a0eec49882251cae00fc8db8fff1fd2005c7f9403f88ea16448309123217e00fc78f969080d72a141808719063e0d54185853f0dea0a9453282d5069205146d685710aea16fcb6e930f1052315c0c4807100d6123c11c82752a3501c629680a480d72a146fc97190b2238ba02dc3010e320aa443683551fce01ac32a805b0ce901ae1dd8931044a43ec8098fc11d060a9c2c8892480b71c641548fe7063e3b44542830b0a7e1bd44c282d5069205146d68e3d0ae215d42df96dd261e315c02d807100d63be2038d49901465532035cfc72916406202dce3d1fce) (ReplayFast.packedGroup 6 0x17520c8c3ff2da101f60f994bb146901660e2807d0a4606ec02c8747224e3f3c7b8818b224a1194251944b146901f69e2974d0a46016c3768d0100fa07cc0ca818f032606440e281cb039a5bf40db8fc11ec2062c87d847304a906de0158431085e100423f96e9146900ae01583fd0461064602d818f032a1bb403e85231ede43f477f8503038a2bfc0e581cd18fa0c2c0ff848082f70f4c893407dae9a4f1403e838282f3499c6f896d51126131a0b6c237090243f20b1d0a9224e0ac474e415b810a07120acc2610389054e0e88012828b2c445b48b5d16b21b8498841378c6a342c17b898a8267134c162412f879254641d0410f977a2d7492b8b2281a3154c097978f01a232a49e781d1267a226c8bb97250aa209f42de965b22d25aca068c5530d7e5bc4097978f01a2043c391889b22ee4f3c2a8972504fa1bc42de857d2d6645a4b2e40d1876a083c130865122aa50f4bb680d0825f12f4bc785532daa2bd45959257010a2d92087c55303860e24b9240e9810a520455f8317021e0e4c9ba827114a60e9c54c8ab10c561b8407493ac821f0c5c0429481152a1b0408783a7072222b43b0936125b2294c1f28aac821f0214a408ab5157e0c5c8aa8a53071a458444d914b0722043c55882ad0d3e156c4498129a4824a8c557410f810a520455f83170256479c559835d155d04360ca830c8217453440241038d4604ca078c1030a0103a62af8ab480eb2a9c03a40e583a205b206dc6a303bd027e30e809e81af043c63d40d38876192c39c88ad23ea1504345868702f502de1d38ce8816753842b540678dda5c7a031c2fb03b50186324872480bf5ac444d405d961208042c68ec680a70cd4495858d016e37446eb405182ee4f241ad89e3198e00aa026d487033900be6798562805b058c731400da5d2447a005c09715e60b0c0584009838a0024016802f054a017402f8061037e1ebc3ea82e48013002c20581ab005a0b04017800900a6432c8608fb5001a521c9878ee709fa431a017c40b033e014c813800b005a0b0480280db054a0134124817719de40c481193b900ba018417287d31026018c028802f0bd10136205819f00a6409c005802d0582401415281ab00ba018c030900f009a023c04681b7232e16fc81886f90a690136205819f0012014c813800b005a0b0406d805d00c60184026405180ba0184028404da00a0a940268221048a47048188fed20461be4028c2e50fb20512026d00519de40c481186f905ca1f4c40985e9028a00be2df918b1fd900b60268009081606ac005822b0fae00b40178050805b002c9f3804d0012531c20581ab033e017c029911d1f9a35ac70b9063005a430413b94b901ae112a028c0531fae44740f08190809b102c004800b033e014c81381ab203e00be0d588fd1ff6249c3eb83af132900b6a6e903b0c6a2092005c0090816002c016819f275100b60288ff5005e102c004800b252e03c40288ff50a0600b4852402f80a2002400594c71bea014c850840b00ba017c0d58fa9213606440df83650f5649cc2ee845303ce1f5c23291c1214a315484f402d80ba018c264400b80a20024016840b038a06ac84d819f1fea3ea468e802f2c42017402f837b12b6258c0c881bf132a1b7c005402f80a2426c7d48d1d00ba017c35186d526120dec4ad893d037e002e1b687a90f4205e4005402d80a2102c0e281ab2136067c7fa8fa9001b16f4493899507560642004c02f00a20034205800902163fd2004c051001a00b484d8fa90012064402681e707e60ea447e404d918a0ea4463402d881606ac0e2400d88160034166802c801b0034073804d0e2e587c032865d2d82461c31a849f2aa90136004800d01ce102c0cf848300a6079c88e901f09462b1c890400d8012014c006911d01a63f5c02695371a710136029840b2756409c0c883e911ae236c463836706da1b9c2f7400d8012102c251800d02b24eac047808d232e1f5c026400d8956128c205930100120034a9b931f231602cc019812f25fa522419c804d01ca06540338fcd21fa3bfc86090e920c609d43bf406788164c0425c806712150396028805316c658cc4a540b38946102ca9b8009266a013669c844b12e10026004802f81ce0712004c1b9081607040168195001100b60d5804d01d200bc016822d2716056a026c089010e0894019804c8013102c0e081ab29e606e41ba871b00a2014c8508fa91bea12c425184ab10ca00240448087021a41e407280511f52102c006908702a600cc0948edf016604dc81f40b38e360a1c62f8204801301448528ff5081606aca798df500a64284004805d00be03a401692ff0b2207ac83c81c929721eac13b9273207e02cca9e8453213e16c424d41eb8cd635b20e0c3650816014408581c11f5206447fa41c1837207040f58265094640ac80284ab0962320c33a94bb0c5e23a46c68953093646c46ee845d1bb109960dc8365081645549ba948318ca243c0c881991f3d07ae38d810d142a58fa0e0c3650816014c7eb810b0322409a085c10b033e03a401693348323017402f8191237506e6205837b119e06ac073820f26ae4ebc47e8927132a243c47483af071a43f2069d16303821c6429f840b0012017c02894870372039c1ae93b301a61a643508c1f03ce3bfc7e6909b27ce0c4c15141e7927a078647e83ad1329)) (q (ReplayFast.packedGroup 6 0x2bb20edc1950701075e38d84ac839325bc0f941c3837207040e184bb2a22097a0e1cd0d03d10706a8985688373075c0f941b78d965bf20c4c4e5094d061e0748aa482bf1b845924143a54e2c92098d3b30389043e2a68062821b06f40b88b48820b4c9c5e78101138615b49a88af8820313e49cd8a7a81e7156cb75855b168a49045238b450ea203cc0808b110dc24c8a080c3ab02022c84a30812b0d7a0e2c1ef8b2682030eac1a980652d520a2c53140f3968a03cc01f889302565aa495a827e81e72c4457186e10d825c0ca308b59256a2d6a072c751038a02962b48261014a043c57640a5976615a45ae80a52c6a29bc07288ad0ec259aa072cb5d177a31e4591920d2d2a49445db8b970aaa509408a40a597662d745de8063014a2ed44e180e4814b2d745de8a8d1136452c05280e599620fdc59140a596ba2ef45918065022a4942036c4bb25b615a2031c063074901961cf806480c7018c57386c1014a07140728b83041e0fcc11d8b5700da0e1c55640e5814a00945c38063038a03943749481257e1d448598b5700da2e2ca5a8aac81cb02940128b8717121564328806315ce07145c7815b16ae01b417c853303122e14926943d074e16f4b578aac80c707140528063170a15f48df8c4680c7029403186bd01c9018e5c480630a662e3a031c0a5004a07145c384e72c522d5c38692bf0f921d445c583b7043e2c742ca8623155a2e0c6848062814b02945c940e597161ad495f8b8e814b071408280a501e622b43b0810d074e04041d280e525f60bdc17a8529170a1afc27186df18d1041607988ad0ec204041d283930209029607988ad014a47d40a140a581e622b43b08101074a116c072810104c2043422d81310ca603cc4568761074a0e5401482ff25f209c4a05861d2d8602942e4917f0b6a054e655941e826303cc456876102021cbc1e980ab074a039635f80e481e7040408683a704c203a40a9968f242a48340798b37166a2e1495a84fe821b04c40868c4f02020984b2380e8821b0e940809375115a1d84086810122aa4dd40724153820209849c180e881cb0e9407292e514d104c608082610261050e5c39651170504c63978882821b1b045734105993e507a080cb1d16ae0e94080925715cd040658e8b5727720eac17d86e1074a1cbc5c7836b0d7e321c5c38a69171231a44e184e317162e14a5186230dda11e45c68763256a3102079c55f1665019612d863505d20a6c0fe93250286061c37680650452595caad83bd036206ac6bd40658d9a1b642e483fd00c9039657393650749037e5348a6f23c60efa054c63308d2187a04dc6eb011502561fa8296811319443a886e90e8901661dd893100b1020649883bb09210196383847b2a9101761e9867080af1b3418e86b080a74bdc384401bae8a006c2858f7c80a3087c0e2403f87120392012c03f0049009e91f80fb036e462433c4025838a1944012945b237e024a012c09b021a46fcba88025004e01440298cad290e115a029c1d101a212148054051a37e0144ba84027a37e5d44013805191e60142013d1bf2ea2009c2748051a37e558a013c1ab004a0edc04d810d237e5d4429f854b0c1606640cd802700a232b4ab1405181e6022411b80d104de0bc49fa805100a6163470393f11ddd014e6ea8e5b010222da028cf8d0b1a3ef2013c10d004a0664761819b0a96110c30e81ab076e014c328809b237e5d4429f80270e860d3411b80d104de015c6d7866f27aa137c6469675083210c49f388971cfa41cc0ab875f0eda04743d0877900a201742c68f8c80bb53a4250818280a33ef4a748e06804f066c2a58443035600941db8053021a46fcba8853f0de21cf458b842327aa137c0ab8091023a0bcc282826f01a24fe44668fbd1abe4f0a012c3b7237e1c5c1ad93c913c61b346568215004a0c9c013921f183e011c098873d1b12108a013d1bf0ca20d6c193832513c632b42268053081e1b3418593c9021a5d4429f8717036a054c65b9553298e1a8404a80a9014e34a43a185cf01be2b7c99f95c71bfa017410e934b004e34c41518da5020204143b6815f0b1e1de46614025a37e0d6c10a8cad00a60144012405384260192012c10d237e4f240a986a1036a0d6c10a8cad13c61134ba88cb7189602a40ce802508260ca40298a8682a75c54b388cb680a3521c028410d821a06548df81530d5e063c0dc933903a106e60c786af237e4ce48df81c082a706e422691bf0e2e152c227818f02a600440e881c1aea20d6c06890e11dd6437c0c684fd21b5054e351873d2672054a0dcd1bf2ea219440f741b78b92510433c8635057d062e25d8309057a22341d2405b801a016c0c78195237e5974351933906b603448748fbb21ce062c7ad400d80b6064c0c7819502f607cc29f81b7001a07047e08f6101b2382c28593d0836f06dc0c6805b031e31f2006c05b036e05ec0f9844d0a7e064c02c81c503764fac0068fcf1ee2364470c41b782f607cc02d818f032a06dc0dc81c1861a0f4c0e8800108ad06e687e8fc11ec2062c87d41b78372449a0bdc1c50a9a016c2298059031e064c0bd8afd036e44749878c7c836f016457e8f6f1f9a049c02d81931c2e063ca81879718fa49cc0c6906b1fb905ee0dd80e70bc2128c0db817b07a606e67e78f71031644920dbc0592bca5a248a689d90dd6) (q (ReplayFast.packedGroup 6 0x3e40d69767035e15542b8808500d23f3c70c84c702de00140df8df12daa1eac686948e80d300141ce85372ede4c8cb6a402d800a0f4c0e2800b035e3e5c8108ecd033201c41b380930ae202140a28536802b00141e9800b002a065c7664015800a0f4c0e281ad035e0cc40128197033638cc7818ec11bd201c407b816f24fa5e2c1b38f052ebe02c491c8f0f04863bc2007c005001607141e98025001e00540d6802d00d249f44604069800a0f4c0e281ad0016398c72a8dab017a28c200ac00507a60714007813500163cd47248f23024200542b880a11b8e067407e838500d1028665780a10212531c2a680cb0a8e230a00ac00507a607140078e4903623dc47918015298e066c130807106ce2da45ae8b650e562d6200ac00507a604d40058f35281e3c8c00a8dc6817b026409092730f1a1e8ca7594cd030209bc18583650771005607e91bd0f5649cc93881f2801f00140078071002a066c002800b07a60334bb381c50aaa02f47cb90211bc204840348571010a24c429b839d054a4cc49ec40bd800a002c0e280cd03660f4c0b380bd1f9e373c04b80f1810a24c4152915e817b00140b383d3019a002cbb381c5004a027405e8e192bea198400f80f10b02053c042893109fa0bb42198e1c81e307140af8024817b04840e280bd0ae201a205ec00502f10056002800f00e2002c0e283d3004a06bc79a8f2301ee04840cd8dc700aa0054034857103e501a60028555004a160429f93c3091230545fa8b4300c1005623984fd1eed003e0028135001607141e98385033a003c0d78f351e4603dcadf8f5f000a0f4c79a80252e320c2ca6081c700a9003e002813500160e140ce80cd038a0f4c0d980bd19963e5c7e78ccd01ee059cbab87ab0f5e1e343ea80691f7e0c44406801501e2003c7d0801f22be0a940894069800a071400581b307a608340348fad003e4acc11982e4817b0014066800b07a6027405e902101ee059cadf90eb041a01a4959915e817b0014090809d019a002c1e9836703021e943d1878f0f562fe40588147202102c600281c507a6083403482d12566061a034c1772b69002e00281c507a607340d481a7034606540c7819300e202f47b88e491d623c8c6e3809d06ce048407a8c27235e007c3d287a70f1e1e1c3bd8bf90162002c7af824d00d102f6002819500e2064c0c781c5034e06a40e683d3017a38cc7818ec11b720d9c09380f5184e46bc00f87a50f4e1e643c3877b09ea5d8c0058ef104923b8205ec005032a01c40c981c5034e06a41e9802502b602f472a960f0a5a04e20adc1c5004a056c0afc5712ac5056e002819500e2064c0e281cb07a616042818aff110e0c2c18883150f2e49cc0f984530656050e6f58f791c1104e667281650f4a1e6465e412d831e065410a9338825700145d14123964647e458f40b3800a2afa028c7190c5e07ec30f4025aea200140598a71004a01440e2826116be2ecc5e3856b164a495c57789c300ca2efcad68ba6816700140128051038a09845af80b302462ecc5e3856b0d0602bc45686490c861cdc5cc8bc10aca4ad45d34123800a33240ac802480a301440e240b3800a057c5e34051800a01445778bc70ad600941308b5f24ae2c92028c005004a586466480252c322d7c59282fb000a2f1c0e297510a2a2e9c36f856b0d7e31d2012c1c5004a5d44095812d00a215342b891e9019e0bdc15780b280a30014592856b025a2bbc360805117822ad45e38025174e08d409184e1276504b6002812b00a2009403780d70aea08d2095c0050ad62f1c55a8b5f0256001455a8b5f04b22f1c0288bc10b2e192c2b5802502362e640968aef17d61fdc639810e825b0014012811b00a25d4428a823480a30014ba88025156a2f1c2b5864f18561724028892116be096409686350a9a046c0f38063173200043148735070a074412393e72aaa5e2c14c412d800a01445af8ab5178e15ac095d29b14e1014632797510ad600940288a7102562efc2ca86bd000a15ac3158ab504a600945e3864b0e1a04b4451889b10e2452c21b813923d22cfa096d3610ad504ae2e493e70091046e2ba8212817b00141e98e9480a30bdc6414025aea20014012805106ca24845d98ab5000a2f1c2b5929b14e202f4456972f241a2e6495a8bc0817b15ac3b085f915de270c9938bbe80a300940e28187000a1bb42b58bc716be192c0dc807714e202f45778b250c561b043708b3a804b0714012805116be06e45384025804a00141b289210ad62e9c5d98ab50dbe139c2b2864b0e7622bc45691f522ba4a3c5f5806315de046c26081cf177e04b4592411ba2ba050a028c005004a09bc0c3864b174e2ecc5af856500a20e1405e802926ae502c17f8b25074e5b0cb9985c911622f0410c823480a32ecc5d3856b025600965e38005838a009400284c6804b46fc2be8050800b00140ad9750800b046c0e28025000a07ca08dc11b02b71d4402888810389046e0ad811b24cd05c66888b6082374ee4ab180250ca22d940e2943d177215640128bb9074e144412c88890d02347c57a8a7726622f2c0e7806281530a240ce4089806215aa028c7c901121d440284089a37e1d4432880250e2e160c1db808903d24e2491b811b09b61c2420995c702e20a0c05441e9804a07ca0f3cc2b288210c494441e188a607ca0efc5692e0e) (ReplayFast.packedGroup 6 0x409d86b1281a352c60f886d0606006c2018079ad1207ca00dc0250cde04ec3358665026a02040dd83a701ea058415d80790036018a040ca39116a172416380e100f2451c1e58434808728dc0df402d827203cc1f6401b81ca10ec229801b021200b45a2926901e622c406f868b05a6166c15e402d8256028405e81af00a6058ca1b868d0202095c34791fe8037098407481b90036007e0df812b01421a04029401b88a64e0c45888ad01be1d8406982530ad22e5c08c8c6e801b00240e2802d0106053c021800d05da006a006c025001a2c5c004802d038a020c0a78043038e0544376808106ca03a405587092a5a03ec97b961b0b92114ca9f852111163234b0588cd003e0264a9d94d729f1010e37693070e1100b60e2802d04c200940068b170012070c0dc811d008611cc2da8164823b00b40558025001a2c5c08e8008838700b40558025001a2c5c004854d023b03ec384402d805a00940068081004a003458b800924c60a9400d82e90386076c08e88cc83b711dc235411d804a003474e8b17038a025c9ec8af308a61e0c9ea87a303e614fc0da8157023a060cb0541c3801200940068b1724c6006c3368655038a0b84234824122da521c9854005800a070a082c005020904060028100814b0014052405d800a0172032c00500c90206002808080b3001402c417b800a05ea03ec00500f905160028144826f001409b41cf800a08fa0c2c005030906fe0028bbc835f001427c41ad800a149a0d5c00504fd05fe002853682f300141ce4177800a34e200cc00500310456002811482cf00142314165800a107a05bc005016d058e002872c82c30014b56415f800a1a7a0adc005092d051e0028318828700146124139800a24c209ac00515f904b60029328821b00146ba4109800a108207ec00507a503e60028bd481ef001459740f5800a0eea078c00517b10356002858081a300142c240cb800a161a05ec00516d102d60028bb0815b001413640a1800a097a049c005160101c60028af880a7001453d4047800a300201dc005179d006e32a800915924e24a9f854b03e500563198506801b001400a8195001207140e5800d0d560dfca9f96530a9619e40c780252eca003c384824f25ee464c498830b067e269c32a82db0dda25440bf400d800a00240e281cb039a54fc0c780150e120654007837d005e07cc2a5861d0846199c26f843122f230ac048805319d600ec16d8951001a001400d827e807700240e281cb039a54fc00a8709032a003c1be802f09be10c48bc802d016100be0028193032a18cc26d83fb08e6141c03d802b049a16d414a4015800a06540c9801500120714bad966f2a7e108c33c81a124c656ec007870915fa076c0f98c3d081a19540054015800a00240e2953f002a152c305854d0c2609040d08083031e00942ae930a802b00140e283a7001206f401280150372098407480ab28ca5d4c02485b303b61aac0c284bf0c9601a48b24015800a07140e583bb0caa0054338863303e5005617583fb03e5003e34d86a30e01002e00283bb126205b2004c005001e0f4c050800b038a00247f0809903e602b400283d31fc214fc0128015010a0c2c0968081206654cc7868199065e01c49dc802e80130284007800b038a002404984530a0600141e9913f004a2c5c0e68195031e01c47868fe102d641ac09087790eea1e3c3cc87a1101a57bc65e91af21e60c2c7c280b52982548c0234009800a0284007800b038a0f4c23980930012063c9854009800a0f4c819816f01fa11cc89a842509b61374229803b0a06032c7c2814f010a0fec11780d1017a002491c40d1800a06ac1dd8e9d054a4f62065c00507a6526c7f040bda24e3a749ec82ab02c645f400f40b1800a101200ac35b0029028600296d5004a1584933402d800a00b2007c551001d00b62ae8024801f0014007800b038a0f4c012802d0326065c7668b1724fa13f48124069800a28d2016c00507a637840e58195031e01c46e78db9005a371c57f830b06220c540a1402d8242072c0d0819f1c3236acb07836703021e943c7880d1c1208346fb928b05620c2c1b18186801f001400583d3004a06f400788cd001600b40028025037a002c1e98b17000a066c038800b038e07cc18681d113c6115a016c00503360f4c0868024802b0344879400f837a065c466400b800a07141e980250016003c00a8197005a378462895f51b9e01a4234854d0b02140ca3b87950f5256e4a0183c701a900b60028015033201c41e981c5001e002c012802d0a060282016c197005a058407e806908a64f72016cf9702ca01a404c8cbd08a604e43cb902124e606c4bb3953a802b0014007800b038a0f4c012802d0162140c2b881f308a6032c038819b017a36e400a8ec0817b221c3cb80bd08e613f407840bdabea02f46ff40f19faa02f470e40cb8b22032c23b847d0a3d032e1c2819c816300140e280250143057c2c0402d800a003c00581c507a60094ab18ecd004a140c2b8888703e65b7c3cb845308e611f493995f5205e41ac7cb40158f621772007c005001e0f4c00a8eb1032e001400783d3002a3c8c0058f35038a00946e3816f005a01a60af81f2805b03f422993fa802b0014016801507a607140d681af00d206647198f031d8202740b780f080d300141e981c5035a002c0d78025033a)))) (q (q (ReplayFast.packedGroup 6 0xc0d481a503e64a840348011000606a40d281f30396073400381a1000a063c0ca8193004a114c95086330a5a002c75e8ead1c62049c063400b89fa002c7228dc51ee64f1cb2f8b7e80172bfc185800a8023000c0d481a503e64a84006863308a6072c0e68007034200140c781950326136c234818d0cc600443768ed901e9004609a8b19005657f419b800b805e03d2003c003034a06a40568008800707cc00180fd12de0022001c00b0006001400396492542067c02c4007839607340058453000600140ca8193004a001c00880590272254400d8191088e145c9e3807d1d25006e26d807d21fa00ac02740118dda18cc2298195032619549ae867507f6136c713840917f62544034801a800f002c3768193032a00140018453001a19bc0038951004a04ec0a880110066352cafe94270042042c290403380d200ba010c003000a063c09c806918f9004637681cd031e06540c986cd1c720d1c1f086d92dfa33ac00882f3018207dc01c40118222016c0084007801a1bb402c8067000e1492005c003000a06540c98025039606f400584bf09a6002400681350cde164c429803302f600840ab403381062fdc0bc40219ad625f4027400b8006064c00580fd0012194c2f095e52e0a2762005c003000a064c0e681cb0016067c01080330bc25794b448cef0dd625b2019c025027618cc00694dd0cca187c51c88b508da172417691470869008631986750caa04e40bd400b83960094001813b08a600140c78195032606ec950800d026a002c14b801b0d9a084461086a10969006e0b684811c1e3a2485c82ab27b1002e00192a1026a00340dd81cb004a04ec002818f032a064c00d8021068e025403c8e390015008622980912e020f84199802f23b207340198209044a0082017c2a526ba120470793d91d110086179813904de3bfc7e690e920c6264c84d401b803601ec4be83d109e5000e0c981cd0396069c0f986330006035432984d3087e579425b89d919de45fc217966d00ba093c097400383e618cc0d38005032a064c0e681cb0af600240108699284e54fc001866f07f6136c239808129da0934015813903a9000e2bd8009004254fca1381f3034e001400181392c9e001e02d8d4a8007008428984ed09d6072c0e6857b001254fca1386a703e618cc0d181a7000a06540c98007005610d4236800308e20a7a001c57b001207cc0e68193032a072c0109427000a068c28981a7000e00acb808091185654fc31984530aaa063c01281bd090206bc1858ceb00b6571c33a864122ca57ec0b3814101fe01d4001906a804315ec00481cb039a07cc0d180050326008401786db2ca611648e08c0c805f00240178708804315ec00481f3034e15540028195032600940e581bd004212fc33783fb08e6164c2da88530ec201fc0e581f3004215ec00483fb0dda389c0de80250aaa12fc2c98851229611cc2da86630cde00140c78195013a02de2408254813b06540c9962f053251f40c280978e724e0c307407f816e091414c8153010501e6176964e804315ec00486ed039607340f986330346069c2aa8005031e06540c98025181a597c0c885b508b2086c3048437079e0044010813902f2020c9ae86bf050a226c420914e804318242db8c570b6a1bd4229807904de21bc19e85571c762a44afd8021222e444c7098d5d21c90086afd84fd1c5a36cc7808eed1dfa090c01040798902496c71e8e831c16036487b90ff080e415a039c9c3176900160c78195032600940e6826101d206e4a058085013a4dd41be835f06fe4d4cb4080730c2a056c03c81a7034601fc06a81032bfa08b4ae394bb054e0014031407f86fa1a6ca0583650a0601fc11681f31c760f0c22986390416253c0698e831de6382c7e0908d20ae025c09080de81a7034c78d8dcb1d763e9c0a58f9881a738ec0698ea91c5a36cc76e8ed3024e025c06fc1d32db1034e0698de5047236fa069c121235e1e943d387990ef6221c1958e3e80f30654130809d00e6056c1be86a30d360d7c9ba81b90e360d940c78193004a073403c8c2112a205240f984530c7206142148e171dfe3f3407090fc813b06540428261031e064c0e681a90342069406981f308a602743768440813b06e41b28025026a037c04e8f211ca6373475e832b0ef21e642968886813b02747568db71c62049c9de91ae813b04840708da91b8a02740c0852d0c361e92070c121235e1e943d3878f0ef62fe419581ed1cfe571c73c40df9ed2383c7448fc51dee047c04c91cf0655034e0d281a9015b4a840f94073839a02140ca940b037209840748025037a4dd41be837f26a65a04306861501a615540d380ad020608b4afe95c7297619d41538063097e01cca8940ad832a0df434d835f26ea07cc0dc8261015a03a2069c19506fa1a8c34d835f26ea06e413080e90e3601e46108951029207cc056c6391956061435f871f1136452c90a812280f306541bf861506fa1a8cb409353281609840c981bb0a32040c228807880b71a9c27081cd01fa0ff41aa8001004a098432a86332e021034088963507a206540c783c52aae081c0ec82db29ca22a430f819f00b610dc0bc8083195602b401681ae815b1ca444d884100d21502041c3ed028e02b2040c0fd05a2593c6a98249086230acbb5401b832601ec127817d249e19bc01286ff0dfa) (q (ReplayFast.packedGroup 6 0x2fcc35f83a2801b001c01580fc8017043c00380fd0b6a002422995411856002c25d8bab001a1afc91a8555074e0d640d5400d897612bc5d5400b8a5a0092004c00900c6002c0508025001a04ac2a681bf00be0412006c0a10d7e00940048063001602f42a681bf020a1394450889b1082003405a88790bfa0c8c07b400d800e03f40e2857b0041002600580a1000e03f40128009037e041421d889b108221e405a914f0aaa008403440098142001c07e8025260a228c40e800d02560b3cb6583d70011003600a80248017001c07e8025001a06fc00780630026228c005812b002b458c00d4013801e018c98280a080170284314800a801f00bc006c1c504c203a400380fd004a14fc0dc8053001a4be417f839504e2183430a861d04d25b0c01480b5022a172433a801f01f211840518c370542018a006c1c504c203a429f81b900a6094c050862b000e03f4012871b00e20e348b088a3113657e4420812b0ca6003403188a909a610fc1ec8018801b4b6c00e80b5271603e2005c81d1f5e0f5c1ee80098b6a00ea003c0270156002c00680070012009c15981c50ae2155438c8015004a153403186290a8a013c007803d280a004c983403d897e018c3668041007a06f4380801b0b261b5435f93168083018c1c28057073e1b54904889b2296006c11e8061008a56a201ec629033a135c196801380361b5435f87630a5a06aa007c00b0012009c0278355000e003401281c5002a15c4159853f002601041eb91c1007a06a40d3818f032a003c33c8ceb06761aac20e81e50406566405d813901d62e6a01ec30b1bfe57d404c803d064e2ff40b582a2807b37fcafa8099033a521c02a8127030604943d240138016003400381c50ae200540128193033637fc009816907160d9c11e803d02e5010600580090b6a009c0278355000e003401281c50a9a018c159853f00b606a40d3818f032a003c33c8ceb06760a0420e9599027244940208e1880b70c2c6ff91f32bea0264a998bfd033204fc9ff801302de0574572404f80161c240044047832e066c19b4045ad524db201ed59901e9009e01e83a70016003400381c50ae2155400a80250a9a018c01386290d7e568400d4027807a002c00485c9004e1c2201ec00b001a001c0e28571002a009401e838503a2571435f91550a9a03a40358063168e006a01ec00b001a001c0e285710aaa002400a8025007a455413080e92d36153403192091136013c02294450b92183406d8382808b452c02280470359013e00596830011011e12986290e1a050cb3c804710ba024a022d241173a2eaa01ec0130772066c0cc819504de001c29f8025007a37fcafa8bfd27e2175c72c902e807b002c0048709000e153407d400b8016071201cc85d15b9002e0038449276615d48f484f10072039c8ec83a7001500e6003805b0272002e003805b02360ee401e8575002a0094893800b032a004c02781ae8017001c2ba84910049001e9dc8015004a001c5dc829301e1001e00a81c900d2001c031800b266206fa005c00700c607240228069002a00e499880a4800f0724022800724c601b401c82610016041c1dc88c308d2567a01cc1c9008a00e455980e9155e04e42b34039804a00540e480070dda01a4037803900ea010c1d68b59256205c203ac6bf270622b43b087230e3e00fc2f8818916b900e60e4864b002a001c034806f00ea0acc4e18139012e22b43b0932700722ed203ac025002a01a409c8145009602bc370979e80df1bb40dc804b25621afc37083af19561d8a036c069000e00540df812b0fe62124452806d0166007c0dc810480db1bb400592b1020e0612027c3850abe07140019163023610e4536838b16b500560e28051009e0054033c0a1004a01762b481f910aa0dc2028c08304c2056a027c04f03c6013c00481c501560054012857b02fe02ac05084cd0ab60de405888492c92456c031404f809e02ac041404f804a028400a856906f2212402796230579013e01280a1002a15a42ad80ab05a6013c95a86ed06124ac41b885970dba3b541e082fb258a22b2027c56901420de4424806d12de018a022c0cb001900f602d93b309de1a843578575089247a408d86530e32043407a926d008a5d24408805104460b5411391b1009e00f202dd3b30d3215d4224811b04c20c34268806f0686066c3178085254a14e4547839b1a7e596200ac4c7002a07e404480598dda11e40e24015804a0054004856322c614cc25d40158a9a01641e080150111016602c802500c614b458684bb22c60af202cc05b0616028401283bf0c6a071408d800d057a15c432484bb181e22c4410805d00b20f940e882d3039e1a4202cc02500b2062a02ec635004a19544c181e70315016e00483bf0236071202cc64f03cd013e0cd84f6807351445e44021a2c607cc2f084012542008437694bb26d629240248e27030900be2a681be804300848b18021011e0784031802f02fa05d401981b713b246cc606403383265792017c021004a0784031802f0af60712017c4d30c661bb432985e1254204ec0a68865014e119c134826301ea04e4225402b8d321a84045402389a6021c046865300921864179811313120f8c09e80a88043009400dc52d0169005637692b0802306e409b82f723d1002e32a863300460052003c0d5001900165868b268007) (ReplayFast.packedGroup 5 0x2d8a005c00903a200345ae800701fa000437692b516b247e43118b610d961752001c0e500850006004800300c60224005802500020052005c0250ab64cc2001c0250062000c0058001001b002400380fd004a039407981c48007002c0008009004a000c0e786bf008651845ef8b5a800700040018135001200340008025002600562968ba48027000401281350012003eb758b44801b10b439c88ad23ea002428785688007000401284d32976000c068813b10fd000e21f800701fa0004a5d84d30c66003406482f12c62000c007969f03fe008c4ec400f8002003400194bb05de134c0058009004a003c07a8bdd27fa005c454400f819a0034064800701fa1724b4481b1001a0324b4485550002000c31984d32c62001c07e94bb05ba10fc329800b001200945ee95a9116222b43e7915d002e22a4148828d04a2004c0ce82b5079a29fc0c395fd066a003a009cbdd05ba09441418471056a135c0c3800f869e0dbc01f8316801b001c07e94bb001618cc00495cf01ea2f7400680e301ba571c17986952bfa024412588a9006a012401b83eb026657940238197016d003600580f5000e03f4a5d95cf087e134cb4f800f0b9200348bf869d006622a40d9927902ad003e31993e72c7e01244ec9470801b52ecae786530c661724a8a82a12bca571c17980bf0d2a024445481550069002e004863300161434000800701fa06e400680d101d2192c2aa94bb0e3622a4134843f0ca600943c985c9054256dc61b88ad04961d84024815300610036a5d82dd0e3622a4128843f0c661434269865303ae17849508cd101d2033490b903b2b8e02442e495fd025e04cc1be8b41074e07d4b23400b800203540dc800b05fe0e5401492f92bee03bc23095c9022e03140e2804d0369002e00081b900160004004800d172e592c5ca400d8d7e009400080090c9200345d28a6f03820972006d64b23f218ac536400b8002002413384ba800300340058009000207149d9854d00c6003c00982bd260a226c8a58b9525260092009c0250a5a5a5445888ad103a1d84b65930503b9003e004802501061afc982862911462074007852d2d760e8c5b7400fad522d62000c00701fa0004afe8159038a004c1c292fb004a1534031800f001203a432580890d7e18a45a3867b164e00e453140138a9a018c0048025061a04b41be855504c20e9c0749383115a1d849828030801f001c07e80010016003c1ca92f91a7a00a466d400f801a04c400380fd0d9a026c00380fd0016153403186cd00122d0400786c30c4a0f7400981e50116001c00086a303e1004e05d85af0106425c28d400f804a002429681dd16de))) (q (ReplayFast.packedGroup 4 0x240068b5d16462acc0768a6e8007002c00380fd0002000c0e28515002e1afc00a800900d22d745918b7d276229bc3118072802f07140058025002a0024007c55b001d005600380fd0002000c28a8009004a00b40bc400b8016000c0098015000e03f400094bb0dda389c0e284d3087e15ec90b92a0802b002c000916303e5004e001800701fa000403282c9038a1bb44c480b8801700040058003000e016407e400b801200942b482bd087a020c0c44003838a000c028800b0006019a005c003038a000427481d10a9a47a49d9808300c610dc169841103f200242ff8025001622c4456881d10424574a19836f0be617ec15e8561093245ccb4c88b68017002401296950579000e0e2800701fa00043768009004a002c01f800309d215342b891e92766018c1fb862924123064451889b1042452c8bb80132d522b6c54d920d28662ce453185c9056e0ba419e809e8007002c01f800701fa003400a82f9002e000c0ef40178002002400380fd004a156c06188930a5622b40944015801200945768a950ab6030c456849280271584324849507e2515a005c00b038a0004004802515c61b040098b5d09d215349d98b1100c62d6437086291341004e0008009000e03f4012855b0186224c4568b592482533a005c009004a07445ae800b20e2) (q (ReplayFast.packedGroup 3 0x240078024801b002c00280010006001c07e8009004a1bb403b805c8017002c02881c48017071400380fd0002000c00480050d7e0094008826101d2057c1d784e50ab6132c02592b5165100160018001000a0e9c15681c4800b071400080030a9a018c8b180d70022002400380fd004a0984074857123d2033c21b82af0016001437083bf0c5a454c2ca83c0800b085c173800514c5002e00380fd0002000c2b880cf1a021acc1868385055e47a421b800904c203a4325854d00c60044387862924120d445a388a30d0a474c53140038002000c00691630015003600a81768017009400580030012004c007800b1962) (ReplayFast.packedGroup 1 0x380fd0002000c376807700120014005800701fa0394559800d0002000c0088a6f0c562bb40e086c119ea2c8a005c00d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36781 : (runProg 6 (evenMask 217) (s36781,get4 s36781 0) p36781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,Z7426,(R u1 Z4 1)⟩,⟨Z905,(R (R (R Z4908 u15 15) u32 32) u96 96),Z905,Z905⟩,⟨Z1796,Z5742,Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R Z6827 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z165 68),Z3833,Z7579,(R u68 Z165 68)⟩,⟨Z1103,Z5139,Z1103,Z1103⟩,⟨Z1973,Z6132,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z6991 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4212,(R Z7740 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5372,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6370,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7143 u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4457 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1498 u77 77),Z5586,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2448 u112 112),(R Z6646 u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7460 u64 64),(R u65 Z22 65)⟩,⟨Z950,(R (R (R Z4983 u15 15) u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1828 4),(R Z5851 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z6873 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7615,(R u65 Z202 65)⟩,⟨Z1127,(R Z5217 u91 91),Z1127,Z1127⟩,⟨Z2008,Z6206,Z2008,Z2008⟩,⟨(R u121 Z2937 121),(R Z7037 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4311,Z7784,(R u1 Z392 1)⟩,⟨Z1317,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1317,Z1317⟩,⟨(R Z2236 u108 108),(R Z6442 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3180 u64 64),(R Z7185 u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z737,Z4491,Z737,Z737⟩,⟨(R u78 Z1545 78),(R (R Z5606 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6720,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R (R Z7319 u64 64) u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7499 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5030 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5994,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6909,Z2806,Z2806⟩⟩,⟨⟨Z264,Z3963,Z7657,Z264⟩,⟨Z1161,Z5257,Z1161,Z1161⟩,⟨Z2031,(R Z6270 u77 77),Z2031,Z2031⟩,⟨(R u57 Z2953 57),(R (R Z7067 u64 64) u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4376,(R (R Z7842 u64 64) u116 116),(R u78 Z478 78)⟩,⟨Z1347,(R Z5476 u91 91),Z1347,Z1347⟩,⟨(R Z2316 u46 46),Z6506,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3256,Z7215,Z3256,Z3256⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4604,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2623,Z6757,Z2623,Z2623⟩,⟨Z3501,(R Z7353 u77 77),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3782,Z7533,(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),(R Z5088 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6066,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R Z6944 u116 116),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z321,(R Z4112 u15 15),Z7694,Z321⟩,⟨(R Z1203 u32 32),(R Z5325 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z6316,Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R Z7106 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4434 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2409,(R Z6568 u64 64),Z2409,Z2409⟩,⟨Z3331,Z7248,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z854 65),(R Z4668 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z5687 u112 112),Z1739,Z1739⟩,⟨Z2680,(R Z6792 u64 64),Z2680,Z2680⟩,⟨Z3574,(R (R Z7396 u64 64) u77 77),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3629,(R Z7433 u64 64),(R u1 Z8 1)⟩,⟨Z914,(R Z4931 u15 15),Z914,Z914⟩,⟨Z1803,(R Z5797 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2739 117),(R Z6838 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3840,(R Z7586 u116 116),(R u68 Z169 68)⟩,⟨Z1113,Z5163,Z1113,Z1113⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z6998,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4252,Z7756,(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z5403,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u44 Z2195 44),(R Z6394 u116 116),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7160,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4461 u32 32) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1507,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨(R Z2452 u112 112),Z6664,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3390,(R Z7293 u77 77),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4988 u15 15) u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5872,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u53 Z2761 53),Z6889,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R Z7631 u64 64),(R u65 Z214 65)⟩,⟨Z1135,(R Z5228 u112 112),Z1135,Z1135⟩,⟨Z2014,Z6224,Z2014,Z2014⟩,⟨(R u121 Z2941 121),Z7044,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7796 u64 64) u116 116),(R u65 Z415 65)⟩,⟨Z1328,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1328,Z1328⟩,⟨(R Z2240 u108 108),Z6454,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7191,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z741,Z4508,Z741,Z741⟩,⟨Z1564,(R (R Z5619 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2576,Z6728,Z2576,Z2576⟩,⟨Z3469,(R Z7329 u77 77),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7503,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5041 u15 15) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),Z6018,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),(R Z6916 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4068 u15 15),(R Z7666 u64 64),(R u78 Z274 78)⟩,⟨Z1167,Z5266,Z1167,Z1167⟩,⟨Z2039,(R (R Z6286 u77 77) u116 116),Z2039,Z2039⟩,⟨(R u121 Z2973 121),Z7079,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4392,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,(R (R Z5493 u91 91) u112 112),Z1367,Z1367⟩,⟨(R u110 Z2326 110),Z6524,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3261,Z7221,Z3261,Z3261⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4620,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z6769 u77 77),Z2639,Z2639⟩,⟨Z3531,(R (R Z7361 u64 64) u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,(R Z7545 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1952 110),Z6080,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u120 Z2899 120),(R Z6958 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z328,(R (R Z4139 u32 32) u96 96),Z7702,Z328⟩,⟨(R u120 Z1212 120),(R (R Z5341 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),Z6326,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3026 121),(R Z7117 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4438 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1453,(R (R Z5520 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2418,Z6590,Z2418,Z2418⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩,⟨⟨Z879,Z4676,Z879,Z879⟩,⟨Z1761,Z5701,Z1761,Z1761⟩,⟨(R Z2691 u56 56),Z6803,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3582,Z7402,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7443 u64 64),(R u1 Z13 1)⟩,⟨Z919,(R Z4951 u15 15),Z919,Z919⟩,⟨Z1814,Z5805,Z1814,Z1814⟩,⟨(R u117 Z2743 117),(R Z6847 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,Z7591,(R u68 Z173 68)⟩,⟨Z1117,Z5191,Z1117,Z1117⟩,⟨Z1995,(R Z6166 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2929 57),Z7003,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4264 u32 32) u96 96),(R (R Z7768 u64 64) u116 116),(R u68 Z371 68)⟩,⟨Z1300,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7173 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4465 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5596 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u44 Z2472 44),(R Z6670 u64 64),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3417,(R Z7299 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7486 u116 116),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5004 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5962,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6898,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,Z7643,(R Z249 u14 14)⟩,⟨Z1146,(R (R Z5238 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2022,(R Z6234 u77 77),Z2022,Z2022⟩,⟨(R u121 Z2945 121),(R Z7052 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4352 u91 91),(R Z7806 u116 116),(R u65 Z428 65)⟩,⟨Z1334,(R Z5443 u91 91),Z1334,Z1334⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6486 u116 116),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3228,Z7196,Z3228,Z3228⟩⟩,⟨⟨Z751,(R Z4528 u112 112),Z751,Z751⟩,⟨Z1593,(R (R Z5624 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2605,Z6738,Z2605,Z2605⟩,⟨Z3475,(R Z7334 u77 77),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3758,(R Z7510 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5055 u15 15),Z1023,Z1023⟩,⟨Z1919,(R Z6028 u64 64),Z1919,Z1919⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6923 u77 77),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4072 u15 15) u32 32) u96 96),(R Z7676 u116 116),(R Z302 u15 15)⟩,⟨Z1176,Z5289,Z1176,Z1176⟩,⟨(R Z2056 u56 56),Z6298,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2979 121),Z7085,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z532,(R (R Z4422 u32 32) u96 96),Z532,Z532⟩,⟨Z1418,(R Z5500 u91 91),Z1418,Z1418⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6540,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u120 Z3295 120),Z7228,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z811,Z4632,Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6779,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3546,(R Z7371 u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R (R Z7566 u64 64) u116 116),(R u4 Z157 4)⟩,⟨Z1081,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1081,Z1081⟩,⟨(R u110 Z1959 110),(R Z6100 u64 64),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6965,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z333,(R Z4164 u112 112),(R Z7722 u64 64),Z333⟩,⟨(R u120 Z1224 120),(R (R Z5346 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z6342 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R Z7127 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1472,Z5557,Z1472,Z1472⟩,⟨Z2440,Z6602,Z2440,Z2440⟩,⟨Z3357,(R Z7264 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z888,Z4692,Z888,Z888⟩,⟨Z1765,(R Z5718 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6809,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R Z7451 u116 116),(R u1 Z17 1)⟩,⟨Z935,(R Z4976 u15 15),Z935,Z935⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z6855 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3868,Z7599,(R u1 Z180 1)⟩,⟨Z1123,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨Z2001,Z6182,Z2001,Z2001⟩,⟨(R u121 Z2933 121),(R Z7021 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R Z7775 u64 64),(R u68 Z378 68)⟩,⟨Z1311,(R (R Z5424 u91 91) u112 112),Z1311,Z1311⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7178 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4472,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u78 Z1534 78),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6712 u64 64) u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R Z7311 u77 77),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7491,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z5022 u15 15) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5978,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z6903,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3922 u32 32) u96 96),Z7649,(R Z254 u14 14)⟩,⟨Z1156,(R (R Z5242 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2027,(R Z6254 u77 77),Z2027,Z2027⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7058 u77 77),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4368 u91 91),(R Z7822 u64 64),(R u42 Z456 42)⟩,⟨Z1338,(R Z5459 u91 91),Z1338,Z1338⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6494,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3235 u64 64),Z7207,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z755 u77 77),Z4552,(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2609 u116 116),(R Z6747 u64 64),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3491,(R (R Z7342 u64 64) u77 77),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,Z7525,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5081 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u117 Z2844 117),Z6934,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4088 u15 15),Z7688,(R Z307 u15 15)⟩,⟨Z1180,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨(R u120 Z2066 120),Z6303,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3001 57),Z7095,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4426 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5510 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2403,Z6558,Z2403,Z2403⟩,⟨Z3319,Z7238,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),(R Z4651 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1717 42),(R (R Z5651 u32 32) u96 96),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2668,Z6785,Z2668,Z2668⟩,⟨Z3551,(R Z7385 u77 77),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,Z7575,(R u68 Z161 68)⟩,⟨Z1090,(R (R Z5125 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u120 (R Z2910 u116 116) 120),Z6979,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4200,Z7734,(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2145 42),Z6354,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u44 Z3072 44),(R Z7135 u116 116),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4448 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1484,Z5565,Z1484,Z1484⟩,⟨Z2444,(R Z6622 u116 116),Z2444,Z2444⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩,⟨⟨Z897,Z4724,Z897,Z897⟩,⟨Z1787,(R Z5725 u112 112),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6819,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,(R Z7422 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,Z7428,(R u1 Z5 1)⟩,⟨Z908,(R Z4918 u15 15),Z908,Z908⟩,⟨Z1797,Z5745,Z1797,Z1797⟩,⟨(R u53 Z2736 53),(R Z6828 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z166 68),Z3835,Z7580,(R u68 Z166 68)⟩,⟨Z1104,(R Z5158 u112 112),Z1104,Z1104⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6992,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4220,Z7745,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5389,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R Z3100 u116 116),(R Z7144 u64 64),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4458 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1499 u77 77),(R (R Z5587 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2449 u112 112),(R Z6650 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3384,(R Z7290 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,Z7465,(R u65 Z23 65)⟩,⟨Z956,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z956,Z956⟩,⟨(R u4 Z1831 4),(R Z5852 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z6882 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R Z7617 u64 64),(R u65 Z207 65)⟩,⟨Z1128,(R Z5220 u91 91),Z1128,Z1128⟩,⟨Z2010,Z6210,Z2010,Z2010⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4312,(R Z7785 u116 116),(R u1 Z395 1)⟩,⟨Z1322,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R Z6446 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7187 u64 64) u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z738,Z4492,Z738,Z738⟩,⟨(R u78 Z1546 78),(R (R Z5607 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6721,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R Z7320 u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R Z7500 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z5033 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),Z5998,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),Z6910,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3971,(R Z7659 u64 64),(R u78 Z268 78)⟩,⟨Z1163,Z5259,Z1163,Z1163⟩,⟨Z2032,(R Z6272 u77 77),Z2032,Z2032⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7071,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4379,(R (R Z7852 u64 64) u116 116),(R Z490 u106 106)⟩,⟨Z1349,(R Z5478 u91 91),Z1349,Z1349⟩,⟨(R Z2320 u46 46),Z6510,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3258,Z7217,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4611,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1659,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1659,Z1659⟩,⟨Z2633,Z6758,Z2633,Z2633⟩,⟨Z3503,(R Z7356 u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,Z7536,(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),Z6070,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2893 120),(R Z6945 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z322,(R Z4115 u15 15),(R Z7696 u64 64),Z322⟩,⟨(R Z1205 u56 56),(R (R Z5327 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6318,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4435 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1446 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2412,Z6570,Z2412,Z2412⟩,⟨Z3335,Z7249,Z3335,Z3335⟩⟩,⟨⟨Z859,(R Z4669 u112 112),Z859,Z859⟩,⟨Z1744,(R Z5688 u112 112),Z1744,Z1744⟩,⟨Z2681,Z6795,Z2681,Z2681⟩,⟨Z3575,Z7398,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7434,(R u1 Z9 1)⟩,⟨Z915,(R Z4935 u15 15),Z915,Z915⟩,⟨Z1805,(R Z5801 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z6839,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3841,(R Z7587 u64 64),(R u68 Z170 68)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z1985,Z6158,Z1985,Z1985⟩,⟨(R u57 Z2926 57),(R Z6999 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4255 u91 91),(R Z7758 u64 64),(R u68 Z365 68)⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨(R u44 Z2196 44),(R Z6398 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3104 u108 108) u116 116),(R Z7162 u64 64),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4462 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,(R (R Z5592 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u44 Z2459 44),(R Z6666 u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3412,(R Z7295 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7476,(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4989 u15 15) u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),Z5915,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6891,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3881,Z7633,(R Z225 u77 77)⟩,⟨Z1137,Z5232,Z1137,Z1137⟩,⟨Z2016,(R Z6226 u116 116),Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7045,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4327 u91 91),Z7797,(R u65 Z421 65)⟩,⟨Z1329,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1329,Z1329⟩,⟨Z2241,Z6456,Z2241,Z2241⟩,⟨(R u110 Z3200 110),Z7192,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z748,Z4512,Z748,Z748⟩,⟨Z1566,(R (R Z5620 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2581,(R Z6730 u64 64),Z2581,Z2581⟩,⟨Z3470,(R (R Z7330 u77 77) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7504,Z88⟩,⟨(R u68 Z1008 68),(R Z5042 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z6020,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),(R Z6919 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z277,(R (R (R Z4069 u15 15) u32 32) u96 96),Z7670,Z277⟩,⟨Z1169,Z5267,Z1169,Z1169⟩,⟨Z2052,(R (R Z6289 u64 64) u77 77),Z2052,Z2052⟩,⟨(R u121 Z2974 121),(R Z7080 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z517,Z4419,Z517,Z517⟩,⟨Z1394,(R Z5494 u91 91),Z1394,Z1394⟩,⟨(R Z2347 u77 77),(R Z6526 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3263,Z7224,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z785 78),(R Z4624 u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1692 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6770 u77 77),Z2658,Z2658⟩,⟨Z3538,(R Z7364 u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,(R Z7551 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6090,Z1954,Z1954⟩,⟨(R u120 Z2900 120),Z6961,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z329,(R (R Z4140 u32 32) u96 96),(R Z7704 u64 64),Z329⟩,⟨(R u120 Z1215 120),(R (R Z5343 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2123 121),Z6328,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3027 121),Z7118,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z4440 u32 32) u96 96),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1455,Z5533,Z1455,Z1455⟩,⟨(R Z2426 u15 15),Z6592,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3352,(R Z7256 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z882,Z4683,Z882,Z882⟩,⟨(R Z1762 u106 106),Z5706,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2692 u56 56),(R Z6805 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3583,Z7403,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7444,(R u1 Z14 1)⟩,⟨Z922,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z922,Z922⟩,⟨Z1815,Z5814,Z1815,Z1815⟩,⟨(R u117 Z2744 117),Z6848,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R Z7595 u116 116),(R u68 Z174 68)⟩,⟨Z1118,(R Z5193 u91 91),Z1118,Z1118⟩,⟨Z1996,(R Z6170 u77 77),Z1996,Z1996⟩,⟨(R u121 Z2930 121),Z7006,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4268,Z7770,(R u68 Z372 68)⟩,⟨Z1302,(R Z5420 u91 91),Z1302,Z1302⟩,⟨Z2226,Z6414,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7174 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4466 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1531,(R (R Z5597 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6702 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3418,(R Z7300 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7487 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z5005 u15 15) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z5966 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6900 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,Z7644,(R Z250 u14 14)⟩,⟨Z1151,(R (R Z5239 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2024,(R Z6238 u77 77),Z2024,Z2024⟩,⟨Z2946,(R Z7053 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R Z436 u77 77),(R Z4359 u91 91),(R Z7807 u64 64),(R Z436 u77 77)⟩,⟨Z1335,(R (R Z5447 u91 91) u112 112),Z1335,Z1335⟩,⟨(R u44 Z2248 44),(R Z6489 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3232 u64 64),(R Z7200 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z752 u77 77),Z4536,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1594,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2606,Z6739,Z2606,Z2606⟩,⟨Z3485,(R Z7335 u77 77),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3759,(R Z7511 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5060 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z6038 u77 77),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6929 u77 77),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4076 u15 15),(R Z7677 u64 64),(R Z303 u15 15)⟩,⟨Z1177,(R Z5297 u112 112),Z1177,Z1177⟩,⟨(R u120 Z2059 120),Z6300,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2981 121),Z7086,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4423 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1420 u32 32),(R Z5501 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6542,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R u120 Z3301 120),Z7235,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u1 Z814 1),Z4640,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z6781,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3547,(R (R Z7375 u77 77) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,Z7567,(R u4 Z158 4)⟩,⟨Z1082,(R (R Z5121 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u110 Z1961 110),Z6102,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z6970 u64 64),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z334,Z4167,(R Z7731 u64 64),Z334⟩,⟨(R Z1229 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u106 106),(R Z6344 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3039 121),Z7128,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,Z5558,Z1474,Z1474⟩,⟨Z2441,Z6606,Z2441,Z2441⟩,⟨Z3359,Z7269,Z3359,Z3359⟩⟩,⟨⟨Z891,Z4700,Z891,Z891⟩,⟨Z1770,Z5719,Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z6811,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,Z7414,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7452 u64 64),(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z4979 u15 15) u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1822 4),Z5835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z6861 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3873,Z7602,(R u1 Z181 1)⟩,⟨Z1124,(R Z5211 u91 91),Z1124,Z1124⟩,⟨Z2004,Z6186,Z2004,Z2004⟩,⟨(R u121 Z2934 121),(R Z7026 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4292,Z7776,(R u68 Z379 68)⟩,⟨Z1313,(R Z5430 u91 91),Z1313,Z1313⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7179 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4480,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1535,(R (R Z5602 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6716,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R Z7312 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7492,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5026 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z6904,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3931,(R Z7650 u116 116),(R u78 Z256 78)⟩,⟨Z1157,(R (R Z5244 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2028,(R Z6258 u77 77),Z2028,Z2028⟩,⟨(R u57 Z2950 57),(R Z7059 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4370 u32 32) u96 96),(R Z7831 u64 64),(R Z461 u14 14)⟩,⟨Z1339,(R Z5461 u91 91),Z1339,Z1339⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6497,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3237,Z7209,Z3237,Z3237⟩⟩,⟨⟨(R Z757 u77 77),Z4592,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2610 u116 116),Z6749,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3493,(R Z7344 u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,Z7528,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),Z5082,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1936,Z6054,Z1936,Z1936⟩,⟨(R u117 Z2845 117),Z6935,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z315,(R Z4091 u15 15),Z7689,Z315⟩,⟨Z1181,(R Z5316 u91 91),Z1181,Z1181⟩,⟨(R u120 Z2068 120),Z6306,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3003 57),Z7097,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4427 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2404,Z6560,Z2404,Z2404⟩,⟨Z3323,Z7239,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),(R Z4652 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1726 42),(R (R Z5652 u32 32) u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2669,Z6787,Z2669,Z2669⟩,⟨Z3563,(R (R Z7386 u77 77) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,(R Z7576 u116 116),(R u68 Z162 68)⟩,⟨Z1093,(R (R Z5126 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u110 Z1967 110),Z6122,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z6981 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4202 u32 32) u96 96),Z7735,(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5362,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6358,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R Z3074 u64 64),(R Z7136 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4449 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5571 u112 112),Z1495,Z1495⟩,⟨Z2445,(R Z6626 u64 64),Z2445,Z2445⟩,⟨Z3376,Z7275,Z3376,Z3376⟩⟩,⟨⟨Z899,Z4731,Z899,Z899⟩,⟨Z1788,Z5730,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6820,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,Z7423,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7431,(R u1 Z6 1)⟩,⟨Z911,(R Z4921 u15 15),Z911,Z911⟩,⟨Z1799,(R Z5789 u112 112),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6832,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3837,Z7582,(R u68 Z167 68)⟩,⟨Z1105,Z5159,Z1105,Z1105⟩,⟨Z1981,Z6138,Z1981,Z1981⟩,⟨(R u57 Z2920 57),Z6994,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4224,(R Z7747 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5394,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2193 44),Z6378,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3101 u108 108),(R Z7151 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4459 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1500,(R (R Z5589 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2450 u112 112),(R Z6652 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3385,(R Z7291 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7467 u64 64),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4985 u15 15) u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5856,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u53 Z2759 53),Z6884,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,Z7620,(R u65 Z208 65)⟩,⟨Z1129,(R (R Z5222 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2012,Z6212,Z2012,Z2012⟩,⟨(R u121 Z2939 121),Z7039,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7786 u64 64),(R u1 Z396 1)⟩,⟨Z1325,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1325,Z1325⟩,⟨(R Z2238 u108 108),(R Z6448 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7188,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z739,Z4496,Z739,Z739⟩,⟨(R Z1548 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,Z6722,Z2560,Z2560⟩,⟨Z3445,(R Z7322 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,Z7501,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5035 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6002,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),Z6914,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4055 u15 15),Z7661,(R u78 Z269 78)⟩,⟨Z1164,Z5263,Z1164,Z1164⟩,⟨Z2034,(R Z6282 u77 77),Z2034,Z2034⟩,⟨(R u57 Z2955 57),Z7072,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4380,Z493,Z493⟩,⟨Z1358,(R Z5479 u91 91),Z1358,Z1358⟩,⟨(R u110 Z2322 110),Z6512,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3259,Z7218,Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4612,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3505,(R Z7359 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,(R Z7538 u64 64),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),(R Z5099 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),Z6074,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2894 120),Z6949,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z323,(R Z4116 u15 15),Z7697,Z323⟩,⟨(R (R Z1207 u32 32) u56 56),Z5329,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6320,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3014 57),Z7109,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z4436 u32 32) u96 96),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1447,(R (R Z5518 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2413,Z6578,Z2413,Z2413⟩,⟨Z3337,Z7250,Z3337,Z3337⟩⟩,⟨⟨Z864,(R Z4671 u112 112),Z864,Z864⟩,⟨Z1750,(R Z5692 u112 112),Z1750,Z1750⟩,⟨(R Z2689 u56 56),Z6797,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3577,Z7399,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7438,(R u1 Z10 1)⟩,⟨Z916,(R Z4938 u15 15),Z916,Z916⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨(R u117 Z2741 117),Z6842,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3854,Z7588,(R u68 Z171 68)⟩,⟨Z1115,Z5182,Z1115,Z1115⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨(R u57 Z2927 57),(R Z7000 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4262 u32 32) u96 96),(R Z7766 u116 116),(R u68 Z366 68)⟩,⟨Z1296,Z5407,Z1296,Z1296⟩,⟨(R u44 Z2197 44),Z6402,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7171 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4463 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1518,(R (R Z5593 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u44 Z2461 44),(R Z6668 u116 116),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3413,(R Z7296 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7477 u116 116),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5954,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u53 Z2763 53),Z6892,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z3882,(R Z7641 u116 116),Z228⟩,⟨Z1141,(R (R Z5235 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2018,(R Z6230 u64 64),Z2018,Z2018⟩,⟨(R u121 Z2943 121),Z7050,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4328 u91 91),(R Z7801 u116 116),(R u65 Z422 65)⟩,⟨Z1330,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1330,Z1330⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6462,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3206,Z7194,Z3206,Z3206⟩⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨Z1568,(R (R Z5622 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2582,Z6734,Z2582,Z2582⟩,⟨Z3471,(R (R Z7331 u64 64) u77 77),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3750,Z7506,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5048 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z6022 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),(R Z6920 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z7672 u64 64),Z281⟩,⟨Z1172,Z5282,Z1172,Z1172⟩,⟨(R Z2053 u56 56),(R (R Z6291 u64 64) u77 77),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2976 121),(R Z7081 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z523,Z4420,Z523,Z523⟩,⟨Z1398,(R Z5496 u91 91),Z1398,Z1398⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6530 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3291,(R Z7225 u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u78 Z786 78),Z4626,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1694 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6776 u77 77),Z2659,Z2659⟩,⟨Z3539,(R Z7367 u77 77),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3795,(R Z7555 u116 116),(R u4 Z154 4)⟩,⟨Z1070,(R (R Z5118 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u110 Z1955 110),(R Z6094 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u120 Z2901 120),Z6962,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z330,Z4144,(R Z7717 u64 64),Z330⟩,⟨(R u120 Z1218 120),(R (R Z5344 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2125 121),Z6338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3028 121),Z7119,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1459,Z5534,Z1459,Z1459⟩,⟨Z2438,(R Z6594 u116 116),Z2438,Z2438⟩,⟨Z3353,Z7259,Z3353,Z3353⟩⟩,⟨⟨Z885,Z4684,Z885,Z885⟩,⟨(R Z1763 u106 106),Z5707,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2721 53),Z6806,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3585,Z7408,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z7447,(R u1 Z15 1)⟩,⟨Z926,(R (R Z4963 u15 15) u91 91),Z926,Z926⟩,⟨Z1816,Z5815,Z1816,Z1816⟩,⟨(R u117 Z2745 117),Z6850,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z3861,(R Z7596 u64 64),Z175⟩,⟨Z1119,(R (R Z5195 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1998,Z6174,Z1998,Z1998⟩,⟨(R u121 Z2931 121),(R Z7008 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4284,Z7773,(R u68 Z373 68)⟩,⟨Z1305,(R Z5422 u91 91),Z1305,Z1305⟩,⟨Z2228,Z6418,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7175 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4467 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1532 78),(R (R Z5599 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R (R Z7305 u77 77) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7489,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5011 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5970,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6901 u77 77),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z251,Z3886,Z7645,Z251⟩,⟨Z1153,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1153,Z1153⟩,⟨Z2025,(R Z6242 u77 77),Z2025,Z2025⟩,⟨(R u57 Z2947 57),(R Z7054 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4360 u91 91),(R Z7816 u64 64),Z440⟩,⟨Z1336,(R Z5449 u91 91),Z1336,Z1336⟩,⟨(R u44 Z2249 44),(R Z6491 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3233 u64 64),(R Z7201 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z753 u77 77),Z4544,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1595,(R (R Z5626 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2607 u116 116),Z6740,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3488,(R Z7340 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R Z7521 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1925,Z6042,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6931 u64 64) u77 77),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z304,(R Z4080 u15 15),(R Z7686 u64 64),Z304⟩,⟨Z1178,Z5304,Z1178,Z1178⟩,⟨Z2060,Z6301,Z2060,Z2060⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨Z541,(R (R Z4424 u32 32) u96 96),Z541,Z541⟩,⟨Z1435,(R Z5506 u91 91),Z1435,Z1435⟩,⟨Z2401,Z6546,Z2401,Z2401⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7236 u116 116),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z833,Z4644,Z833,Z833⟩,⟨Z1706,(R (R Z5646 u32 32) u96 96),Z1706,Z1706⟩,⟨(R Z2663 u116 116),Z6782,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3548,(R (R Z7376 u64 64) u77 77),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,Z7568,(R u68 Z159 68)⟩,⟨Z1087,(R (R Z5122 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1963,Z6110,Z1963,Z1963⟩,⟨(R u120 (R Z2908 u116 116) 120),Z6972,(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4188,(R (R Z7732 u64 64) u116 116),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5349 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6346 u64 64),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3052,Z7131,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4446 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,Z5563,Z1475,Z1475⟩,⟨Z2442,Z6608,Z2442,Z2442⟩,⟨Z3372,(R Z7270 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨Z1771,Z5722,Z1771,Z1771⟩,⟨(R u53 Z2726 53),Z6815,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,Z7420,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7455,(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z4980 u15 15) u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1825 4),Z5837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R Z6862 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R Z7604 u64 64),(R u1 Z186 1)⟩,⟨Z1125,(R Z5214 u91 91),Z1125,Z1125⟩,⟨Z2005,Z6190,Z2005,Z2005⟩,⟨(R u121 Z2935 121),(R Z7035 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4295,Z7779,Z387⟩,⟨Z1315,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1315,Z1315⟩,⟨Z2234,Z6437,Z2234,Z2234⟩,⟨Z3158,(R Z7180 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4487 u112 112),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1536 78),(R (R Z5603 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6718,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7314 u77 77),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,Z7495,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5028 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z6907,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3950,(R Z7651 u64 64),(R u78 Z262 78)⟩,⟨Z1158,(R (R Z5245 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2029,(R Z6262 u77 77),Z2029,Z2029⟩,⟨(R u57 Z2951 57),(R Z7065 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4371 u32 32) u96 96),(R (R Z7832 u64 64) u116 116),(R u78 Z467 78)⟩,⟨Z1340,(R Z5462 u91 91),Z1340,Z1340⟩,⟨(R u44 Z2267 44),Z6498,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3244,Z7212,Z3244,Z3244⟩⟩,⟨⟨Z758,Z4599,Z758,Z758⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2611,Z6754,Z2611,Z2611⟩,⟨Z3495,(R Z7350 u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3778,(R Z7529 u116 116),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),Z5083,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R u117 Z2846 117),Z6940,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z316,(R Z4092 u15 15),Z7690,Z316⟩,⟨Z1182,(R Z5318 u91 91),Z1182,Z1182⟩,⟨(R u120 Z2072 120),Z6310,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3010 57),Z7098,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R (R Z4428 u32 32) u96 96),Z546,Z546⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2406,(R Z6562 u116 116),Z2406,Z2406⟩,⟨Z3325,Z7242,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R Z4656 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1729 42),Z5660,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2670,Z6790,Z2670,Z2670⟩,⟨Z3566,(R (R Z7387 u64 64) u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R Z7577 u64 64),(R u68 Z163 68)⟩,⟨Z1094,Z5135,Z1094,Z1094⟩,⟨(R u110 Z1968 110),Z6126,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2914 57),Z6985,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4203 u32 32) u96 96),Z7738,(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5368,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6362,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3085,Z7139,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4450 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u77 77),Z5572,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2446,Z6630,Z2446,Z2446⟩,⟨Z3378,(R Z7277 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z901,Z4732,Z901,Z901⟩,⟨Z1789,Z5731,Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3599,Z7424,Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7432 u116 116),(R u1 Z7 1)⟩,⟨Z913,(R (R (R Z4924 u15 15) u32 32) u96 96),Z913,Z913⟩,⟨Z1802,Z5795,Z1802,Z1802⟩,⟨(R u117 Z2738 117),Z6836,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3839,Z7585,(R u68 Z168 68)⟩,⟨Z1107,Z5162,Z1107,Z1107⟩,⟨Z1982,Z6142,Z1982,Z1982⟩,⟨(R u57 Z2921 57),Z6995,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4248,(R Z7753 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5402 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2194 44),Z6390,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7157 u64 64),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4460 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1505,(R (R Z5590 u32 32) u96 96),Z1505,Z1505⟩,⟨(R Z2451 u112 112),Z6662,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3386,(R (R Z7292 u64 64) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,Z7471,(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z4986 u15 15) u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5862,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),Z6888,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R Z7622 u64 64),(R u65 Z213 65)⟩,⟨Z1134,Z5227,Z1134,Z1134⟩,⟨Z2013,Z6222,Z2013,Z2013⟩,⟨(R u121 Z2940 121),Z7043,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7795 u64 64),(R u1 Z398 1)⟩,⟨Z1326,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1326,Z1326⟩,⟨(R Z2239 u108 108),Z6450,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3183 u46 46),Z7190,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z740,Z4502,Z740,Z740⟩,⟨Z1553,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1553,Z1553⟩,⟨Z2573,Z6724,Z2573,Z2573⟩,⟨Z3446,(R Z7323 u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,Z7502,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5036 u15 15) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z6006,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z6915 u116 116),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z270,(R (R Z4063 u15 15) u91 91),Z7664,Z270⟩,⟨Z1165,Z5265,Z1165,Z1165⟩,⟨Z2035,(R Z6284 u77 77),Z2035,Z2035⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7076,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4388,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,(R Z5485 u91 91),Z1363,Z1363⟩,⟨(R u110 Z2323 110),Z6522,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3260,Z7220,Z3260,Z3260⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4616,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1680,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1680,Z1680⟩,⟨Z2635,(R Z6763 u64 64),Z2635,Z2635⟩,⟨Z3506,(R (R Z7360 u77 77) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,(R Z7544 u116 116),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,Z6078,Z1951,Z1951⟩,⟨(R u120 Z2895 120),Z6950,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z327,(R (R Z4138 u32 32) u96 96),Z7699,Z327⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5340 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z7115,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4437 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,(R (R Z5519 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2415,Z6580,Z2415,Z2415⟩,⟨Z3341,Z7251,Z3341,Z3341⟩⟩,⟨⟨Z865,(R Z4672 u112 112),Z865,Z865⟩,⟨(R Z1760 u106 106),Z5699,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2690,Z6798,Z2690,Z2690⟩,⟨Z3581,Z7401,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7441,(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z4939 u15 15) u32 32) u96 96),Z917,Z917⟩,⟨Z1813,Z5804,Z1813,Z1813⟩,⟨(R u117 Z2742 117),Z6845,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3858,Z7590,(R u68 Z172 68)⟩,⟨Z1116,Z5186,Z1116,Z1116⟩,⟨Z1990,(R Z6162 u116 116),Z1990,Z1990⟩,⟨(R u57 Z2928 57),Z7002,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4263 u32 32) u96 96),(R Z7767 u64 64),(R u68 Z367 68)⟩,⟨Z1299,Z5417,Z1299,Z1299⟩,⟨(R u44 Z2198 44),Z6406,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7172 u64 64) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4464 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5595 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2463,(R Z6669 u64 64),Z2463,Z2463⟩,⟨Z3415,(R Z7297 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7478 u64 64),(R u65 Z29 65)⟩,⟨Z970,(R Z4999 u15 15),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5958,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6895,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z244,Z3883,(R Z7642 u64 64),Z244⟩,⟨Z1143,(R (R Z5236 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2021,(R Z6232 u64 64),Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R Z7051 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4336 u91 91),(R Z7802 u64 64),(R u65 Z427 65)⟩,⟨Z1331,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1331,Z1331⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6470,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3211,Z7195,Z3211,Z3211⟩⟩,⟨⟨Z750,Z4524,Z750,Z750⟩,⟨Z1571,(R (R Z5623 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2585,Z6737,Z2585,Z2585⟩,⟨Z3472,(R Z7333 u77 77),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,Z7509,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5054 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R Z6026 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6922 u77 77),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z291,(R (R (R Z4071 u15 15) u32 32) u96 96),Z7675,Z291⟩,⟨Z1174,Z5283,Z1174,Z1174⟩,⟨(R Z2055 u56 56),Z6294,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2977 121),Z7083,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z526,(R (R Z4421 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1415 u32 32),(R Z5498 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6538,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u120 Z3292 120),(R Z7226 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4628,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R (R Z6778 u64 64) u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3540,(R (R Z7369 u64 64) u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R Z7556 u64 64),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z5119 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1957,(R Z6098 u64 64),Z1957,Z1957⟩,⟨(R u120 Z2905 120),Z6964,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z332,Z4160,Z7720,Z332⟩,⟨(R u120 Z1221 120),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),Z7125,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1469,Z5553,Z1469,Z1469⟩,⟨Z2439,(R Z6597 u64 64),Z2439,Z2439⟩,⟨Z3355,Z7262,Z3355,Z3355⟩⟩,⟨⟨Z887,Z4688,Z887,Z887⟩,⟨(R Z1764 u106 106),Z5717,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2722 53),Z6808,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,(R Z7409 u116 116),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z7450,(R u1 Z16 1)⟩,⟨Z928,(R (R (R Z4966 u15 15) u32 32) u96 96),Z928,Z928⟩,⟨Z1817,(R Z5822 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2747 117),Z6853,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,Z7597,(R u1 Z176 1)⟩,⟨Z1120,Z5202,Z1120,Z1120⟩,⟨Z1999,Z6176,Z1999,Z1999⟩,⟨(R u121 Z2932 121),(R Z7015 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4288 u112 112),(R Z7774 u116 116),(R u68 Z377 68)⟩,⟨Z1310,(R Z5423 u91 91),Z1310,Z1310⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7176 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4468 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1533,(R (R Z5600 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6710 u64 64) u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R (R Z7306 u64 64) u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7490,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5021 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z6902,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z3915 u91 91),Z7646,(R Z253 u14 14)⟩,⟨Z1155,(R (R Z5241 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2026,(R Z6246 u77 77),Z2026,Z2026⟩,⟨(R u57 Z2948 57),(R Z7056 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4364 u91 91),(R Z7821 u116 116),(R u42 Z450 42)⟩,⟨Z1337,(R Z5451 u91 91),Z1337,Z1337⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6492 u64 64),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R Z3234 u64 64),Z7206,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z754 u77 77),Z4548,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1599,(R (R Z5627 u32 32) u96 96),Z1599,Z1599⟩,⟨(R Z2608 u116 116),Z6745,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3489,(R (R Z7341 u77 77) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,Z7522,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z5077,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,Z6044,Z1928,Z1928⟩,⟨(R u117 Z2843 117),Z6933,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4087 u15 15),(R (R Z7687 u64 64) u116 116),(R Z306 u15 15)⟩,⟨Z1179,Z5312,Z1179,Z1179⟩,⟨(R u120 Z2062 120),Z6302,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3000 57),(R Z7094 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4425 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1436,(R (R Z5509 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2402,Z6548,Z2402,Z2402⟩,⟨Z3317,(R Z7237 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4648,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R Z5650 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2665,Z6783,Z2665,Z2665⟩,⟨Z3550,(R Z7380 u77 77),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,Z7571,(R u68 Z160 68)⟩,⟨Z1088,(R (R Z5124 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u110 Z1965 110),Z6114,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u120 Z2909 120),Z6976,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4196 u91 91),Z7733,(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6350,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3060 44),Z7134,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4447 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,Z5564,Z1478,Z1478⟩,⟨Z2443,Z6618,Z2443,Z2443⟩,⟨Z3373,(R Z7271 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z895,Z4708,Z895,Z895⟩,⟨Z1782,Z5724,Z1782,Z1782⟩,⟨(R u53 Z2727 53),(R Z6817 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3594,(R Z7421 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7458,(R u65 Z21 65)⟩,⟨Z942,(R (R (R Z4982 u15 15) u32 32) u96 96),Z942,Z942⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z5842 u112 112),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u117 Z2752 117),(R Z6868 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3875,Z7609,(R u1 Z187 1)⟩,⟨Z1126,(R (R Z5215 u91 91) u112 112),Z1126,Z1126⟩,⟨Z2007,Z6202,Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R (R Z7036 u64 64) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R Z7781 u64 64),(R u1 Z389 1)⟩,⟨Z1316,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1316,Z1316⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7182 u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z736,(R Z4488 u112 112),Z736,Z736⟩,⟨(R u78 Z1543 78),(R (R Z5605 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6719,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7317 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7498,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5029 u15 15) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z5990,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z6908,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3962,Z7654,(R u78 Z263 78)⟩,⟨Z1160,(R (R Z5246 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2030,(R Z6266 u77 77),Z2030,Z2030⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7066 u77 77) u116 116),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4372 u32 32) u96 96),(R Z7841 u64 64),(R u78 Z472 78)⟩,⟨Z1346,(R (R Z5474 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3247,(R Z7214 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4600,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1603 u96 96),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z6755,Z2613,Z2613⟩,⟨Z3498,(R (R Z7352 u64 64) u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,(R Z7530 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z5085,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1940,Z6062,Z1940,Z1940⟩,⟨(R u117 Z2847 117),Z6943,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z317,(R Z4100 u15 15),Z7691,Z317⟩,⟨Z1183,(R Z5324 u91 91),Z1183,Z1183⟩,⟨(R Z2078 u112 112),Z6314,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),Z7104,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4433 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,(R Z6566 u64 64),Z2407,Z2407⟩,⟨Z3327,(R Z7247 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),(R Z4663 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5677,Z1735,Z1735⟩,⟨Z2674,(R Z6791 u116 116),Z2674,Z2674⟩,⟨Z3570,(R (R Z7395 u77 77) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,Z7578,(R u68 Z164 68)⟩,⟨Z1101,Z5137,Z1101,Z1101⟩,⟨(R u110 Z1970 110),Z6130,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2916 57),Z6989,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4204 u32 32) u96 96),(R Z7739 u116 116),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5371,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6366,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3091,Z7142,Z3091,Z3091⟩⟩,⟨⟨Z619,(R (R Z4452 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1497 u77 77),Z5575,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2447,Z6642,Z2447,Z2447⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩,⟨⟨Z903,(R Z4904 u15 15),Z903,Z903⟩,⟨Z1790,(R Z5737 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2732 53),Z6826,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3601,Z7425,Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36781 ok36781)

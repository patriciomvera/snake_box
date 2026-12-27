import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 118760544075846) (lf 90117)) (node (lf 56628540203047) (lf 1035951068658057312) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1022421578413490188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 114358739402766) (lf 1859683) (lf 1859683))) (node (node (lf 1646737) (lf 3359035) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 8264952088618760306734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 124805575901216) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835899593) (lf 91269531746326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422773267) (lf 3539303) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 5637783606) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 2056252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913489) (lf 1044926379994693664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832328845) (lf 12080701492) (lf 14832328845) (lf 14832328845)) (node (lf 33539064487979) (lf 1026943867054456916) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 8560181039900245147660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 118758396592166) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1138823) (lf 3211543) (lf 127558247841886) (lf 1138823)) (node (lf 7046766631) (lf 1117019160351539302) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1022435872199081998) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132901) (lf 81367887249428) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 8486511175887282241582) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 2056224) (lf 62128917192721) (lf 62128917192721)) (node (lf 909355) (lf 8560181045397803286550) (lf 909355) (lf 909355))) (node (node (lf 83418980840614172431630340) (lf 3506545) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 17046683702) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1022439175163199568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8892402629997261095088) (lf 491552) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812127759) (lf 102263507550266) (lf 1812127759) (lf 1812127759)) (node (lf 1423171021246464044) (lf 8265123247394833252438) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690001999) (lf 7010438366023221690382) (lf 53332690001999) (lf 53332690001999)) (node (lf 13872496543863466164312) (lf 120958090969136) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3260711) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 17046741118) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1022435872601735188) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 107762072190996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3154255887) (lf 3408215) (lf 3154255887) (lf 3154255887)) (node (lf 131403519221903) (lf 8855274923874838855732) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 1022425978204897318) (lf 6107603027) (lf 6107603027)) (node (lf 2056395) (lf 972862187813208090) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 9371954898024021098554) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103971162662587912732344344) (lf 14898978910) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 1044949469739221024) (lf 2056437) (lf 2056437))) (node (node (lf 2617548835) (lf 136347495546887) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 125358956118106) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 936826793187606542) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531562716496056) (lf 936856480001851452) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 598033) (lf 3375413) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 8265105209906579554348) (lf 12550758563) (lf 12550758563)) (node (lf 14832771269) (lf 1022439171270885398) (lf 14832771269) (lf 14832771269)) (node (lf 62129454227529) (lf 84672461881366) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3195229) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 8486529193584326639668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076869) (lf 16845766704) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584211023) (lf 7969930273233320935450) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139161) (lf 837765197262700590) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136309) (lf 1144031961552699470) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454455960) (lf 828739301008474124) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131109) (lf 855774093315112996) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413499043) (lf 1106004) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 101164599672846) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 118760007204926) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 8191327260602071187536) (lf 548871)) (node (lf 88859811120685952419553286) (lf 15033491552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118210990497987) (lf 1022439170599796748) (lf 118210990497987) (lf 118210990497987)) (node (lf 811043) (lf 120955809267726) (lf 811043) (lf 811043))) (node (node (lf 7379454317793767374980) (lf 3506491) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 11677384750) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 124806918242336) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579048063176) (lf 101165136543766) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 688182) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 16845881406) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992464) (lf 972874282441244704) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14765211788) (lf 8926167094) (lf 14765211788) (lf 14765211788)) (node (lf 94905178124558541550600218) (lf 1144037459110920276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 8191345237617185357836) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 990888681219260464) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 15435874311) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 15234875406) (lf 5973352521) (lf 5973352521)) (node (lf 134705543946405) (lf 9932374036) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 125356003328046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716473473078771728) (lf 124805576097828) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 109412288176133264657432618) (lf 114359276273686) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 3424627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 963872580610719802) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 990910671921840216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 12751192096) (lf 974965) (lf 974965))) (node (node (lf 6375563279) (lf 1035930177802911802) (lf 6375563279) (lf 6375563279)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 8191029986742780477454) (lf 6510338127) (lf 6510338127)) (node (lf 13872496542763149099064) (lf 108863999754296) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3440941) (lf 1105927) (lf 1105927)) (node (lf 3154468899) (lf 95669054717996) (lf 3154468899) (lf 3154468899)) (node (lf 6107521035) (lf 16845537300) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 114359142055956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 783705509597364358) (lf 3539287) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 1026919677798547508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586579) (lf 1022438072832983078) (lf 6107586579) (lf 6107586579)) (node (lf 7584194661) (lf 90170288537626) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 65425170178103) (lf 136351925076026) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622509769) (lf 16846225512) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056439) (lf 14496235552) (lf 2056439) (lf 2056439))) (node (node (lf 11208532131) (lf 1105998) (lf 11208532131) (lf 11208532131)) (node (lf 12819308721) (lf 139652607492186) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 1044913185855111182) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1007707) (lf 990906273405468732) (lf 1007707) (lf 1007707)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771213) (lf 15234940950) (lf 14832771213) (lf 14832771213)) (node (lf 66528037642313) (lf 855766396733489174) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3490145) (lf 9731956877) (lf 9731956877)) (node (lf 11879702697) (lf 9371972909123995729972) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 1022435875017654328) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449927727) (lf 118757591285786) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959644171) (lf 1035923580733145134) (lf 3959644171) (lf 3959644171)) (node (lf 11511025036863824265240) (lf 1144034160575987790) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 7969741114352389636108) (lf 50033349713947) (lf 50033349713947)) (node (lf 7852564533) (lf 104464611000356) (lf 7852564533) (lf 7852564533))) (node (node (lf 125905692598437) (lf 1035945571099918422) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 9529950222) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555359906676926) (lf 127556100358206) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 127557308317776) (lf 286739)) (node (lf 8486285992611741450374) (lf 1117018060839911524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1022398488803180558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859747) (lf 675621310113693716) (lf 1859747) (lf 1859747))) (node (node (lf 2885787659) (lf 3277117) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907620) (lf 963865983540953134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 124808529051680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 7969849206241004863510) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3506539) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 14630469686) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022435875957178438) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312604388730732592) (lf 882806686598234144) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4228128795) (lf 131950455947318) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276699) (lf 15301640276) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 8559955861018387841038) (lf 15101305051) (lf 15101305051)) (node (lf 17114783975) (lf 8560181059691454447664) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 16107233392) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1022407285298987028) (lf 14027399367) (lf 14027399367)) (node (lf 9003056068993060733092) (lf 7231862348601457147924) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1206988890464952324) (lf 3244369) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 97318524510375) (lf 9372062977818008420398) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079633) (lf 1022439172210409508) (lf 16175079633) (lf 16175079633)) (node (lf 1941707) (lf 8191345243114743496726) (lf 1941707) (lf 1941707))) (node (node (lf 3691175955) (lf 3252619) (lf 3691175955) (lf 3691175955)) (node (lf 101716973625493) (lf 8043744288718243676218) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 14496325720) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 1044942872669356064) (lf 974947) (lf 974947))) (node (node (lf 6375858199) (lf 12483338298) (lf 6375858199) (lf 6375858199)) (node (lf 4228341807) (lf 8855473100950141190230) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 7010456380421731205134) (lf 6376087639) (lf 6376087639)) (node (lf 136905641238745) (lf 120958627840056) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 581639) (lf 3440943) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 98967589650476) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 1022408384944848918) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 127553281785876) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95667109314694) (lf 3293529) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 16845684774) (lf 14698569923) (lf 14698569923)) (node (lf 1974509) (lf 101165404979226) (lf 1974509) (lf 1974509))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 123151745450062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 7969633027961332547596) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056419) (lf 14898937888) (lf 2056419) (lf 2056419))) (node (node (lf 12013854883) (lf 123151745449991) (lf 12013854883) (lf 12013854883)) (node (lf 1556656) (lf 8855473106447699329120) (lf 1556656) (lf 1556656)) (node (lf 139653010940118) (lf 90169483231246) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056379) (lf 999920069864292412) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3473719) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 123156845821996) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906414733) (lf 124804905009178) (lf 15906414733) (lf 15906414733)) (node (lf 108807751488355205487591464) (lf 990874387567869974) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940557) (lf 3424613) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849681) (lf 9150666023434607001652) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400518164) (lf 12348842040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194343) (lf 828752495148040224) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 11677319175) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1080990361923141710) (lf 12416622761) (lf 12416622761)) (node (lf 104576584816600607743361050) (lf 7969822179145682452492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 96768163708966) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412490009117514285188) (lf 14362386518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 1022398488668962828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212121) (lf 104463134605326) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 122060286967896) (lf 1138821)) (node (lf 1384489) (lf 15301640199) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 124804099473422) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 82473304375316) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 9150548926545760272430) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 138003608223776) (lf 53331750412361) (lf 53331750412361)) (node (lf 893003) (lf 7969876227838769135638) (lf 893003) (lf 893003))) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 15435874358) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 15235334214) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 1044936275599491104) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375612439) (lf 442375) (lf 6375612439) (lf 6375612439)) (node (lf 1126004372998013082) (lf 1117024657037197396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 6124994650483552600078) (lf 53332690034775) (lf 53332690034775)) (node (lf 2039929) (lf 114361021104176) (lf 2039929) (lf 2039929)))) (node (node (node (lf 106501) (lf 3260709) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 16644104312) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 124804502355988) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 96766955749396) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11611021453) (lf 3391829) (lf 11611021453) (lf 11611021453)) (node (lf 97318524477583) (lf 837768491972378676) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 1022413883576811558) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 127553416003606) (lf 1958091) (lf 1958091))) (node (node (lf 963853893275631750) (lf 3449251) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 828761849185206420) (lf 8265123232001670463546) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769429) (lf 14764761180) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 13288128544) (lf 811059) (lf 811059))) (node (node (lf 6509830169) (lf 117656804573262) (lf 6509830169) (lf 6509830169)) (node (lf 69823216672815) (lf 136353804124246) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 792711602964267022) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531563521933528) (lf 936853181466918972) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 11543363628) (lf 11611234443) (lf 11611234443)) (node (lf 14027415693) (lf 1022431474689376278) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642343) (lf 7674539171474529533974) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3440987) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688745) (lf 9371927873127721943092) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369429) (lf 1044959919931719728) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941677) (lf 8191210137324945391642) (lf 1941677) (lf 1941677))) (node (node (lf 12416393367) (lf 11543814188) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 981902372551442510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 7969669056758351577100) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763))) (node (node (lf 55528894341157) (lf 136347495596039) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 139653010145376) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051153) (lf 7674638246268285353998) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902398014) (lf 15570108476) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384581) (lf 3211577) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 131952938975276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963874826322060) (lf 1022435873004388378) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506789404873) (lf 6125057705276382412822) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 102259816349750) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 124809468690492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 828753594659684384) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 1116991671687872519) (lf 14698373275) (lf 14698373275)) (node (lf 16711622809) (lf 17046683726) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 7969876222341210996748) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121147495) (lf 104464745218086) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1022407284762116108) (lf 15369543875) (lf 15369543875)) (node (lf 123709958095064) (lf 107761669537806) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 120959567364166) (lf 548869)) (node (lf 88858040197222780681601030) (lf 15033171973) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1022425976460066828) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 8191327224318187470862) (lf 827491) (lf 827491))) (node (node (lf 1384601) (lf 3391803) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523139599) (lf 124805710135328) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835899561) (lf 8191147084731138834454) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 119852807864374) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 972881979761164350) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 11140382752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832279693) (lf 102263507337270) (lf 14832279693) (lf 14832279693)) (node (lf 33539064422427) (lf 1035951066443415636) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 114358605185036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800631) (lf 122056931524646) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1117019160485757030) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1130525561790906382) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644037) (lf 936830091722489876) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 8855446057362144362542) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078771784) (lf 1022408385884373028) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 811083) (lf 108861718052886) (lf 811083) (lf 811083))) (node (node (lf 10182981059645284720644) (lf 3539313) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 102260219166778) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1044959922079203408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919390896) (lf 972881979022753824) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228079639) (lf 963872583764852794) (lf 4228079639) (lf 4228079639)) (node (lf 173726931304500) (lf 119861129461846) (lf 173726931304500) (lf 173726931304500)) (node (lf 69825498701911) (lf 7305586271203111387150) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466164280) (lf 122057602613296) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1022438071625023508) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 8191246162823429537812) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3154239499) (lf 3424599) (lf 3154239499) (lf 3154239499)) (node (lf 105015105904783) (lf 102266661453876) (lf 105015105904783) (lf 105015105904783)) (node (lf 5704933443) (lf 1022431475763118118) (lf 5704933443) (lf 5704933443)) (node (lf 2056363) (lf 999883785980084250) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 1098979476296204436) (lf 125356808634426) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048106303450790821912) (lf 15235530846) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007267) (lf 13959299104) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 638981) (lf 2885984291) (lf 2885984291)) (node (lf 17114325167) (lf 126458467762266) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 972855590743441422) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121530463204868280) (lf 13153894460) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 335897) (lf 3391797) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 117659287601196) (lf 12550758539) (lf 12550758539)) (node (lf 15906513093) (lf 1130525562327777302) (lf 15906513093) (lf 15906513093)) (node (lf 62129454227497) (lf 792716001010778134) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 8855464075059188760628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133264076821) (lf 124806918275128) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584210991) (lf 8191291202118238208026) (lf 7584210991) (lf 7584210991))) (node (node (lf 972878684850667668) (lf 95666437734446) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524279136297) (lf 1008926169741606990) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 9395503116) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 936838887815741476) (lf 8121131093) (lf 8121131093))) (node (node (lf 125905692565667) (lf 139646903238740) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 855761998687207438) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678942) (lf 8191345265104976052286) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 118761215164496) (lf 155659)) (node (lf 127005338443943) (lf 1035953267547095140) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 1044959917515800588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 8560289127390813863950) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 3522875) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8264979110216524578862) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 15234203680) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 855766396733718550) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1035945568885194806) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 15235317828) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992432) (lf 999895880608120864) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14765162636) (lf 117656670355510) (lf 14765162636) (lf 14765162636)) (node (lf 94905178115550791936065562) (lf 1035953265466703956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555817045) (lf 8560280119092047478796) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114800375) (lf 11811651632) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 15436144742) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 16845488142) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 6125057704176870785044) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 126455514972206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078722576) (lf 137999715631140) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958125) (lf 8117540252421261557782) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 1008908577555513402) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1022438076188426328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 891820483057057824) (lf 958563) (lf 958563))) (node (node (lf 6375858203) (lf 1080966174210916410) (lf 6375858203) (lf 6375858203)) (node (lf 34638576148527) (lf 9371954913417183887446) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 8559964868217642598414) (lf 8523620447) (lf 8523620447)) (node (lf 136905775456473) (lf 114361557975096) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 122887) (lf 3457325) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 6862999537914772619308) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 1022401787874983958) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 118757188632596) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 79174434898054) (lf 3211609) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959783715651750) (lf 12080283700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1130525563401519142) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 91269800181786) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 139650460008506) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 5534662810227242549260) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023651) (lf 999920069864292384) (lf 2023651) (lf 2023651))) (node (node (lf 11476967587) (lf 117656670355540) (lf 11476967587) (lf 11476967587)) (node (lf 12752191664) (lf 8486529217773582450784) (lf 12752191664) (lf 12752191664)) (node (lf 123160269373654) (lf 9529720846) (lf 123160269373654) (lf 123160269373654)) (node (lf 1007675) (lf 1044949469739221052) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 9371927868729675431980) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906513037) (lf 16845553686) (lf 15906513037) (lf 15906513037)) (node (lf 66528037642281) (lf 882787994900365334) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849705) (lf 8855473082258443518004) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632900) (lf 1022438074040942648) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 8560289133987883630618) (lf 8523735119) (lf 8523735119))) (node (node (lf 6107127819) (lf 1080959577141149742) (lf 6107127819) (lf 6107127819)) (node (lf 94300641405253634983526424) (lf 15033172046) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 91268860657676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7852433461) (lf 118758262374436) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229469349) (lf 1080981567373705302) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042021443) (lf 139654083887216) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 7969849201842958352398) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 7674737355146901635140) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 8191345279398627213400) (lf 548883)) (node (lf 1035920284480454790) (lf 1117018059967332359) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 675618016075104270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 6789077440436839301140) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3309885) (lf 5033271307) (lf 5033271307)) (node (lf 8707655931444491223180) (lf 1008901980485746734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 124809065988128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 8117423158830949711894) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161240211) (lf 3539307) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 15033172022) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1022438074980466758) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074417) (lf 972878680487821344) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6375612443) (lf 136348368306230) (lf 6375612443) (lf 6375612443)) (node (lf 105015911211163) (lf 1080990361923141716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810651) (lf 81373390077966) (lf 1810651) (lf 1810651)) (node (lf 17114783959) (lf 108863462883376) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3457315) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 16643981317) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1022408384810631188) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 90169885884436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11610988683) (lf 3260753) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155307) (lf 139649654702126) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206673) (lf 1044959919126413348) (lf 15101206673) (lf 15101206673)) (node (lf 1941675) (lf 120956346138646) (lf 1941675) (lf 1941675))) (node (node (lf 5838921751) (lf 3375481) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 8265105217603160948794) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603545) (lf 15235481688) (lf 48934106603545) (lf 48934106603545)) (node (lf 974931) (lf 13153894432) (lf 974931) (lf 974931))) (node (node (lf 6375858191) (lf 12482723847) (lf 6375858191) (lf 6375858191)) (node (lf 69823216705583) (lf 9150621006130030886998) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 8191048001141289992206) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905641238713) (lf 122058139484216) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1171591) (lf 3457327) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 1008900880973873196) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 124804636573718) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 693636808134836246) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3342681) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9371909858729212428340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1022418282294476848) (lf 14698569875) (lf 14698569875)) (node (lf 16175177901) (lf 855768595756974106) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972959257) (lf 9060139013) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 131948912214094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930377) (lf 8117206980551277395980) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056403) (lf 15570108448) (lf 2056403) (lf 2056403))) (node (node (lf 8338730055520019054755) (lf 123154362794068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12752191664) (lf 126458870415456) (lf 12752191664) (lf 12752191664)) (node (lf 139652943790294) (lf 7010510423617259749390) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089087) (lf 1044956066809086012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3506487) (lf 1646727) (lf 1646727)) (node (lf 59927477755949) (lf 9371954890327439704108) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906611341) (lf 1022421579353014298) (lf 15906611341) (lf 15906611341)) (node (lf 132506789404901) (lf 999881586956828694) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 131953475846196) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 15235219512) (lf 1761367) (lf 1761367)) (node (lf 17114734831) (lf 90163980304416) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111123) (lf 11678048302) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 15435874382) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 8117396131735627300876) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136355885383860) (lf 101166210285606) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 8412526037914533249156) (lf 14362402902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 1022399588180606988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 7305793436785970806798) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 127557845188696) (lf 1204357)) (node (lf 2751782949) (lf 15301927012) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022413881966198798) (lf 4899528773) (lf 4899528773)) (node (lf 107598382910851810972958756) (lf 84672327663636) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 127558583386144) (lf 62128917192783) (lf 62128917192783)) (node (lf 892971) (lf 107762206408726) (lf 892971) (lf 892971))) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 16107044918) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 16845946950) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506789224625) (lf 12348489760) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4228128783) (lf 1105974) (lf 4228128783) (lf 4228128783)) (node (lf 1126002723126591642) (lf 16107044948) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034767) (lf 6493929531958414721038) (lf 53332690034767) (lf 53332690034767)) (node (lf 66528440295481) (lf 8191327243009885143088) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 1144050653720461432) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1022421578950361108) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 101165002326036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187981) (lf 3424597) (lf 1187981) (lf 1187981)) (node (lf 131403519221927) (lf 837768492375031860) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898621072) (lf 792724802137096230) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958059) (lf 792718200034033690) (lf 1958059) (lf 1958059))) (node (node (lf 963853893275631750) (lf 3473785) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 119859250413626) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865737) (lf 15235514460) (lf 66526426865737) (lf 66526426865737)) (node (lf 679987) (lf 972891874627551264) (lf 679987) (lf 679987))) (node (node (lf 6509830161) (lf 131950321729614) (lf 6509830161) (lf 6509830161)) (node (lf 8523341879) (lf 139652339056726) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 828740400520101902) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 972881979022753852) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 204807) (lf 3244337) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 1008900880974118956) (lf 11745452195) (lf 11745452195)) (node (lf 14832722117) (lf 972859989528608790) (lf 14832722117) (lf 14832722117)) (node (lf 62129454243913) (lf 7969687076654419230742) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957263) (lf 3473755) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688721) (lf 8855446060660679245876) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995625029) (lf 11811971120) (lf 51132995625029) (lf 51132995625029)) (node (lf 1957999) (lf 104463939911706) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 11543085063) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1008923970718318670) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 8191029985643268849676) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1728691) (lf 91270471270436) (lf 1728691) (lf 1728691))) (node (node (lf 88253503491431971867082756) (lf 688133) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 8191147080333092323342) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544365527102) (lf 7969885257028256448574) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646725) (lf 3227961) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472298791052) (lf 1130525562596212762) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136905372803301) (lf 90170020102166) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 16174686377) (lf 1008908577555300406) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470535) (lf 811068) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114718383) (lf 855775192826560544) (lf 17114718383) (lf 17114718383))) (node (node (lf 981886983751221386) (lf 12080021509) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 14362001492) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245066907) (lf 8560172032700990390284) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 7969885243834116915238) (lf 8121147479) (lf 8121147479))) (node (node (lf 30239724216359) (lf 14630838362) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 1022408384273760268) (lf 15369576645) (lf 15369576645)) (node (lf 123709958095056) (lf 108861181181966) (lf 123709958095056) (lf 123709958095056)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 122059079008326) (lf 90119)) (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022431474018287628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 118756785979406) (lf 843875) (lf 843875))) (node (node (lf 1646745) (lf 3440955) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 1008901980485500974) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 96763667415072) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803273) (lf 96767089967126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 639030) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022435875420307518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722499121) (lf 828759092217905184) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10335977612) (lf 102263641554998) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550665770) (lf 1080987063388209236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224362949183415074970) (lf 8560262104693537964044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 127554489745446) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 15435874309) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1044959917650018318) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 972858889278324756) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3227975) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 123156980039726) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 747687706351681572) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811051) (lf 7969930271034297679894) (lf 811051) (lf 811051))) (node (node (lf 12147925139) (lf 3359091) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 981886979388588090) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 15235416144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 990896377800671264) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375563287) (lf 1026922978548154426) (lf 6375563287) (lf 6375563287)) (node (lf 1423171021246464044) (lf 9371927891819419615318) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510338135) (lf 7969669057857863204878) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466033208) (lf 127555160834096) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3326247) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 17046757502) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1044959918052671508) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 108861583835156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5301985295) (lf 3473751) (lf 5301985295) (lf 5301985295)) (node (lf 105015105872015) (lf 12080234548) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1022435873809694758) (lf 6107619411) (lf 6107619411)) (node (lf 1663147) (lf 1044919782924877850) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796967) (lf 126456320278586) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584074776) (lf 16846143582) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 999917870841004064) (lf 2007251) (lf 2007251))) (node (node (lf 3422855203) (lf 1089614) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866543) (lf 131956025983066) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862871) (lf 990869989521358862) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 1044943972181000252) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598041) (lf 3424565) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 9371909854331165917228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027366541) (lf 1044959918186889238) (lf 14027366541) (lf 14027366541)) (node (lf 66527500738633) (lf 828744798566613014) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3375457) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 9150611980239078457396) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1022425979412856888) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735143) (lf 114359544709146) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 963865986695086126) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 1035947767908483150) (lf 66524279136281) (lf 66524279136281)) (node (lf 52233044189259) (lf 90169349013516) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121131061) (lf 11006345252) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229436579) (lf 1008923973335646294) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 999877188910546958) (lf 53332555800609) (lf 53332555800609)) (node (lf 1148555360443678910) (lf 120959030493246) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 120960238452816) (lf 286731)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 15234859020) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 122055320911886) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3195197) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 102266258800686) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 124807723647008) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 999881586957058070) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3441003) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1117010363385823286) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 16845930564) (lf 135804653084887) (lf 135804653084887)) (node (lf 111225344864161882050265136) (lf 11811553312) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214813719) (lf 119855693643830) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124557991190806554) (lf 1080989262411497556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305453124927572) (lf 666610812324053006) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 16107044869) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022401787740766228) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 738671706776043540) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 131953073193006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206729) (lf 1022431475628900388) (lf 15101206729) (lf 15101206729)) (node (lf 1941731) (lf 8191327228716233981974) (lf 1941731) (lf 1941731))) (node (node (lf 3691192343) (lf 3506547) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 1116994970223018042) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1022439175700070488) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 936856480001851424) (lf 958547) (lf 958547))) (node (node (lf 4228046863) (lf 1116994971095728186) (lf 4228046863) (lf 4228046863)) (node (lf 4228341815) (lf 8486529212276024311894) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 82472901722126) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905775456441) (lf 8191327247407931654200) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 188423) (lf 3359023) (lf 188423) (lf 188423)) (node (lf 3154468875) (lf 8264952087519248678956) (lf 3154468875) (lf 3154468875)) (node (lf 1794251) (lf 124804636344342) (lf 1794251) (lf 1794251)) (node (lf 8781695141208057757862) (lf 120956211920916) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 783705509597364358) (lf 3227993) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 8043744285419708792884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1044959919260631078) (lf 14430134467) (lf 14430134467)) (node (lf 7315693613) (lf 8191147086930162090010) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680295) (lf 117653516222542) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509721) (lf 7231763265011608305676) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023635) (lf 14764703776) (lf 2023635) (lf 2023635))) (node (node (lf 12013838499) (lf 119855693643860) (lf 12013838499) (lf 12013838499)) (node (lf 12752191664) (lf 8855464099248444571744) (lf 12752191664) (lf 12752191664)) (node (lf 1144037465621479638) (lf 6125057700878335901710) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089211) (lf 13959299132) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3408183) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 8486511174787770613804) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611397) (lf 124804904779802) (lf 15906611397) (lf 15906611397)) (node (lf 108807456308923179341512744) (lf 936831191234117654) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 3375461) (lf 14026940559) (lf 14026940559)) (node (lf 11879702673) (lf 9150620987438333214772) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 1130525564609478712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735087) (lf 122056126218266) (lf 8523735087) (lf 8523735087))) (node (node (lf 6107389979) (lf 11677319173) (lf 6107389979) (lf 6107389979)) (node (lf 11511308765289750265880) (lf 1144037459110920270) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 96766418878476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114405) (lf 122056797306916) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229502117) (lf 1117010364258517078) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 139654620758136) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 8117423154432903200782) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 8191246189211708604484) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 120960775323736) (lf 548899)) (node (lf 1035923583082487942) (lf 15301640197) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575462789254) (lf 1022399588314824718) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731139018789) (lf 7969669061156398088212) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5033385995) (lf 3350935) (lf 5033385995) (lf 5033385995)) (node (lf 1062946280693907596) (lf 1116988373153251374) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644899552838074382) (lf 124809334456352) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909421) (lf 8191210135125922136086) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1144037459110920246) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1022439174492110918) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507191877809) (lf 990893079265738784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214780943) (lf 442373) (lf 2214780943) (lf 2214780943)) (node (lf 1126004372998078634) (lf 1117019159478976596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 5682272792713718054926) (lf 1843421) (lf 1843421)) (node (lf 16577781975) (lf 7969930285327948841008) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 16644087928) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1022413882368851988) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 6494001592850987663380) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3342673) (lf 1155211) (lf 1155211)) (node (lf 97318524510351) (lf 1008905279020384308) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 15235055652) (lf 16174948497) (lf 16174948497)) (node (lf 1958115) (lf 8560289131788860375062) (lf 1958115) (lf 1958115))) (node (node (lf 84023517546404981246148614) (lf 3408249) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 9150548933142830039098) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 16846094424) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 936857579513495584) (lf 974899) (lf 974899))) (node (node (lf 10551960982613844508686) (lf 12483354682) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8523341883) (lf 126458199326806) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 84671925010446) (lf 6376087631) (lf 6376087631)) (node (lf 136905641107641) (lf 127555697705016) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1237127) (lf 3506479) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 11543167020) (lf 11611234467) (lf 11611234467)) (node (lf 14027415749) (lf 855766399216762902) (lf 14027415749) (lf 14027415749)) (node (lf 62129454243941) (lf 6493947550754970746902) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3359067) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 8265123228703135580212) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1022435874480783408) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1941733) (lf 10335256602) (lf 1941733) (lf 1941733))) (node (node (lf 5973155865) (lf 1089543) (lf 5973155865) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 136347495596110) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930329) (lf 78074720927756) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056371) (lf 747687702123823140) (lf 2056371) (lf 2056371))) (node (node (lf 1351717) (lf 125351037140999) (lf 1351717) (lf 1351717)) (node (lf 1507504) (lf 131956428636256) (lf 1507504) (lf 1507504)) (node (lf 1843297) (lf 8191102044336818536462) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 14764703804) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1187973) (lf 3522871) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 125355869110316) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472298791108) (lf 1022425977399590938) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136904835916005) (lf 1044917583901622294) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 936845489248256140) (lf 3539301) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030833321) (lf 136351522422836) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721031) (lf 16845832248) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194287) (lf 11006148640) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 98961684070407) (lf 12550627467) (lf 12550627467)) (node (lf 16711622837) (lf 16107044942) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350227) (lf 101164465455116) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 855775192826740774) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 14630469637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266820) (lf 1022401787203895308) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025179345) (lf 7674728318260832927758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 118760409858116) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 122060555403356) (lf 1335429)) (node (lf 3288670247) (lf 1080990363332509798) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022425976594284558) (lf 5436416071) (lf 5436416071)) (node (lf 107598678058756990325784612) (lf 738671705165398036) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 119858445107246) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 811040) (lf 62127843434513) (lf 62127843434513)) (node (lf 909411) (lf 7969885235038023893014) (lf 909411) (lf 909411))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 16643981366) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 1022435876628267088) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587536) (lf 104457765879840) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375612431) (lf 139646903238710) (lf 6375612431) (lf 6375612431)) (node (lf 9224227823600260169882) (lf 16643981396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 6789077437138304417806) (lf 69825498701915) (lf 69825498701915)) (node (lf 66528305946681) (lf 118759067680816) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 1144050653250650119) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1022425976996937748) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 855765297222090772) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1417357) (lf 3490133) (lf 1417357) (lf 1417357)) (node (lf 105015240155279) (lf 7896044232040197341236) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022418281623388198) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 855768595756744730) (lf 1859787) (lf 1859787))) (node (node (lf 117657945956486) (lf 3506553) (lf 117657945956486) (lf 117657945956486)) (node (lf 1098979476296319124) (lf 8855446063959214129210) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 16846127196) (lf 66526426865689) (lf 66526426865689)) (node (lf 111830139851395718072385586) (lf 990906273405468704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1297089471455625232) (lf 131950455947342) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341871) (lf 123159932829786) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 78069352366094) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521802424) (lf 1044939574134423612) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598023) (lf 3260721) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 11543412780) (lf 12550791339) (lf 12550791339)) (node (lf 13624713357) (lf 1022435872735952918) (lf 13624713357) (lf 13624713357)) (node (lf 62129454243881) (lf 8191048005539336503318) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731789) (lf 3490139) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 123157382692916) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995624981) (lf 15235153968) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584211047) (lf 107762474844186) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393365) (lf 11543830572) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813353) (lf 1117010363385823310) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117012018962432152) (lf 82472767504396) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414891845003001860) (lf 1089620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 96766553096206) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 7969930293024530235454) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253521) (lf 3277113) (lf 1253521) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 139649520484396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970471896088716) (lf 15234973722) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132506789388489) (lf 7010510428015306260502) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 16174686353) (lf 1116994970222805046) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1859644) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144046262788341934) (lf 882796790993436704) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10403094669) (lf 12080685108) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 1008926169741606996) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 107761535320076) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147447) (lf 108862791794726) (lf 8121147447) (lf 8121147447))) (node (node (lf 30239724199971) (lf 1026943867054456839) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026930679425286276) (lf 1022413881831981068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958062288) (lf 7969930266636251168782) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 127556637229126) (lf 155655)) (node (lf 88859811120682653817520134) (lf 15033171975) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 8191345238716696985614) (lf 811075) (lf 811075))) (node (node (lf 1646761) (lf 3473723) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 1116988373153005614) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 124806381305888) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803241) (lf 8191183113528157863958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 123151745450038) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 12751495230) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129454063665) (lf 936845484885409824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14765211796) (lf 8926117942) (lf 14765211796) (lf 14765211796)) (node (lf 94905178124558541550665754) (lf 15033172052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 118756651761676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798647) (lf 101166881374256) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 15436128358) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 9530269710) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 999880487445200916) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 9371954891426951331886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540187664) (lf 1022418281489170468) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 614443) (lf 8191291199919214952470) (lf 614443) (lf 614443))) (node (node (lf 12147957909) (lf 3391859) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 12482887738) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 16846028880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085497268139327664) (lf 999903577189629984) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4228079631) (lf 1026922978682372154) (lf 4228079631) (lf 4228079631)) (node (lf 173726931255340) (lf 8486511197877514797142) (lf 173726931255340) (lf 173726931255340)) (node (lf 69825498701903) (lf 8117243010447808053262) (lf 69825498701903) (lf 69825498701903)) (node (lf 113643491687329514818043960) (lf 12348522552) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1613957) (lf 3375405) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 8264925065921484406828) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 15234924564) (lf 6107521091) (lf 6107521091)) (node (lf 135805189808295) (lf 8191291198819703324692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 1008905279020630068) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586627) (lf 972868787232243750) (lf 6107586627) (lf 6107586627)) (node (lf 9224444023323630321834) (lf 10335027226) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 131953878499386) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297449857048) (lf 15571116136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007219) (lf 1044953867785797664) (lf 2007219) (lf 2007219))) (node (node (lf 87650737709102135901454371) (lf 638983) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139650796044462) (lf 136354072559706) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612375) (lf 999877188910317582) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040507) (lf 13288128572) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598057) (lf 3473717) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 15906611409) (lf 10067140630) (lf 15906611409) (lf 15906611409)) (node (lf 66527500738601) (lf 82467398877206) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 125356405981236) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995510293) (lf 1022431476971077688) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 8191327230915257237530) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959644179) (lf 1026916381478387758) (lf 3959644179) (lf 3959644179)) (node (lf 66524279119897) (lf 14630469710) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278171) (lf 747674507984289804) (lf 51133398278171) (lf 51133398278171)) (node (lf 7852564565) (lf 7231979450987862016036) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517413531813) (lf 1026938369496236039) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 1044913185855340558) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555360443547838) (lf 122058542137406) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548875) (lf 3293453) (lf 122059750096976) (lf 548875)) (node (lf 783718705347707014) (lf 1080989263955099748) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 963880284776317062) (lf 16845471756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859779) (lf 127552879132686) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3244349) (lf 1812045835) (lf 1812045835)) (node (lf 792728653582860428) (lf 11677581358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465414) (lf 124807857881120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 10066821142) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 14362001462) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1022431477910601798) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510795824) (lf 101159096746016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214813711) (lf 126452763508790) (lf 2214813711) (lf 2214813711)) (node (lf 105015911276715) (lf 1117018059967332436) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 8191020979543525720078) (lf 15101305051) (lf 15101305051)) (node (lf 16712130775) (lf 107763951239216) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 16107217008) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 124804502126612) (lf 13490512069) (lf 13490512069)) (node (lf 8707908163813707907236) (lf 7010501419716539875348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1206973497100812292) (lf 3211601) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 136351119769646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 1022435873675477028) (lf 16174948553) (lf 16174948553)) (node (lf 2056429) (lf 118757322850326) (lf 2056429) (lf 2056429))) (node (node (lf 5838675991) (lf 3539315) (lf 5838675991) (lf 5838675991)) (node (lf 99517816152213) (lf 12482936890) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1044959922616074328) (lf 53332287348821) (lf 53332287348821)) (node (lf 958515) (lf 999906875724562464) (lf 958515) (lf 958515))) (node (node (lf 6375530511) (lf 12482723845) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 693632410088325134) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775325369) (lf 118759604551736) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 319495) (lf 3408175) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 8855247897879028072492) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 1022407285433204758) (lf 1663115) (lf 1663115)) (node (lf 9076843046387410583718) (lf 122055723565076) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95667176464518) (lf 3277145) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 8265105214304626065460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 15235072038) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 96767358402586) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 119852807913550) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 7305550241306580729868) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023603) (lf 1044957166320730144) (lf 2023603) (lf 2023603))) (node (node (lf 11476983971) (lf 123154228576340) (lf 11476983971) (lf 11476983971)) (node (lf 1556664) (lf 125359358771296) (lf 1556664) (lf 1556664)) (node (lf 139653010940122) (lf 8560027918612425900046) (lf 139653010940122) (lf 139653010940122)) (node (lf 2056411) (lf 14496235580) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3424567) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672909) (lf 1022413882771505178) (lf 14832672909) (lf 14832672909)) (node (lf 108807751456828358694338600) (lf 972859988789952534) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726246480931749908) (lf 1044959920468590648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449731119) (lf 127553684439066) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738707979) (lf 11678031918) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 15301640270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 7231952416195958210572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114357) (lf 127554355527716) (lf 16712114357) (lf 16712114357))) (node (node (lf 6641602578041397330052) (lf 14362001413) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 1022395190134030348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944728738332016672) (lf 8191210130727875624974) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 8560289168072744091736) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 15301910628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1022401787338113038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678076773038304280644) (lf 8191029990041315360788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 11677630510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 124809468690464) (lf 1712209) (lf 1712209)) (node (lf 893027) (lf 104463671476246) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 15301640246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631447) (lf 1044959921408114758) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057856689) (lf 999900278654697504) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4228128791) (lf 1089590) (lf 4228128791) (lf 4228128791)) (node (lf 1126004372998078618) (lf 15435874388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 675618011578810382) (lf 1826911) (lf 1826911)) (node (lf 1144050661371723990) (lf 8191291214212866113584) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 16643981319) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022418280415428628) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 91269397528596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988683) (lf 3375445) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 12080037940) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353737) (lf 16845668388) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 122055857782806) (lf 2056431) (lf 2056431))) (node (node (lf 83573018345606) (lf 3424633) (lf 83573018345606) (lf 83573018345606)) (node (lf 134702322458773) (lf 117660227125306) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 1044959922884509788) (lf 53332287332425) (lf 53332287332425)) (node (lf 811091) (lf 1044943972181000224) (lf 811091) (lf 811091))) (node (node (lf 10551960982613441822734) (lf 1144016568860000314) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4228309039) (lf 131955757547606) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 747675606019473422) (lf 8523604059) (lf 8523604059)) (node (lf 136904835801273) (lf 882809985133166652) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1368199) (lf 3522863) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 14832771275) (lf 1022425977131155478) (lf 14832771275) (lf 14832771275)) (node (lf 66527500755045) (lf 7010456384819777716246) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3391835) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688749) (lf 119858847760436) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369477) (lf 1130525564072607792) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906676909) (lf 7969849208440028119066) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 11543085061) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407757334) (lf 688206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454570696) (lf 7231799293808627335180) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1859795) (lf 7231871364596804927524) (lf 1859795) (lf 1859795))) (node (node (lf 55528357437477) (lf 136348368306260) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051161) (lf 91268994875406) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529086) (lf 14898937916) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253509) (lf 3178809) (lf 1253509) (lf 1253509)) (node (lf 59927477723173) (lf 126455380754476) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280788394124) (lf 1022431474957811738) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136905372803303) (lf 10066591766) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 139650057355316) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 124809065988156) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718439) (lf 792724797103849504) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111115) (lf 1026919677798285319) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 16643981390) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 9395732492) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523817079) (lf 11140562982) (lf 8523817079) (lf 8523817079))) (node (node (lf 8412526040113757855876) (lf 14630821978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907571876035) (lf 124803965255692) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961617) (lf 8191237152325639897102) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 120959433146436) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 127558113624156) (lf 1597573)) (node (lf 3825541159) (lf 1080990363466727526) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022431474152505358) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 828743699054985236) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 8412724199592309817390) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 1859616) (lf 62128917192777) (lf 62128917192777)) (node (lf 909387) (lf 8191246163922941165590) (lf 909387) (lf 909387))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 1144050653250650166) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1022438075651555408) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587504) (lf 122052099407904) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375858209) (lf 102263507501114) (lf 6375858209) (lf 6375858209)) (node (lf 33539064504365) (lf 17046683732) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338139) (lf 675618013457858574) (lf 6510338139) (lf 6510338139)) (node (lf 66527500640313) (lf 8191345257408394657840) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 17046683653) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022431474555158548) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 9932603412) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 8264979113515059462196) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1130507971215212582) (lf 5839167571) (lf 5839167571)) (node (lf 1859755) (lf 936833390257373210) (lf 1859755) (lf 1859755))) (node (node (lf 117657878806662) (lf 3187075) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002839869819446395028) (lf 123157785346106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 1044959923018727518) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023669) (lf 999913472794427424) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 136348368306254) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 9371954915616207143002) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 855761998686978062) (lf 8523604047) (lf 8523604047)) (node (lf 9187586568371679461560) (lf 12751192124) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335889) (lf 3309873) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 8043744281021662281772) (lf 11745452171) (lf 11745452171)) (node (lf 14832722061) (lf 1022438071759241238) (lf 14832722061) (lf 14832722061)) (node (lf 66528037642341) (lf 8559982887014198624278) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 9371954894725486215220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 11812167728) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523751535) (lf 108861986488346) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877013) (lf 810743593928343557) (lf 14563877013) (lf 14563877013)) (node (lf 31339772813337) (lf 14362001486) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187843141784) (lf 84671790792716) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044227608580) (lf 688135) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 8191183109130111352846) (lf 53332690018337) (lf 53332690018337)) (node (lf 140204310257855) (lf 114361960628286) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1384593) (lf 3309881) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 6862999539014284247086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472298741900) (lf 16845586458) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132506789388457) (lf 7969741119849947774998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 12482723894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 1007676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 972868784883023904) (lf 1974385) (lf 1974385))) (node (node (lf 14832328853) (lf 12080021511) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399003) (lf 14630469716) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 7969885229540465754124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 114360350015526) (lf 8523800679) (lf 8523800679))) (node (node (lf 56628540137507) (lf 1026943869403299936) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 1022418279878557708) (lf 1630279) (lf 1630279)) (node (lf 123709823844560) (lf 8191291195521168441358) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211529) (lf 8191327255104513048646) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28aa686c045008e352465b86151a1932fe6a48cd10c6e346a4d2c201197d1d568bc87510e921adc3a091730eaa19ec38f871d0c561eec316823d01e6011c0448025047a0dd417c81ee8eab45e435b8755134a08f4343871ea2f31d2435b87410d0a1c748bbc43d0f7126968b989a522e61adc3918a17143645d625a80888eab45cc3a487410f761a143aa49a5942e286c8ac47559a0226943aa839f22ea29d24d2c7d1134a0f523aac7550e822b9c19e8043143645641ea517585f20f528b9c7550e921d048b8867b1a020de43de8cf502be0cf4624831f15cd45c63a487410f7205843dd516f98fe063463549a7916e13b24d2c9a7134a4562401c803023e245440c509d80d242744675169a2d220028b6c4ab22d723348b4c9311161459e36186b7210e022402982d2906f24c441b516581da02228b1c4c10b1615aa8b0c94d226e449a8afc1610111457617783d2a2b716cc5af515985fa0bec044515785ce455637a82cea2a70e244458572a2a3088c0ed514fa256161436384d309a209648a6c2550069452e18a831321c543ce3e686fb21e545263e4830702da412c2b6888b9116225c46f51478f9a1e4437b87e4a28b1f2c1d788e8a0ab415446a51298f1244a21cac3950fc9230e49c88c2a28723ac456514182c208f489fc0f3011144f644b888aa2770b94167513990e244de48f88fca16b1f2c1d790b4a26b1f2c18383ad070944ce1da8384a2631f2c0b6859f0add44be0bc8398a25b05e481b50bf8c0a42fa895c6bd0eae1612894c13306b1449e2018638a24b03ac065490b88760222484c8d712162422812c5950b9d0e6e3e8902307364094189831521cd448e84e8068a0471f44362826104c6408a890c82f10f724c443d511f818a383243fc8e310fd44762628500a237190c34751198da21c721cac74f0729445e36f87d4a22b1bd4391490f921e1aa2889c6f30fc544463c987e2a1cb1f443ad8313062a43942c3510f8b2a443605e818887331f4412e83bf0731442e12e86c6a1ef43dc46151098fa209741e286fb072a1d3c3f5503b8db240ea883c257207544164a388d4a2071bb483147db8f8e1f6a880c6eb0fb543fe37987e8a1fb04cc74a48e98f061f623fbc7f711d1427e034909f06dd43ee085813ea1f31b7c831455b8fa20e622abc52f0a0114a62ab80850ab5148e294874d0a451f5e37687c70f060ee43eb50f79272252a87ac6050c7943ce1e287e4a1e308d4117862ca1df18343088210921315ac39b86a88ff71fec48486a891bb1fdc46e50ed82ca43ae3e8839aa1c31f4487050e99286235a873c45321cb114401a50e3889e112c01a5053a0a6235a85bc6d9216d43860b8839aa1bf195431d48fb91f6252a86ec60f0c2200d286dc945122d436636590c50e16435e4268947122d435636c9088a1a71b7c868c7c70fad433e0e88216a19b097416748578c161b5c84447f58c0a1aa448587f5109e23e44a482af0c7a12343ee47f98ff2215a865c63b2193214447dc93911f5431e12582a6a18b091416b82a6a1871aec3558290a1831aec35b8394a05f40bc35450bf880618f285ec8fd123e231285dc7dd214e0a9a85cc6a911b6247c48750b7817a0a5a85ac30707090a7634d86a70e1e0a7424850b384960c1c1c650b182b604da857c4bf09fd1f563e387d4a15b1aec355903aa15703b406750a9923e214a853c853123e253209cc0d1019e00a403e8138a14b083c37c8212a147040c09450a186da01a484fc87d213b2454401464187ba104215dc0570c820aec1084343808a08bc0e481f286730ce43a38342a137015c11882b7041d04262658580820f0424083875ca1330c341ca50978a0e14343ae5095822615ec26a509380860574044507d8c8610d483e5091839207c2847c05921213d0684486c70f9e05ea79bc231045e0a42798d08f1e62108c7a04f2b9e563cdc20d8f309e5710842138f2aa1230f84207508f8856109c796508d882e1054845c42f086211d2844c7d104ae1b1a83cc25320f141f602b907ca10f015c1198088a10b08a41b44e2182fa3882000c00d000208940ed50838afa1b1a840c2530db241fe22686c6a0fb084c0198412a0f710c425d50798df20b3283bc059086a022283acf530e0e3d0a839c60d0f9a1e443ae4835928220d2836c05720d941c611780570392084a837c2b7001d41b6109801d0111003e02b8231042900160078005000201a420287fd114324fc450506b8f9a1e2c8335069895a0222441c38d036e220c4a18826a0cf1bec1e187e4836b0ec406281b4a0cb0ddc1bc8088a0c71f1c3c183bb0fb9418621f8088a0bf24a449c8884a0bb01f42ac505b928e220282cc7c7060e1e0c1c690450fad415e82485eaa0ab251c47250538fea2522345c68b0b0d40de3e89036a07f180c3b486cd207d41461868340a09f182c315503d8f9e40f2826c4390f71412e0b6838ca0932514472504787f200d2822c9492087250c4415041860a0e1281fc1d90c3d40f62268584a07702f414a50398fa20e5281bc257073140ce0b6824b206615b281ac3610f4940ce39d838ca0631f1c37682450fae1aa44a4902f9286242a816c307071540ae1ee842f0eda0ff2814c7c902da0e224a2c9471289409e3fb894ea04b16143ad839aa0471614345c4d109a600d220bc3e1082d1a2634480870d15) (ReplayFast.packedGroup 6 0x23dc7aa863b03f20b2c121825d13620c141cf9132a197010c02281d91eb142ae18b875ca0bf1f2c12583ab07093d5e17c82989eab0efc4cb89b1048e0e7c85a4e2b808601147aa4ca5808601148284927864a23ce479891f10cd1f16020804505ce094c149406b819a19dc021806b003a011403c896f04221f147ac80cd0cee289c3748653008e1b0c50b8603008601143b489970f0e08041818ca51eae38ac31d88f91286249c39e84df13b91f1602180450f8a3d664be8f5586ea0ce23e2c0470d86285c0ec87c512b1373635d87229acf42a44434b63a0be1cf2484c6e90f0e080486582ac909b251c42640cd819a011465a80cd008e1b0c50b8d0b11fb18546a34853843633323aacb6300d11d460348b63016118f637987e4819b265c3aa873f00d6007403c863d140a033451386f119da1c7c177820e819b033452086f30e9312c438e40cd8ede25f402386c3142e01d403c807700f618d4836801900d6007c02287f512de1d4438f82f912b2271420880cd0e911d464b7807500f201dc03d863520da010400c806b003e011435d89c5082203343a4895905f20a4a3a4c2450d9a07643a8463d8eaa1dbc4be873f008e1b0c50b860300ea0064035801d008a01e435b87f512de083c6768a2704021e1c37480c9076e359c52087c70b561f744a6891f10a623f4484863d0e920ffc4ac82450d9a07643a889c49acf0114379871f0fca0be41e0895913620e7c0ec8f5499db1bc432547558d6e1d54520878b0de61eec38f83c90fc91d563aa89c492131b9416a87f505f225bc4ac83b90402091415348d591aa251c47285ea8eab1d542d385b9140a27c43c7854b0f711d563aa87f58dea0bbc38f47558eaa1f1617c87488eab011c3618a1700d6007403c89590eaa289c3c686f1041e192a3aac6cd003201ac03a80cd12de007403c86350422265c03d801f00d618d4208877f048a1bac3e38041008a0ee41008751217609b41378d668ea31dfc37587c7077208046e68f5909161fd2361c60b0d851d26020804505311b0e3b6867b0c551ade3a48041008a011c3a886770ca61d543e787cd0f8a1b0c36086b70fa233b424b871b052612c423e85890c0627dc52089b1144e256450289c5048e1dfc37286cd0b3a11144848943115223e44a484910c761f7405f82a503f20b344b74d0d923e23ca676c7490082011c360847899af1b9431c4801926220040344ccba2d201a265fc159011132ae8b08544903f24fc40f4c998aaa022263dc943124e1cf2631cc6b06963342401c80300d1308e2a3811f1743232c40ac9411029151e212854696c720243ff48cd919a24c45b0c82f03792d665ac85990b3616745b04b5996b22db42d68baa96b316bc2d98b5a934b2d8c2dc8ba093032e942d08b6890b7168c2d38b588e931d4433b86870ca61d548bc86b7134a1c8c4c087490e821ef435b86c30f8a1f343e78cab1a1a46148ba87530fa231ec42d82cd042600cc015802f082205ec2e790b11845216e14d87490e821ef48c287cf0f9a1bfc3cc80ed058a02240a0855102b6173465f8ced19ae318c64c8ccb0452038c1a582e106da21ec42d4c7b8e921d043de86b70d861f143e687cf195634348c390ab18f5461e8c28ab3153a2a94555859d0dca1dfc3ee89491286235c54b858b098215ac2228a8e98f71adc36187c50f9a1f3c6558d0d042a334461582a119c1308e611852b197d308e3e787cd0b9e308c63181a118f546162aa84b989720222686c60300a6015c4fd8a4514560b3425886e50efe25cc4cd8a0904021674686863aa2eb3424655c3a907a526063a886b7134a1c8c34387550c2645e4361837506f226046559065004a07cc1484cab8d6e1c8c36180f10529260630981f722ea1f444da895d195626028c1c5b3158932ae1cf81d9195546063bf8787164145fe1828307156d45f61a9894b22f724e443751738ed224a649c89290e79218e4a18862a2cf24c44665161919a24c44174cbf8f9e1f346a48bc916f216b45dd49a58ea21d548bc87490e8232fc3de83791349343647d87dc934b1a1c33b87490e821ef468686530c061f3c3e28753134a0bc48b3808920ee0ea402a8a2b0a4e1b943bf8d4922c227ca4d2c6770e921d043de8d0d0fa20f248ac800f136a28ac4b9899b076626928add137110d34363e68a4506f2456265fc7510d0e32fc8bc87cd148a34345ec915b0f9e0bf404485510b9145c63c284ff217a18e28adc7cd0f9e2f246a2859b16f134368bc87510d0e1f3465f8a450f9e2f2438d85550a9602245dd80ef1a1a17c46a285ad16f13436360847a997f1d4438d86770d0e194c3aa860322f21f3c3608cbf0aaa152c6a4915b22e21e043e287d1136a28ac68686e522c31f748b089c8a2e302240778d450be211ea8b1c8af10132504404515b93e645626a4cd490b5e456a6a4cba30b722d9a65fc7cf197e2ef44fd8d490b4e2d9a65fc7510cee45e465f8bd322c615445d485af0efe1b943e88b3f05aa1f1417c82ef14e22a9412383b32176080458951639412456265fc7510cee1f442ce87c5197e35268bc8d450f9e1f342e4855122b134361d783b305de2a2265fc59d136a28ac372877f133627241d784450fba25244a188d722c627823a8c75522f21d443a486b70e821c7c38e87bb22e208f40798d0d0112421c02c864b197e)) (q (ReplayFast.packedGroup 6 0xc141c651d98b2640528ebc79320cd475607680cea3a722ac46d51d18a6a40628e7c5390b1617aa8e6c50b0abd472e6e581971b59472611b81f6a37b08fc34651a1898245c6222856aa2a70bdc1798088a2a313ac45d88d8a29f042c09b51498d9a1862893c7630a721e82171c7ff10be0b8a86cc76d0d194316125838ca17708fc34850b381d6033a84ac245121d42361ee8412a0b323742b5504b8fda1fca820c5310f411d4601c8750a0671f3c8a7502d8f96454a14ec6ef05393d5e3e390ba91071f2c4414f55876240ca66bc0532379251e302917092870eb48a4494185ae4362345c7cf0d1524fe1db91a08c57182c31549098c0a242249cc785224d0e563e68394926f016484649318f96412a497c3af20b114263a68508925b1f2c820492b8c0a335a492c6d31ead247e3e38f54923b00f48a849158dc6431209cc0550271244e1d590b291d31f1c47449058a0e42521c4c7cb0711185e3018616823b00ec08e46398c0a18e20eec03d03b9076e01e81da87e300fc1f843ef807e0fba1f9c03f07e502b601c80ac815f00e405740b1807202c209ac04d0269048601d8120840b013c1024207809e081a101c04f0405048e01d812287eb00fc1fa41df807a077a104c04f0411047e01d811e91ef1f2c816440780a2101a202c05108091f663e387d88c77181431d48b9928622e2477c94311dd20ce4a3883291d7251c47b48bf928e22fa435c94710d5227648a889c908324544204839922a20e2406c9151019217648a885c9167245445948a7922a229a3f8c9310fe122964988904913724c444d483f926220fa411c9311045205e4988816912f24c44524875912e21d2434c89710d120ae44b882a918f23ac46348bd91d622f2414c8eb1051243e48f890e838f247c0e34907923e2472478c939126d219649c8864917724e445d489f927223c244ac895113d234e44a88d2916b225445a48e391c6241a449c8e31125217e471885e9087238c421483b91c620ea3f7c9410fdd23864a088e09133250444c488d928222323f6c93f0fd920f649f883c8e7b24bc39e4911925a1cf2486c92b0e7920ce492873c8d53244c354480792221aa2402c90d0d51071e41981c680d3201c03447ff900a01a23fec7ff00d11fce3fe8068802f1fcc00b47f18fe2005a3f7c7ef002d471e0ea861ea1bf1b7430290dea38b252446bc94311ae15ca880c7c722010e163e58384871b1f2c1c643878f960e1a1c5c7cb07151f763e387dc8adf1f242b745738f9215ca2b5c7c90ad515b63e4856c8ae31f242b846198c06186230ec6030c39186e301861a8c3f180c30f51ab80b246aa8d3c053234d463e307918ea163015485851858f9a461231ec7cd0c794496029912499db183467651078db2441a8b4c6d122d1455e1299156a1ff1f3487f51138f9a444a888c7cd2221433e02b90ce857708c415d50a580ae4292878c60b21e1428e02190a28c83016432050fb80aa43ea084c7cf021142663e89098a12308bc848507d846a41f2833c7cd20cd083e02b820e8423015c108421380ae084a10bc057042d104e02c841288230164208440f80b2103a20ac0590829105e02c84168fcf1f343f347e58f9a1f923f4c7cd0fd11f8e3e687e28fd71f343f5421580ae08520f8c04503e1160e3e785828b031f3c2c0439d8fa20e722c3c7cf0b0d15fe3e7857e8b0b1f3c2c241d38c22074a1f3c60f07cd034602980d08ca31834328413b80aa04ea09fc055027d04f602a813c819f014c06740c980a60322065c053019504a60218128826f015409b462d8c1618b2318c60b0c61193e306864e8c9b1834326464b8c1a192a324c60d0c9107be02281ee83ef01140fb41f3808a07ca0fac04503e90ff602383fc872f1f441cb462f8c1618ba319c60b0c6546b602991ac9c8f011472346c38d9e1b0a895c7cf225543be02b90eea057011c81551c384e209b46b251c1880637ea3f6c7ed002d46fe6b382aea37b032405091bb81461b1a8dccecb1e06063c6eb51b79f0a1c1c7bf51b58a6a3aba8d9c6bf04c609843ae91b1899a133c01a51af9e423f342f48fcea04f1afc81340cd829e00fc06650278d7a02a486e48ad8f8e1bac24887dd204e22b28d6c0ed234d46ae1f08410a3531d0c3a587b8a34f028c06551a580a6015c16651a38f921f2c59d51a18dda16fc0629063214e0aba8cfc5bf0b7a2d7a8cec76d0cf61ee28cdc6cd03b209ea8ccc7c90f8e2f22826c6030c0a2f6a7bccdf105423de2315c76d209a18aa3e1d1950f85465e3c785250e8a1ef28cac5a70b3a2d9a3e1cb6b0b662ef23e0c7c10e7e1f0a8c9c7b30f62058a8c8cc990bfd463e219843907cd32662a98c98a31b056c0ac87bc9c8f01c401281f29c87391c6c784871c85462e30286e90f0e080431d5189829a4282284c7450a121ef28c3d0c9054d45863069160a30b1e2c31e486f826624e44378352a2f3219c425c91f109545d67b28e3f06423e9a8b4c041008e12c423f5041849641028b0c6770f1a33b2899c2d5054d432e33b86f10e3d3d5626285af0ad922ae48f88aa984716bc3ea4881803600642be817a8f8b010c020801b0032062c0c2857702f503362728c2280d7033433b8a270ca6011c3618a170086011403586f50f8a2564177906b1482432c7ac86e50efe1f1c36686030ed2186447689471102) (q (ReplayFast.packedGroup 6 0x2254408537b8d22020c2af537980fa157a9bbc0f1097500460088202a6eb164c9355373886a10529b8c6ab0d7211ea970c6d925c1207644a881ca6df1c1c810536d810e01fc25d536b8f6e1a429b4c42110014d9e35886c505214d9622c846b0d8d4d8e112803d009a051c8915361a26e24329afc26703e14d76088875ca6b703e408f5359839a07ca9abc5f70ab14d563138692a6a7047400580aca6a320dc40580b0a69f202c056534d8c4e0ff29a5c1cb03e14d2607d811ea68f002c057534587ba423433a83fca68720240575341812e03a4065533f8e621ce499ed0d1208a0e1299dc295052e4ce611b81f29217011c48553378b2a493299ac8f10f454cce463893ca663131425f8b7e925b2d8c496532f8efa1dec587532d906624ca995c0d901ae3c1a718c0e501b636e2254c03b007e00f471844a38946018425453298852348a993cd11198a18dc697483b90761ffa992c5930b994c8e8d88524a643165423a531f84960aaa846c42f21194c76478894aa63707040ed5319851207c298bc047008211e298ac201127d4c4e3a390ea9043047440a8820a62306846df530f86064a6a551c59315454c361139122a6170f0456d5309897e4aba56dc3970ab61d3c35d87e494df2b6c5e681d914dd4c1e3bb87d8872b0f141ca5305821604ea399c7330d3e15aa981c30306a54c0612290cea5ff04cc1a952fd849640a2975c8df11ba44f44a792ea9eaf1bb47ab52fb83aa186297cc1d90ed2186297bc3bb11d14bd61818928a5e71a9c1c652f182da4b62977d04312614bb61de87d8a5d70ed43ed87d90d421cd41c652e9877a1bb43ed52e78ca61862972c3b1049624c2971c253059d4b8612986c6a5bf037405852dd82da0e2a96dc1d906494b66260856ca5af1bec1e287eaa5ab0c348d99098a5a711143778494a5a3184c1f852cf840244a2354c7f90d514b36022804306714b2e8d990eaa593152c95a52c78f2a1d72962c6d525871dc482750f18eda43c2960c6a30ad543060628e0d23fa3bb23f4c3c10fce1fa43a790c0a57f1e2c3f352778df649da95ec0c512114aee3c68650a5731b9494d894b20c54ade1df9290a56b1e3c95552b38dd6418a551c59515454ac63c592aaa55f04cc956c5310a014aae3b783750f794aa609984030a094a9e0ab8136a54b0c348754aa39546173a951c1ed0c594a863c188d911ba24a44a7869d20c54a7e3ca864aa53b1e1c100918b227344e41a8529b8c0a1e1c4945299861a0e5a84ac6ef21294a5e1d68307252b05b41c686a722614a4e16a90cea523097484c523982663a42909c8f10f49433e06286ef05553bee05e86d91cfb094c17282949ba706340c88e9096e304fc87d810d072d2a8e5518bc496a70c1c8944b3d810e020c2b04aa38f922d4c8a3858916362dc4183816d15462ab45cd8be320d61304302878717d215b43b1921295470df43e4829b167a2a8a5b8cb53228e162458d8b4717362f8c1ca8787155a2dc45f48763228e2f8c30284c10f92172c6e98b7496e3451c3c587e50d762dc26e9c79323421f9446c86bb12520c0481c4b7196360edc14d855b207205c48fe90cf079e0de409b923916e2080477d8e7d032a374a5a9cb5317894a3e4888500a51b049c044528b82661e242abc4bf0aad4476099911c96a70f041e18589251a2c6a59ec16d16a52a8e59e8aa325162e12946caad168e2e6c945c24b0982250a940c6c505292d4e12589131286222426088dd25022d4a944c1330f1214bc88e528782661e2488e5285888a03143778490a507056c09e5281888a44c293fc233042949f639f874721821f921cac6fb04ba0e5293dc261207149e6186833c9d5b3ab40ca8e02a4ef0f0c3f55275902a1ff2939c1ed24e31b5c319526f80fa1582936c6d507f949ae226924ca4d305e492f5267848e0c141c552658f4a23c444252638a5a0d6c3d2526184ae40e292fc44d0b26161292ec30d0eb9332e66584a6a4b723744a787d8a4b30284068525784ae4262878c78d21e1495633a87b8a4a71e44928c6f70fc5493e1df91f4a49b1b6405e847aa4971dac494524986ea1eea87bd0f70a01491e4a2856b0d3e1f52922c65307fe1922878c67521e1490e46e856ca48305e48755239818a37c2878c6490c9e1aac37c90f12472083a91fc6f90c9148f60e681eea47705e41cd5239839218b291bc3dd081d24464638910a46b1bdc3c8843308821922919c6f70f22194432482350d2548c60c68e96a45f060407a522d8786451a915cf431e72121c6e548a387ae101c451889907e148a611a820ea44f1394727522587de488e44a8068a44324e43d0921f91d624ca90ec6d5209d486e7a48f3909f239da315c6810c55486636a83fb209d485e63d8948a42b0d6c19d521391ba2442908c09f0191483e085920d82b204da905c1610ac14826120868ca40f095c875520584821a4247fc445098a23e447f90e92286231c2b9849503421412901c1610ab9480616782d104b6084a42fc85f0ffd47fe1108800a3fb027c06851fb9ea63d243cf8f1aa3f31ffc42f82e0a3ef16542ff51f584ba40e28f9c135103e1fca86cc78f010615443e090d90f7947c62c791ef889a15fa8f6c09f224947ae04f80caa3d31bec8f3c78b0fc5479617682e90111478e37d9110a3c30f0c8efc6fb0fd147760b68ee8a3b7) (ReplayFast.packedGroup 6 0x508640c811ca83f0cc45e6541d9a4617a4697541b812e032288dd3d30e15336688d8cd9043a333288dc22b044232e2696c4332235325e6908c93192e17746484d219a5a34742ef8d209a5b17a42f08d2ca77b31042f48c3e97a305842198560976303ec0664bad8c1618345d68bb30cbe2ec25cac6c927792e3e5c7865517292bc632a8af0979b182c3088a1297972f345e5865f17a12f3632b86591799506682d8860991b185464642e381c60b8aa0bc74b0eae183430784110a4d504e6a38d330f3e33caa07d40f0bd2179c695540f9a3e179468e53898d4e15c2951cc8d09ca324a8bbc60b0c1e0ff288dc60d0c1e142c209509d9a6634942f48c9e85eb0bd4120871e90b310dc1fe47ef8fde216268ac0410d7a011c23e4c6184260b2a1a1c34305952d6e8d290dc96731a1438e4b338e961d0c21f9176966316fc5ad4a13847207ca4d2c7d316b226924fecc8919020c8461749e79a2a34b427c8c6093b30b9c38f49d58c1618344e0c08501061a324bcc4450add25d621f871b103b03cc25d464582ee05cc01a46298dbe1ddc86846238ee24a8a28cc5af0b3a2cca1f9cb310b462ce2003c04d000e36b2199d09d0a81048635586b3059d016e36b904e801310cc2ae40078a3201446fd83330a22381432289791b26001c6fc902b07ba25dc3b886230c52383a003c9791b2601446fd83330a22381428d8e0d09e614640278dd709ca001c4ba800907e6184c1a18dd10c2a0c847078de10f664e22004c5df1b95001e2728009000e016c02e8319103a04824bcc64500a237ec19985111c0a14640278dd721460cdc19a876f0ee237446f089771bf225e47078235223525e63cf8615142525de1ee83fc8c8b01446fd83330a22381428d8e0d09e614640278dd7081610d4218842f20e2383c7008df91ba2177430a83f309ca364c85187710bfa27f21f9c00900b601742a083f30a3f227446743338666021409e43338a3e38140288dfb009e375c83e8e0f066604ec0ab81591b2637843e0879f13b2139491b8df8866714640288dfb006200bc08184131b261914314877107fa37e427289d913aa1e7c30a8de106663742314c519009e375c9c48de10f3e27644bc84e5064237e46e8862907f919160288dfb009e375c322873f0ede40ac3b6940f1bf23744272861513a9147e0288dfb009e375c83e8e0f0a32056c219813b0aba040c3b7902b0f6a1db46c98df91bc20d0c6e883210c2a25da28cc04f1bae01446fd8c2b185214640ad8511086604ec01893970c8e104a28cc04f1bae01446fd8c2b1852279c28c851f0eba4e5c0e889c10426020c09b49c180a237ec28d8e0d185230ac28f93971c0a013c6eb86432826494c70789c10f3e48346f04a3d905a205408e49c1947a16fc4e049e7809e375c0288dfb13ce191c6148c2b211b4e5c09f49e79c0a013c6eb80511bf642346fc941720e241f46e886311c1e18544ea89e70a62284aa0bd07d282e05643e05417827641f401787c1282b08cc10954138c86191c3dc50a382ae428aa08c1c903dd503e0f983430476192a93dc31324f548a632892290c915036319823b209d502e36a83f90c65502636c8296a7671d849d953f58f164fd2a03c0f307a1501607780f308f10e6e0bc859307354ea629c8777275217b2471c7190e2a1b1a40dc8e310354396226858f0b051a2e3ad90e484c31b1413082630d15500e2628572a427484c4a55401878243fa9ffc1370a454ff63c190d0a7f71bc433b871ca5cf1c940ea92e6a7f324cc3d24727a2b21c9639386ab0e491d263688748a7ef181449c50238eb615d42bd902307394fd61e087e491ab23548b85055a0aa473a9f9c3030f1220ca9f8c5c70fd54fbe9e98708a4431b84302865924414fb60ac813ca1cb161c22990e498471e0461153eb8af60e6a5b0c80116c14fa636b8294a7cf125c3298708a7cb197c3d052279ff2489c80c53e382da39829f0c94b11e21e829efd13d12a24342084c5c102114f762e091f0a7b7037c16f80ad101221629ecd3b10f4118e63d0921f0c714f5e86886a10709136643288f112520c9c26c87a4a7ab1e8c9e9c8f112354f463ca8648a79f19cc378871ca79b1bcc88853cb8b861f8a9e4c23b03ed4f1e18188328e5f19d43df47298e5e1ca4396875f22f6230c1a9850106b614b43de53c58806251a9e1c24707094f0632982d50e154efe0e4820ea77b1b7c3bb865f273e434290ac94d1296343447886190f46075490a53bb8e9e0cea9d6d3ad12994ee60f686d705214ede4778918a66b4cd44a553b58cbe18649d887a2a767197c30b53b191de24d297dcd0d25f54ebe188812506794eb6483870aa7571d343df53a9a0921f529d3d0db0fa9471e1f491c6a74b0c040b2838ca74705e49d0c4cb24bd4a8e36b92a2a5ab1f4496a539fa1b61c22480d18b0402240443a8358a73b29c452e858b14d14e6e343806b01111ec63d887ab0eb94e6609d9397821e04343ae447f8d561ae423c44778d1a4aec349447388fe1ac423b445f88e6117c3635395862609848755393823a4e461b4938f90fe206a9c6c41b07ae047c40ec81d07dd4e2e31b8204a7130564119837aa70f18fc20848998d661b1423d43f59012226405683f504ce184c0fb5385866204a29c1c6cf0d1d4e063b88632a6ff1bdc3f5537d8bd2406244ac3ef1023)))) (q (q (ReplayFast.packedGroup 6 0xb6c4a695152152013c02582aeaa2f160c2bf874509a20cec0f08644aa2b18a44a68d0d2766252c47893ad0cbe1ddca8987a102aa510443e90848d53111435490ceaa27197ca88d3350c51543e3b08b9ca30f08048c39502a75b1b7c36486290cbe4eb2a86c78b0fc944e610091392a17195c8c555098b2248eaa83c7690cbe535a9eec4cb27b94cee36c933aaa0b1aac39f87e4a7ab4f5438553b18d9a1da432f94d727624be2477c6c90caa23bca8144b98772535c98e8628896f12dc25c55038caa462a9e1c305073e4f0aa80c2d506b60f325c5c65f1715535e1b0877d0f454e6e342939aa5971f44965451f884a147a19ac41b0669513e110944e813b057404e400380a2000a9c9c14d272523fe2da88fea55f1e2495752a18f8e4a8295cc7c7257146ce3e891b29eab1f2c7aa53df8f064f7aa62c15529ad146621694c487e714641f9537b88824dea480c78712014fae2ba93eaa67f1a7499f53098f124c2286cc08521b125063718940a9ef0c1ca7b54f58dee53d29fec6df27f9533611f94cca9830114a604281829a0a02a18c21b28610bd636982f49a2b1ab468a54ff8296047a9c5c22127154dae120936aa68b10ec9a24aa38b2e2a8aa7ec5ab25ed071e30481c692731b9c49c54c78476531a05bc44f016d51960ab9464a8ab08eca2a548184825202a3ec23528f94c6e10d931aa7671b249d954378d5a50da9c2c15d27094e1e21a9386a7ef1b9c9fb53cf8d9e4f3a98cc23726314cae06d932a9c63039c71852b38b7e4aca495c77f1255244e3e58912920b0f7c48253bf845e4efaa21c0eb2885001e025800692ef10bc4bb54fb887245da9bfc79126fd49ce3b89272a9f310c48d546b78d5e1ada320c42f0c8142460229090a7bf0ebc9ef90b4a9ef091c1d78384a9eb1e449144ddf832a06646ef54b5862252d2870d0e3229643828a6d0a7219d2e860a78ba0a06702f4305844d206611f4363817302ee0fe48a654f382ca40ca942c5b5250953c63c59112a9df1dc40f690b72816096412a8035062204941a054ed889a164c2c154eb85f2441aa74d0530fb9539e06286ef077a16fc3ee894d215222ac15786a7092953962208560a2bf08f48af54e3846e07baa70c43f0e3608fc34954df98f621b41a854dda9260ff2a6dc42901ce1fcaa6cc43d0ab9535e3cf836ca9ab1e5432754d3809a052440054d183de4b0c0f854cf8eda18b2a66c71705160bfa408c06700be02c440883f0858f097c16391baa99703b48f554c98a96148aa63c62703e5531611694c382aa2002a60d09128221dc490c54bf81d64842a5ec809292952ee9198688a973009c1fe5061847e4182053c0a7014a1b1a6cfc19d1b3d52de079823f0e360bfaa5ac30f006952ce36886c68a3f147c1f754b18f2618f292ec7d124b942269039089295f05d40b890dca95b0ad4a55c0eb19ad14863a2874d0f791426291878f0a121482a54c60f0c1a1d5c3a5852126f310c420842d181024de2164c2d10d760b22a53c6e3055552964a887daa947160c2c284cb0ba1528633b87c0a93f49b423d549da1ba40ac1ee875d062600d2824d117209217baa4dc4cb0b8e15fa8aac2ef22a9526624d80c51c0148863c28531244102de05b825901514026125892e9fff380c80484871ffd251e2018657128d4d6e0a1935aa92f448c4678544a6bb044c9ae5495811a035405754938daa18b2a48c03f0846448aa47c4330111523637c86c6a9171ebc3da8106a91301445b05487811e51c2a42d369101602ba3aac75528e10a6607680ca851f0a3c3598298a90700c49a64a3d8bd228f40de451f8a3e1502a40c1610f6e0deaa3fc213214a1922a3ec643042551ee21d83fca8f307bc02d81f2a8ef05843db84410ab951d621a840e995732ac0de547388721562a38c0e1015d51be04780aea8db0904044546b8cf61b3c38f54698866103aa33c82d03795196081813aa8c709041ea536980a24da2a30c01b0046022218bc1cd062d517e00c802101114d4e4049352a71f4e3c091545da72e514aa2dc78f0f1a104a19ac05107ae489204ec129065a0cd43ae409b8136027436353058a1e4c129a6c43b269950461179410900700ec4015459811a02b2982c15b26090ad615a82c10d8d515e273938c850303ec190811c84f309e434d8280a8ab10ec9aa545382b6143c09d54518ffe21fc1b4544f809e108431b87ff1086081aa26c033005e0ff40428128a89703ec0a784e31743047c5d08540a893145c087813aa88f042c858505d81024172453c21b03820772202c241047218b2001c8a72246000c202544589761b4423e544381420ad40645237885e48da830c0f320c1510601f8425224550fe27c8c6491df186447788f8a87b3cdc109543b813e4372a1ccc790bd231daa1bc6bf286d235626088d499c717a46744c319862329c6718323186d50de14b8ca9052950d6617814f19252e2e32c8b8aa86703840585429863e053408e4ae58c161834570cae115ca19645714853a852214c659543186464c6aa17c15302963102a0dc0e9283550b60228041052d50ae891879f10fa0dba99cc08f015932a6305861126712bc60af856095db2bc45764c31995230e418e8c3099530c7c1908ca8a853089c1108ca2a847508c3fe542781ba0394602542590021ff44059353902a4d4aa11c8150245) (ReplayFast.packedGroup 6 0x15cab2ad0cf214e4bb2b29c94920864f0ab28c6730e3d134e37a87cf0da2134aad8c4452b61593e17c83d0ac9b1aec14a564b8b2647bab24c6cf209d591e2988fe0ac8b54fcb21c3f907cd0d9e3b1853d06ce1e92b20c6eb0b7e1f52b1fc6d3052958f6172829526824b8a8abc2f90da6455c1299626ac77059492f563985f242b28e3c47d238e2492919c081246549163bd8531097e230c47884ff248a4102b1bc5932a3558d60938338ac671b244875631a0b64b72a9dc187031602640bd443b83de10eca9d562f82f60612b16d341030958ae12383b105ae433ab14d0b92b414bf61d892fc91d3252c4745627a6820a52a4dd49b0d7257c2b0fc6b92c3d58962e393ccac471e4c3ae562186a621d44644d158c1e18448958d150c89587e26585c70b0d58763628584ac3701140218340a7e31bec3c993f0a5971e54965561982da16dc975856c9fef393480a84e51fed585e2d991a0a58324a487492c0ac2b1bb486856139e925846757818d1dd12cc62de8b30ac1f197c9d984e10f4142063e786f521014f5e442894b27ad4cfe352933eac1b54cc4a4560b82da4bacad056099bd206747905607888a4252885c6f5221558167e78fc309ca38fab01c7c317b1580604680d5015957fe21c8560abfb029c0bd55fb82f24a62afcc44d0b26526aafbc7930b8e1f9aafacf492be738140ca8eaea5eb2b7497a8b12abe3171c88855ef8ce61c82269c44d0b26096e92f912b09a2134c12d86c6a62f01ec023804100ea511498b52398a6248e2af6c88b25b157ae18695e49e4b37b474981951e4942261738253207507861868257211242dc0f090e0abd354fc91450558936166c82a95d8abcf55cc23e55e5878a47d29e3c77d278d57662c595d8abc71bdc32455e18ef64cb482055dfa12e14a2aeec047008a18caaedc127030957662cd91a0abaf06941a955d5851e060c19c511b8dc6446aae9c4d324bd4ab625f92acaba3163cae7c44d08f54cde2269336ab9b1e842708616ab9707e467655bfab7e13aa256c47b095a11f2ae4c6bd0eb9571e2169496a3671e3c3b7830d23664a92873c30f21cd5716a5a875cab8712fcac243f18c2a0fc2a06c76d28194eae3a293aaab8310ac4004ea18caa3a8297fc78925fd56fe32983e9209d56f621584a4ab771094a4b55b98f1a1922adbc04f00960ab2adac6d5299d56ce41f8206ab631bbc48744d78f42135c9d955af80ae016432855ad8b6a468226cc77d06061362ad5c1792a2d458e8b184a4ab53072410855a78dba19643bc863a89df00ec01f84eeab4b19643bc87a2ab471dc496555a182da557aacfc6e10e1556163029584802f210c00b50ab806200cc855425b84be096c01a559d88a61144a5a803503c20cea946d28d0671566e08b84ecab33049419c5597817a226481d55378c0654daacac4cb0eb9564e01983f9281941063b19040aa871d8caa1559187fa11ca820c77b2081563e04280830d251c4632f87a11276343448393b30e220fa424b8474ab1b0fa4277558b910a15c4ac4c6a3125154b6325952d0ca1561e2988bb6ab0b1e144945583854e432431d511b8d92197c88d9506900b227c402542d8b2a02f4aba942cab031bdc3c8864aaaff0414094557d9ace433aabdc7cb11b2237c494913d0d4a0e3226cc76309b155e636b81e3052155de3c2865511ff100c47f93f6aaeb049cab1542d8db21aec9b89409285a079c8344dc99e9e37240d78e74aae71ac43628296aae34d040c45535aa6a05eaab7c04500820a3aab6c17b020a062a872c5c321c94ab63bd92acaa9b52d4aa644ad895a0ff2ab5c03102f555a69ae817aaacf0a3c0be8338aacb083478f507f8da241fa97ac77d25e93c7e3ca8cec9e2f14c45dd4e679cce4682746cf0b1d7606947314e87a19e557c733d0e9109d379673781af1b8536f66de8e67035e3c7a6efcdc51ce206bc7a54d9f9bbe367c7464ddf833206546f24d9d9b3a3c5c73281af1b7536766ef8e87033a3672ab1c5952ac302f40c54d8d9c22389c0d78d8caabf13042da84450ae5366e0ce8d9aaa730804a9c555d8cb22422aadc25d0ab51a2e130868b21d5411e3b8904688e3117423886c6a9bf18143c3820129bd55663c78524a76b1b249da555786a621ac49953b78d92197c9d993b70e15555635595538d7211d2aa8c43907f9553e371870aaa9b079419d554b8cea55263c6864aa08f1b5482790470c59551e03488b5094955163b686752925550e3bd85310f4955060af8128aa7f01642068034aa7b19545f343e587ca1352a9dc6910c5910eea068087087607bc31655398ef21b7432c863b243e1e8aa9bd533126943d6373840311fe43d2a9ac02d09a954ce3e484c118f548863b19220a08f0794823540d8c6650340f75531a26e43d2a97c7fb122d4bee32f87610d924eb431482d5129a4bec148552d886a1a4aa95c2f90da61c8aa94c20106a20a9ca93d0a910e14eee39f93baaa034eb4a809512aa4b3434483861904da1c2aa91d1fd01a202848755521a7da04f40ab833caa3f17148f1551d8d424342873c75b0622439c2c345838b221606a8e86450b02160c26984530069547626884510afd546e22680bd0db211f2a8cc03307c653d2a8bc30d240d41a62599068aa2b04940c35367aa2e1d6c2bf42db86724d9c147817d0b090b669d6862905b2)) (q (ReplayFast.packedGroup 6 0x29c2b40caa50efa58544a490e902ca5a02ae5d67f09821f245d3843b077e1df41d4876329d62814b4288e9154a29c4b0a894d129645ec4789687179e5a2456e92f506c20c0ca6b86052b955a26504830d0ee24b2c5e9915716d55a1e55282450f92180c36695b116d55a160b28aa52d065852ad1c30d2b45583e3b1960eacff2e9c21d8bbd078259b60bc958b889a164ca515233804648ca9c4c3070f9205b4b30958b271159a617c903b0d76452ab1ec10d027d446e36882f92296446ab06c94b2cda31ea49cc6f1127157a6b3095a0974f2e9c59f877d0ec659942da8b6aaba706746134ba7974e2ef2a92c5b12cc9452e36982f90e3e54ac21f914b07a92e9e3be843b0ec61e645d395d307862cfc55287cb2bd214a45d484bf0a6204cca9288f8aaaf555caa155e9abf2574a474cba908760ea447495e8aba7574c5d355fb929650066988928974f2e9cafc87990a5250045d455e9ac8e2ea226cc39f09b12e9e21d83a9167e29c45ec8ba717525756b2388e98b7a230c47442dbabaa0b6a856d0ad2065574e21d8efb078d5496183816521f6244c62d8b62a80314c40998eaf262f04fc87d95d2a25b197ca92511b8e3e0be42c980bd2076546c4928255298d40de432832494df1b4498b48f98b264432388c6f1248910ee58988f90876495c5378add06c249843a7863d17aa1d8c388937f25ae2f4ca9c8aa48e2323e421d903702ea495c5378add06c249843a7863d17aa1c4418a927b0ec6446c552912d2a722f4a91cc6ab247144ee37d913aa4734dc423e8437097548ce0378128a25b095c37b85cb2bd2011485b511b91f210ec81b81750e2229bc930874f0c7a0c5412b927b0f321bec17282cb059e4d0488d9071051d446e37d82e5059e55bc2e5963d23d654fc36b92328e2323e4896843ba4721c4447c87992802446cafd86d524f6156c1cb86bb04c61d1c3a78315087557eeb34923902ca29c45528bbd17aa0b5c12283b71d0e2daa88dd40124721c445388aa5179e2f5456e82d72235500691c871111f249ec537877d0ec61e64af283990e8e1d3c18a81752d0e2f545388bcf15ba0d840ec93b4a47323e4537940129624c2c0bc85ca8e2323e4afd929902ca1c44b0688f9061a586c5378a0924721e4c96a560d91f24adc55253b7847a424a91cc3b724711c4647c90990d764adc537877d0e7e1dc431e87eb0b2e2a945ea86e3177a130453886cb05ae1c442c493b68e23130437186cb05ae1c449dbc56d11b6241c385865f179d1c4636286b30ec62f3c9db84e10e214a8603e82fe88775774ac9843aa34b16dc950514b86e60dc48ac8089096a1c8a537cbd914de5a14b3f84c10f921d8c3be8aa50772585468392f5129510eeb06843aa217097437a82ef234a1b44927914b2cf929beb4288f90f3249ec1cc924f02ea05c43a3874f14de442cb43cefb0daa564c21d95dd0df25836ad7803494df23e4927830124f65a14b3f877d1df607d488583bb0b6e3da4b068a6ea21723e4927875924f6097417786f5234a442a950d2a10ad9442e12e87d10da22814870910aad0b59fc47c830d072e05942b1877d07761f0c3ec9683929243a4b40d55f16d510ee36a95dd0876564c0388034a4731e6429490fb24722ea2b3fd6691779572e5e983510ca61e54ae5567d8fa2493c3ac910aacd323e40bc83970eb649a2b0ac3b92c29599e1729674aca70d84a9c53d78eee1d8cb33533f84a658f2963d6530c51161626592c689b30d841d783070eee1f2c9eb933f09b115fe1d783070afe16142cb81652cd21f62b3cc4d70c5159ce12393de85eb08e486182f4acd745ec1a85651848e0e7c9ef56478b7a4c2247ccb1311f20eb459f53158c0a4c52a98d53111894cbe1dd8afaa62b1964af0515b9226456c8c548f991f22cfa164c6f50fea0b2411a9200a2af091498a4d03a682532c23d48f9acd623e4b2349398d9e594247cc8f917b22e9c5388d030b2624e2681c8f922ae2c4a5d3d679162524e6a8d926b086e501c25d48f9ace61f2c3b191472bee2e9c5898bd317524cbc25f8c7b118223e46818bd50cb224e45b5515797b22dac9598949208659e45389157154a244cb3dc165274159e65b586eb0996091cb3bd63b125d59d612993b8ace70c1c589566bacd62cfab36c69d0fb9340e8a38bd30efa52c487f8ba90b2e14c427f840316d52e9e3cc85290c0a340c2988ba6acd72c4c3be966b0ec6341c5de9533129259b45ec9603228959b65de8b132cd6468cb3656478f322ea42949646acd759ac5895389a7120e32b38d1452582252c34e8928acdb1df43b1966d0efa59c453884c10ec61df449488851df64b94552567189821d8c49488852cdf091c498566d8c0a2f4c9bf93d98b2e599226dc4db0cbe4f649d9566b860e2cfab06c7632cbe341cb065669a08a0e32b33c5b72cc9432686482aeab4f0804ad35665875a0c1c3e584c102da59842b996638d4e1a8c5b18930acc30eb4183816d2af5597e3bb9116923f247c611d05318454b063e487d512964b044a455e18ec612fcaf0565d8c1a1a246a35419860a091c0ec838b28320caab2dc3b5278544561779114a67b0ecc376824b2679269e3b184bf0a6220cc4d35659925223642b544d78cbe180c3bb87c70ec625344a58d0d11e2135c4945657a0b623b2ac4c16d0f964b94abd88852b12) (q (ReplayFast.packedGroup 6 0x1d841be845d02115abe5cb950b152d21be52e84b12a5504261d7877d060e0df452e8b9b16fe0be408483d52d5e2dec1ad886f1295485e1be845d172140c61d7877d060e1f2c90b96cb170e2e6c5c884b10da2180c3b086cd2d3a44542cb8a97228a40c4804894b0ad224a2b65d3d7242f091c3be83070f960df422e8b8717362dfc5c886030ec212c4368844d0b1e44542bf8a97097a485cb0a566f9292410cb3756c9860e59bab5dc761075e18a44a49043129a1b7c36596baad8f1ae423e56718efa1d8cb3856c58f961bb4125890ea06f1d84183836103b24f0c1cf903711095b0e16a96c186b60f52b5fc76529ad5af63e582470d96243a912c3af0c522534686894b0efa0c1c3e586030ec24eb4a898b95276624a4073836506c6127c1ec9224ace30c1c3e5858b0b3a1304b3856bba25a53da9f2c76127c957eeb4585390ec61df43cc83070f9613cc2d184bf0a5257ec8a255538da212c422084392aa61d22b5cca6927862b5ab5bc307071a244cb5ac24714915ace0998a62ad6304cc5d156afa5662d5ab56c3732d292e1621d8b84ad5716ac8a256a5a27a254444488dd098a16bc3ee869f0ae556162589584acd72b4488e8ad6ac8f1bac5ab560d807a25ec30f86231429568e3758ac4aa3b1bac2d987dc975b1bac2dc87dc8f8b1bb4b3541098b820ebc18387d30efa164408485f92d2a0594296835b0f4a24d44999043128a547222ec45d2d161f14ad18bad2c1a1f4c3cc9646acab163cb4d564785f61644b4a837b02c212c42ff560d8b220f542589646975b5a2c5d6859105aa0ebc3be87632c1a18a44a588f12d220d8496395430f4a5a9c29682e50bf22a6c2cb824b2ca95a46b4b8ad0975b5a2c3e9879907aa0f44b3a8bad078d41e6b5481610bf12eb61ea835b075e0c1c3e7877d0ec61e64b0696790c525a94a8896a712961964129917b11e20d44aa181f9175e2eb45da86d70df241e48d386c6ad031e5437c864aaceb01fc03e837a8f8b1174b4595a30f8a5aaa683c58f23e25aa42fc87450eb65a423e2c7c50fa60f1c68396752c1a0be4b408a62aceb59d41ad83ce9a0f1f4c3e283c705aa091c683960d0f8a0ebc3e9877d0f321644b4a83732d52165cb409655953659545af4d07848e0ebc18387c70efa1d8c36f86290d96341c4a6894b1252243c25e84430b2215fab55d68b0fa61f14aeb5675875e0c1c3e3877d0ec659e431495112d4e341c4a586531252188c25f8bae8f8b1f1417282ef05aa0ebc3be87630f32583436f86292d4e25344a582470d96212c48388f1125e1c2c38781650ca6196424b85910312061c2ff80ab024e14b4004827d0f4a07541ad93bb079e0adc327969717691f16b3a960d07aa0dcc1b887990b225aa43e29647096e5a044f956478e4a51dc2ff560d875e0c1c3e3877d0ec62edc2de84bf2c8e2304461960cad5317e4a6c85faaceb0ebc18396792d4a5a9cb3a9697175d5a9eb4b8a62ad4b0ebc314894b22f61b7c183877d048e24bc0b2859103120f549a0835b06a606340d08dcaab47568c22e56a385060a2c363566b8dd62a3ab27c3310315575e1e383d0ab474f74b45551daa3a0e321e6c3c70799536e385870929b61e8222ec45d16755616368911489ff0f5484d83ce88bb117427f5381820a55026a4c4b10e4913fe1d783070f8e1df43b18ad706c24e045d184bf0a62568c5e295d7153a1bb46a487dd129645ec46188f12b0a0d4427f87a7178607e41ff86530de21932ad1c629263a568a9c0cad727022f143be83612bae136453487d3078e593aaebc3af060e1bd417795d714d21b4c129829516ce4d0495982cd129607e4b3555d7875e4f0c89e895125662d9a22ed68b08ba575c5e256a184022f0a8c5c60526c2462ab40c3af060e1f4c3be81332c8e5a54464835b2d015a7e33c87950de2102c32455d78ec6575ab4ec5952d3712c42fd55d793f627dc3e9969506e60dc425b95d714d2593ca9586f5078d575e1ad877d048e575c3d2852d23ed575e1d78307126a24cc821894510d60e34aeb9144ad2b0f541e7954d85de0f1a22ed68b075e0c1cb3c876317821174aa655a39746568c56b554dad2e2e8a9c0c3070ec62b5c1b0969488bb1dc44fd89f7075e18a44a689070dbe0c1cb4a85950daa53bc1ad8a69275e091c365892f02ca062405a90470ca61c2424b954d2d1a11740f29380ad33113436a80bb2a9a11d41b883fb212540263769008ad2f0eecaea56958dbe1df41dd86292a2225344a586530cb242a4455917b17860d443ca81f916ce192ca6a85bf0df20ffc54e80c5092a124c3538707219d59168d890e32c8a00d2980c2d726015a4e05a844f08f55a3636a90e32d1a00d2aabc77d06c20c0caab53e984ae4fa2b48c37302be0cf2aa6c771275e1b5423d8475016a0fe4aa68034ad1f03142df8deead1b0fe423a568b88762c4ab44c4cb2c955a1e06292d2a6070d84981561fac3e57c24a0c65904022502b42c1331d5d5a0643a8352acff091416b827cab9718342c253d18df24f42ad1c3612a854bd68fe8e090aee38325d3c6f10f2a19cc32448e9860e0e3221dcba708760f045ec967f09821f242b18ba708760efc1e0877d07521d8cae58a09140a23a455287c317aa58544a6894b226e569c5e987952d025a145e795a325ea173c6a056858c064eb497a82d72a2e) (ReplayFast.packedGroup 6 0x54dc9f24697906624d445b95bf224d15fe301932d27c915a60b092350ab9159e2e293cc870b092c1c243fb978a2d9c1fd85970b8a2e8c998954326664aba1fdc76324a62f0ca9c9221153a478c5d143cd898257a21d3c1f92d01096e82190e907f509460998b7a841714d45bd41098da61bd44ec40a98212096c1d380a9075e0c1cb3783cc8153096c3be8109129623c45bf80a90ec614e43d2835b0fa60df4063c3c7079d02a618383af1292410c1e68247071a4f0c4a588f1129a096c12881090efa1f2c05486030ec25aec3668929018e4cc410596710ad2591c487420b8ec2184c4fb89fb178a1bd417786d116fe2e8c29c91270f4a194c32b835b0e422f0c25784b52d024244105928c818f2524821838d129a1f2c56b85692b46243a054c307075e252482183cd048e0e340b2825b04a204243be89311292410c4a588f113ee27ecb5c8bc116fe1dc436a87630a72449c3d2865306b6486431693af03d6079482390e3016a097c05480c72bb602221e6c2510212096c534967114b9096e3be825b079a0ebc4a4904304a2096cb5b8165021217542c9844d0fa6528a22ec49b0e1d096e08496ab0f960c1c4a5825b0c061df43b08929097a0ebc8bd89d30f9e04242ea845d0dea0bbc2c9844d24be15fc537817702e6090c5ad907e88bb12f41288109075e1df41838593089a15fc123895714f259e4912425b929623c412881090efa11748938a93089a164c4a49043129a44dc1d78307071a15fc0b284cb04b62dec9fb8b5689b31b7c384445d9292410c3e78251021217541d787d3060e164c226845d0dea528c0b2838d0486091c83f860b14e9117622687cf04a21174121824714f229d432c860b0daa523453b445d8f3204242ea877d0ca6164c22689492086252c3e783af060e1f2c1c6857f02ca1d1425e875b0eae53b422e95df0cb2096c3b185392801096e22687cf172227744f08b970daa1be412d445d821217543e782510efa0c1c3e58a7917362f745188a2f09b21d8c29c95fb15e64a6c4948bb70ee22f8c69895cb27a2142c873425184a21d843b18b9104a21d943b1875f0dae57742b38aca84a309443e781090baa1df477d83cd08ba164c05e86d9089a546c935843722ee0ff41ef857f048640ec36382f9098f0bdc91c445d9df60944084877d129623c422e84c70c4649cc32980470f4214e42b344c79df609445418acb201205949d0969088bb252c47881090efa0d843d285390a6a2a5c5bd967b2011094608482510ebe1d843b1876516fe16748a2894920863bec22e86d72bba131c2b3c9e129dd131e18392e51505117618392e515510e9e8ca914484a304243be8efb08ba252c4a488f121d2410c1288567074e131a2b3c2510efa042477d845d1292410c874894b11e2253489b80bd075e0c1c3e583a717822a745bf86032a1614e4b3c892917861e845e293310ca624945d193bf1e3d0e9e94b810884a31df40848efb08ba2524821894b11e209441d384c793ee27ec5bf94ef0a7240d456b43a782120c1cb3892e5152d09462c4877d02123bec22e89492086252c05e85d5075e1f4c18387cb06fa0e9c34d8697071a24a42b38bc1153a093c3e18bc505f240ec5b3825111310e9e2c4877d02123bec22e894d1a1a252436c80bd075e0e9c5e08a9d0c06093cb628bc50886471a22ed1452c2a167454e43a7a0863bec1d78307074e0be481d824312610e9e1d7877d060e1f4c1be92e5078e2ab4a808aa8870f1bc4af74251818a173c1e391d51bdd093e314894b11e22e542f193e48213042421d8b86821311740b6845d075e04243148949208643a44a689070dbe0c1c1c682430d361a9c5be824f0e5a1d843b285730b662dbc4379182849f2df418383af021218a44a49043071a091c12782510d4a1a6c1c3900914b611743be894b22f6274c47887cb1252132426384c5074e0d84a6b95a506a60d443d2866b0cd20524102854111a621121d3c629129a34341d3888f22ce1fc45c2803f0ca658325bec10914b62df25c2c629129623c44a689070dbe1df438487a12a2210a41b2854096fb0c1c1d786291292410c1c68a93848e297252dd3d708b9274e027804d06b1247616b8aa890df188c9e093b888bb0df422e810916fe247452e89d314b62b2c52e83af0c522524821894d1a1a0c1c8048387071a2a5c1d3869b049e599c447886f1721274e1d786291292410c4a588f122f61df418383610eca541cad2835117222e5c0fc86d713a6296e0b288f893a70ebc1839009071a2a5c12182e50df22a4a48ec37d08ba2dfc2c889dd13c20ebc0848629129a241c36f8247258e1b2cb5d892f15962e440b28189030e0494b4c80b527ce411a437c8370ec24eb432f891d0c3118ee36c92fa87f74bcc2b943cd875e1f14868410990de2e6c43783fb0212296c3be86cf075e1f4c183837d14ba274c17c894d129624e489b917b172e1b945be863b06a2194c1ad87f507992df617c81f904022a5c37a82531527589c1664a5b87f60ebc183824713a64bbc4a4486fa7ae0fee084837d08ba2e1c5cd87d30f320df43678b7f0b2211349ee84b12d2a11d42ff83fb240504268188109170e21bc5cd49d38b6e4512437ca5d2c7221ba084d3d720620df422e921702122e145be89d3139e296c17c86d31df611342c9903b15261aeca7990088213))))) (q (q (q (ReplayFast.packedGroup 6 0x1a961d3876301521df43cc83070f961a9421d85290a7234c45dd8d39897e446a5adc13316b51a961d3876301521df43cc83070f962eec25f85310d4a04cc683859716b74c244608c7b1a624a0c63346a5815215fc2c483a70ec61df4183837d17924f645e48bbb0a621e64b4e85f92d5241e4352815f0ee24ebca9d47c3a77e524a2bfc57f097e13041d387990f8610ec2948539202a164c5d147c3874e1f0c2bf84bf09822b8e25e8ba31527170cb2549d98de654aa34bc23707a915fe1d387630efa1e6418387cb13b215fc34b843b0a5234c488d8a9290df16ec562457f8afe1f0c4ec83a70ec61df43cc83070f961a5c21d85291a6231ec41988c1126a22dc3d287a109da0d6c08b833910de439c02286530de627cc5d78657176a452c3c8909119d921be36790348d2f15fc3e189d90ec61df418387cb0d2e2b8c3028d390be21644929886f17852b8e379876318f624d43d089a78ca61d2234bc9d90b2a40522bfc3a70ec61e644ec89a7087614a42bf8a931a621a5a549c77d060e1f2c56883610f4a24d46988c7a8aff27643cc83a7134e14a421d877d060e1f2c6988a930afe2eda549c9a708761a5e3b1877d060e1f2c88d457f8ec615fc5d787710daa1a5a537c6590cae2b8a4d3c9d90f860e9c3b1877d060e1f2c5498a6f18f6269c46089350f4a0d84579931515de1bdc3c892532796165cb354a6f8efa34e469885910be2494c8f0886f14dd269e54987cb060e1df43e189d90baa1d8c4948c7b106657844d3888510da24d445b803b022e1e94275835b06ca0d8c21383d5079e0ce41d483c313a634a42c88d870be2494c4378b5a9b0f08dc7a48b6101a6037417f82891b0d34a60c5818705120594b5b4a938f960c1c3be87c313b20e9c3b18a9315a20d843d2893518f6181469c90ad1a612a4e1d387cb060e1df43e189d9176e1d8c5498d290c0a34e4856cbb50be2494a694c76318f620cc49a88b70f4a1e84276835b0ca6196408b83cf176a0ce41e186f70f224efc32549d98f860e9c3b1877d0a5a14e429889d92d152a4e3be89d98b2a17e42e183ad27122e8a3e1c0a9074e2a4c3e190ad219243444ec85931a5127663b180a913b22f22694c799074e175429487630efa0c1c3e58d29223731ec46090e78b4a4aba868c3a70efa1e6418387cb2d1612c42ca9015201a34e47a695530aba0394af089a7029605840ad81bd085600ec7d88eb3105e0d8c0268800a19302a41d38bbaa15b14b429c968b174b12c48fb4a93974a2a4c21d85390f3214a48ec50358ee21a5e29c876318f61a5a3e1c799074e2a4c294843b0f8614e469847c3952610ec29c8799074e14a405490150b261f0c5e44d41875a0e32681c307075a06341c64a9395260e9c98b859101522eec0998eb2974b130425f8ba495271d8c054877d17921304437472d8dc22de21d3c72d2bf20e9c396876301523504549843b0a7229045228d0320070be481d86bb2235350639683a709961d8c054877d060e0df49ee843b0a72290452283ad24be0594b348a7d048e0e3444288f10f4a0d6cb4a4d0381521df457b8a7d06c20eb493293c296fb55bc3e785932159296e339862e900f138472045858fda536a245c08124dd0e9e1d6872d152610ec81a853909961f3c054877d060e1f2c1be8593089a497c0b2817702e6122c26d8a41148a2de45f086d5074e1b2c53e8efb017a49ac81983c7280e48e21d3c49b0152291452090dd0a721cb43b1877d060e296c5f396450b0a2bdc1b087a5127624d44998907208621ac473891306a2194c1d38ab28b0b1f3c3b8830f0b09122e265964b0b2e164c92f844d0a720df46a090151a72143c2858eb320062df45f086d51a0638243e58b7914fa0654370848b048e1b2c2f687f7100d2df629c86c90cbe4f945be8b78a0bf241c473503581522faa6a0c5931df60f1c7f24c9d8d92309e32f93e516fb4f4c4734a93a7ba1cb252dc6dd0cb22a4a473c6e109361c22396c72d16fa159c21d85390de6296c3c987630efa1e6418387cb0c7a0ea41e193cd11ce2a745b386d1049603143778d41095e47547028c270a1e15840af8dad1b26372c26e818d125222141c648e78e5a2df452d8567087614e49e685970f2618f41e183a90de61df454e8b67049603143779035193a239cb5050358dde125c3688d418e3a1c8c32982d5224e0aac426893291cf1bbc29c85eb2062239c32988f1224d2e1610090c92a152df63968a5b0f261df45e28b7d0876350454e83ab04961b8c5c28bc316ce126c2d480c52062194c893893b1156241c24886990e1140c637b864b2bc607e41ff82af092640268a188549a83475c39644db8ec6136c2bf4c9d8b5203142f582af109a23925c2c77d0cb2569c90f912696fb1e4c2e2927724a644443f386db07522f145e18b67153a0314ad3824b040243225adc76314df1df418387cb178a2f0c5378a9c94b71e4c52d85890b165a2c2e292770bf647545ad8c9d2ba635025adc4c10ec61df418387cb125222141e692e5151d2a4e9f7912694df19648c54a5b89821d8c4ecc77d10dd1cb6054872d179121be1d693888f87162c29c80a90efa0c1c35286d50f852116183905e8f8713043b180a90efa0c1c3e59533106624d445b87a10f4a13ac329836107d24b0c57b472d8ec602a43be83cd16f11a963b18beb17c2) (ReplayFast.packedGroup 6 0x4ee45cc839b169144ee2978bb897334ee489d93c10ede1b7c3a2925f02ca2e649e6c92f16394ee69dc876f178d4f063b78be8a7731dbc5ce913b1432180c3b7874717d22ddc364938916924adc55786e10f8e0ef49d4955f02ca545c8758a7b04860b5c35453a991ba253c9cfd2b316394e262d9960aa6e31b7c3ed5337848a4cd616b94a6a513167c944532d897e14bc947513ba65a2864301876f0ebe1d145ce8be922762f1c5498bd7266e2ddc2d49335256e4fc45a4936b977212fc2978b1d251f1f2c18381330f124a3a99ac76f0e8a2abc99a926916914cd63b78b770e8a0ec499a8b1ca66f1dbc3a2913b178e0ea41e083c316922abc58e8b77266b0c1c1258a9317ae16a4062964b24be171c0b28bb9266704cc441513b94321b243b78b9d0c061cfc3e48b770dc211148338aaf22760f045a4824b2c5144ee37086c90c0644ec5eb87e7228e17145f29577177123fe3c288fea2771b8424d913aa65b1dbc5f6513b8f921114aec859b11b622ac4878491048602fc84c8b490496091c557913b14f512ce37a8c66866f1cfc83341e18db207820f3d3bf03ce54b216dc7450e861d04a1695752ac612cc19b933705b60bcc83453158e2e1b1a969c8db11564b4a97dc4972a550786a1681e089e300ec01f84f0a5f31d1493452f38bda17ac0a880e528a11fae1e090990d761faa977c7470e8a05e487586c50b0d4b1e2ca80bd0db20f3294bc6f327954a3637d87e48e43125c3688720a093126caec8a1ba3a64a1250cc7710ede2f7c5c88a1917c21cfc50d863d17ba41248a387e515522f6c34486bb0cb242647f483b11685412637d87e5078a4a3250dc3c1251928663b892c715521dbc5ef877717224a5cb4585390ebe16ac976894b11e2449c9778bdd0cd22864824849b16dd28665c8968b0eee16ac976894b11e2449c29c87a5045a1f4c50a8a19063206e40dd87fd2246223443e836905ea286c1d185cf1fad4bbe3b8876f17be2e4494b968b0eee16ac9638aa925da252c47891270ebe14e43d2822d129e1fdc4a490e90dda285450c86ff162e0bd41b28b4325de4ea42f581bb085601a445a8a1b178257642534a1b97220bd45a18a1b142e0e6a977ca1b142e162c1cd8bc0a58f1dc43b78bdf17222c5c17a92b716854b0e37585b30fa94a5e3b88b170ee22e443b78bdf252e2f8417a8b4324fb0f0493e52978ee21dbc5ef8b910e8e4a5c927928ca52f1dc494b8bc10b6e1dbc5ef877717221d1c39f8aa925da25344a488ab21d24b0c5a18b1716de557c062816525a6481c875939507fe29d435d922922ae2f6a961c7710ede2f7c3bb9297178216dc55492ed129243a45c895a116dd4a5e3b8876f17be2e4450b8a1b2a124a365a182f5162d49be17a8b20a44b25344a58d0d11e248925ccc24b048e2abc77d8a7a9727557c5bb4b8f8eee4cd4b2f4b8d971a2e6432b8b9297172e2c5c7526b97362e7432f8b90a4731db491c52658cf61c9291cc6f30f1618aa912c7772c1d487e0cd8e08a42f10cc20952158f1e1efa88bc6df273e445a901c2f92075450617c963e8c571b3c33d946b233a18ac38e91410f75478e05d8188a3b3029cab451c7a4ee506a8cac09f02f5460e2df9100a2973c840c79145a68237a288dc43f28d9434670681951d6d43262d18781222d42b63bb87d4a0ff0c0c3b58c7aa0f308c40e782b1041d12564558494a06b3e7471c84e51f1d40ce7998f4909ca38a269cc315073934c60b292a4874f1b441d34d298c1659721f8c42707e133c636a959298cf1f3c83f4bb5845a53121c3c6cf070d2eb63c08bac975f1f3cae54b5b8ece543a571c6cd25f1249e220936a90df1d8490a486380b25272401c2e507a9180632986570c922f9a2bfc6cd25f2076449345698da21c7a26ec14b1005136e3fc88c8898f450c44444b38b2a02f436c956303120414afe443b8f22578a1e6c4b108f611cc9b8844b28f61d221d3c4b10e450c9e125957d10890bd61d387630efa1e6418387cb079a10ec29485391a6234e41e6843b0a721e641d385291a6215fc63383fb0ec61df418387cb15a20d843d28faf126a218c63d84dd064e392c1cf815d0c02298c1bd84c705f20bd21e6c3cd16b60f341fd886f09650f3663383fb0afe16241d387630efa1e6418387cb15a20d841e6852d0f4a24d426d953315c631ea26dc60519e215a45da43cd8bf2170c1e644c7889a15fc21d85390f9a0fec2c483a70ec61df418387cb13e627c45688bb7075a0d8426d87a5175e24d449986d5208621ac9e183532d6602f45be84c72065341e1cf8a7c98cf02a41d38bbb07f62bdc5adc3ad0d4b04ccaab43fb87f610ec29c8799074e14a43528d310c024c5c7578133087614e43cc83a70a5215fc2c483ad1fc20f0c54d8b5f018a3814a0d91fd031118062bf858b074e1d8c3be83070f9634e45d144b38a6212fc1d387630efa0c1c3e58b5a87f71a941d3879907f6170c68343fb8f320e9c2bf85890d4a1d8c3be83cd07f61bcc25895850da21d242ff87230ca61104a3b90410aba0f3c49a815f0752410c694833887f71e641d3857f0b121a9425985970efa1d8c1e68531097e1f3418387cb0266599498483fb178a23041ad84db18f60f3c5e086011a62319c3ef877128b912ce8f085fb2d5241e4b4e84b3010655d46c3c2ff07a90f365d183cd16bd)) (q (ReplayFast.packedGroup 6 0x4894b2f4a299452286436682e7049e134cb4587770ebe1e9c58892f7129a252c68688f12b9a194c32b893f17851e9e173824f09a61e9cb454af996362f14b4b93dd176d28a617384d3049e5a2c5cc897994d229549ee96a68f4f1d143d3493f8de21d223d3c59102f2587495242d9876a0b6417380a9049e134cb45877714321d7c1c493ad2d86544a1c4ca892b0a2c6a1c0c151037a44841b442d985ce0ecc16c824b0eee1bb43ee894920860e244a690a905360df43e995d705aa4c7c0c78f2085b30b9c26983810a5a093cb458ba505b10e0617382d914320ed4054837d0eee1f4c3af873f0f4e0b54177893f048e266c4cb96ad2d2a2a248ac835b1eae0e040fc8b190cf233b249fc2d905de0be416a82e7076a1ddc524824b25da253485490cf14b11e9e173824f09a65a2c16c8a19076a1d7c1d386f10f4e5b041c047a785ce18ee0548b1887031ddc32b86e50f4e4c743ee42d994320b9c26982d90a7a1c8417380a916350b6650c82e709a60ed405483190ebe0e0416c8b1a8703286417383b501524eb458d42d981521ddcb2f86c90dbe59e4a898b95129a0e04114908501ce44b416c887d10ba0b7a269c4d3165e0b9c278c0a91611134e2698a1905ce095c92b83a90c762e6c1278b99170d134e1738a190ee21dbc52e86cd09a62e6c935965f0dbe2534483870b05ae4adc54b44d3943229741278b8705ce1ddc95b8a9725da0ef41228b09129a42a489b96af0de20e9c9498b56894f0b541d342ad848634c2127c2ad094e0b9c50c877709e22a5c1de824f17364ba44a684d313c227742c487c70c0648ec5bf94eb14ba1b3412295b116ad13c695b84d2894f134c95b84d3055a2a5c974894921d2129c0b284f102f225e45bf44f1855a2d5a253c4d3055a2a5c974894d14321f1c30187470e8a545c8758a5d04861b345ab95b124d22dfa156c4a7055a134c95b82e70eee14e450c83190ebe24fc3ec894b129e22ec47887f709e2449c3d286650cce4bcc028804f12e2539c4e3493f877a2a22390c7772cbe4c749f244a7855a134c2c592f916210ab6173853909a61ddc50c875f25ee252c478912727ca1e94329865706b60ab42c4858b094e4b3417387770e8a1cfc9348bc50de233b4885864903f22a745b383ff29cd129e5158a2724762f0a156c2e70ebe1ddc29c92f7129623c43d283651432449c33386570cca25249f2894f0fee43a445d85eb0bda13c407282ad145228ac5138069116a129caec839b17850ab639f82e70ebe14e43bb8a1925ee252c47893e51292449c329894f0fee17ac2f692b701ca22ec27887a506ca199c332882921d2253485487212bb20ab44b7897307362a72156c3bb018a0ab40fc834b0c9606dc35d8d30855b031437583bb29ce24fc1568051048a0b8a390c4f1138e332a269c2e70eee28643a2873f09a64bdc1dd80a9129625244a788f121d21fdc57c85392baa449c9f28b47166e194c32b8b450de233b432481f9164e0ffc20695d929ce2cec54682ef2aca4b9c39085eaa5cf26d44d8858925cd2be617384d301522cba269cb0915f22524874894b11e20b9c3bb8a190a72449c9f2865715fe4dac9d484d30b164bc29d4d39f15561bd45f1539f8de21be455644d385ce28644788777224e195c329853927ca1cfc58c95af248a192458d8997161e2c44544840d09a65594322536b8e7e0b9c57c894b14321ddc478853927ca449c329865715fe0ed44a690a90dda092c58280c5055e07e49b5864b16314dae58c86f116354b9e322903c95f30b9c3bb87d92c820ed457c48f7848e23da948c2f925ce4a4271ec4e51c79220e12580c52c76220a840c24b2b612e663b892c68e6b55ec2b942e78e6a2e643b782e717da1bcc5ce8a190c061d7c39f8b932796444caf88b1d16922f5c2cb932d17711cd63b78735155e2e745e39081169205b458e8b771226222cad050818ede2e641738bed0e7e2e4e1e0863c8e6b1dbc1738bed173a2e643af873516922e4c5e3908117ae159c5dc8b1d21131e24a925081963a13042c5859f1286091c8448a7a97271dbc1738bed0e7e49dc3b7873516920b9c5f68b9d1432180c3af85970b86171c9b58bd68e6b1dbc17395eb17d90b9e3b79081155e0ef43b7873505ce29ea39ac76f16ee2e745c98bc70e6a2d24a8b81652752557a173c76f16ee2e4c5e39081155e0b9c3e38a190c061b34ad8894d273d4f063c187dc97271dbc39a92f916911cd63b79081155e2e749e08bc70b6e05b49e992ed0e6a4b9444488dd17254f4e3b78b9d129243a45c953c18ede0b9c8408aaf0e8a58ecb25859727824bb44a4904312262c729e0c735071a44f44a892e8a713253497452918da6430c391482181f2050c41052418b664402840c7450ede42045a48b9d05ce2ddc9c48bc72c760ed4920913d12a24e7a920c76f071a0c1c58e508184ba2e6437a876f173a1d0c6338b77178e1bac22284c124810b9e3b78b9d04861a843539081178e13041738a7b048e09145a48aaf24834a4495283a902ca2c742db85730f0653a2173cb990ede490455782e7048640ea920c76f04962d24a8b8165173a42045e384c10d4e16dc2b988dd129e4ba2840c76f21022d243a38243248142063b78b990e86092c1238aaf210229ea9dcd5310a092d8e3e3830716c642d292fc2e5051d2e663b78a351472) (q (ReplayFast.packedGroup 6 0x13bc8cc8bc904d214ec29e85850dc211142b688db1a1a241c48786190e161c240e1822307d915b65e484450dc2466436486032b5a18042708243100a4eca1f6c49d107509a61f6809509de2f248cc8a1905b22fac15482e70ebe2de4370844516422fac3648a41148a180c3be82f50f422d2c49d81e11a1a241c4878a7d0c3209a438543ed812a13bc5e48a3f14860b645f582a905ce286418c875f2d1607142cf83ed224e1df42c743ed8982167c2c586c9127624d449e8d0d120e43a445c87f70c2e18642b5856d09da17ac2f683ed0d3e03ec25081b90e160474111927489df286416c809517d628fc52182a905ce0c643af874509de5a2c0e292692c962d2c2cb82f50b1f2de40ddc6c911ce126c48d8921113e23c43fb86170c321ea42f783ed044a06e40dd945089df025415482e70e8a4f748f88bbb0b2e12fc8208933117e4abc59041c3844609a40e181da85b30254173874505b249a415844eb8672072c13242d9812a2f242c284c109de1b1436882a9012a0b9c50c877106321d7c2da8a43147e0b64b4581c52bb2162c46c9105117623c447284ed09d6449c3d491cf022e0fa41f6877d06b64bcc24b84790672086405e934a85b3025450c877105b21b349638a7c85b31b4425886bb012a1c8c16a91990d8a090c50c860305b2236cad0955f1696059412e929915660ea437786a885b312c436882a914321d7c16c4585812a2de216ccd0d05b2185a277c75f14320b9c04a82a909de16145bc860111b223c42c7852d174918065e495a12abe34c45a5458f812a1d7c17382a90f421df4590458586325a2c0e28a43147e2de45e485a9098257642c588db11b2441468688bb11e2239427591270f52480c1f6877d25e629f4112914889df1d0c04a82e718ce1b6c37886f50b0a5a2c5f384ef1565161604a82e714321d149ee91f10b2e2de45f38711177513be04a82e70ef20aa450c9127127644dca858b2089af11342c7847489a71b1423a44a7a152431a158d26f16950aa61738095173e134cb458a190cbe2fac32b8be70de2194c1548bc916f2166caec910511ca1b4438e8497239d0aa604a8b7905ce0254269873f1432129c1ff865f17d6194c32b8be719da1bc488c82e7012a2e7cb4587430ad216a424b81f905aa319c12182b115661bbc062849320120aa2269c2e71432025432f8beb0cae2f9c37889a6894f195c32f8beb17ce1bc430043eb8b522da21b1c0c51b5902561738745012a165c1b183eb0b5647c4b4544a38c762d12223cb0301522c921f5c0950b6e02542df8b66874b195c31c4363812a0d8c04a859705ce16fc58080a925de2c8a1c4cb2b01522c1a1b1c5b70b7e2d3a184c27f01be09ea16dcb2701522c1216cc3e926410ab68829246849f2c6c0548b46838b14e4b4541018d9a425204ac2ad05b6134c16c894921d24b64260856b088e1d7c50c860305ce1ddc3e3894b1252040404a91a1117613bc0e2824f2d160d8c18486ff138e1fc425885951162128c8064363855a0b6c26982d9129243a48d08b0485b30b6417387770faa1bb495b92f715110b6616d82ad05b2134c1b192f707110d8e4a490e923422c9a0e2c4d305b6130415682d905ce1ddc50c875f06c626cc4d78b472cbe1b2436f865f0e42135c5c7894d1296252429e8d0d120e23c487493b30c324b642b583eb044a071404a81010b090d8e1738777094e134c16d84c1055a0b9c12787770f8e286430183190ebe25344a589491a1a241c45d892921d213bc96c856b2342025408086990d3e111c95b8b750cbe1c845c787090e16186429d80e7094a08a40e288b1106e1fc40ed82d712e10b6e16c82e7049e134cb458a1906c60e943d392b705b51e9e50c82e709a6093cb4582d906c60e943bb84a7acbe1f641de92b715590e965a38b3b0e4214c49ee8b3686c70b641d2836316750e961738777256e1f143d387d5153a253426982e7049e5a2c5cc9137215228644bc8245074a0ee4a8587a716ce2f0c86786f1094d1c4629884bf128d0e963d38b1085b70b9c12784d32d1628641d2894d05b20b9c12784d32d1628643af86ed120e343416d86c90cbe2e3c38582d70c320d6c16a897903aa559ca8b43a5929623c45568a9d0cbe41049ee8a9a87130b6457f436385b20b9c12784d32d161ddc50c873f27ba2c9c59b86eb2c8214c425f894712961c445a242db968e28bc518950917890ab650c82e709a62e5416c824f2d161f1c3018a2905b62d1c58d8a2f14624bdc4a6894903c243a453c86cd16ea1bac222955f055a243a16dc4d3145228641738b950b12093cb4587770f8e180c8b482db06c6266c0f08b0514aa4b0c22286cd129a42541c4436385b60b9c12784d32d1612c426082d90eee1f1c50c86030ebe4bdc4a6894b12923434478892921d20c241b186530cae0e9468684b11432180c3af92b7127e4a445b98aab2c0e29da1d2c6990d9a15cc0b29517127e29da1b1c4c106321e843d195cd0a7614f427083630d321b3430e8573007a076c0b28835106e545c447895b074a1ff479080e51f990b6e2c482e7049e134cb45916905b21ddc50c875f136a2bfc97b894d129634344788af90f4657341ad86cd05b6295a57cc2d905ce134c127968b1432194c32b893f168928a650c82e709a62e5416c824f2d162be45148b3b15fe4f74b4b8b36972b) (ReplayFast.packedGroup 6 0x184488e51cfa39e2bda885c6b50d5a1c8a625d1770b2a442a60bcc4b182e0654636526f88821fc2935ccd3194e09bc5ff525b8c1a184417d82ef042121162228844a4af1d2c3a187bca4a31c6c1ea524b8aee173a923c79f2141480ea5790ea991b323464051f1aa7a2f828e7cbe103b229f28b4c7590e860cf2413c6bd0d5a209a8b2c321195d457665a8cdd04de30328a4c23521dd44b6305860d010201fc34651218e0e337288ec23703e144661828769048e07648cd91790649442e35e86ad086e11ea873c00b29fd42fe3de8441237942d6085943aa15b0c0c1a850958916421621e84ba97132e245eb5081887e1fc2814c6b30d761c7a79bc0952c364b52745c5c50fcd2e26b458b889bab10f48b24d67ad162f5a698cf4d201a178480e4ced9e9a40542f4900c99975a2c4e74c9d8bce17948054c278eee16742c58763038a0ab49fc4b998f164f2a5cac6850d0e02225c7c78f0ac12e1603780730ab12da63c984cb13792d4e37590ac969f1e3433a864e965701bc039855c964b1bdc3c895ae964719dcadc4b078466083a4dec05500b214aa4ddc9bd137600d20ddc76d03752c0eaa586d70cea4efca6741bb8cea06ea580c3b525da41148624af989ea13e475b4a938696081a543c103254d28a602c948e943303bc079889893bf59d41e549c787760ef454349b3a252549c15749a7860e4cca4c0c6ef040242fa13dc9492086252c432894d109634343668247060a0e7c3b481d915c642d413d832506120cac30f842704564622153c6e9054d25e611e82fe92b70eb45a94947831e37ba49ec5af098a5a9412d838d12921a843ee49218862104a48dc3c322b9163e3c2858e91cb02543e786bd08a6571245fc7cf2b92161a45cc77f0fb9220e260924a908b16d42b7483b8c0658ca415c24b219e359c8144827816a11f2402c7370ae51fc6306860b0d1d1fae05c828e8f8744840de47a9875e4ff23d3c44d0b0d0f86328864b07c251d2153c3ab108a08046b382a68ee309041bd476f812a4efc107823306751d2611d81f08e23378c78e81951d15186674781951bd118061fc847c8b1f1b9c85f43fb813200d21b1d25b0add0b9e1008dd485531f3caca425196b226020ddc7910dee1f0c325409585ce09440dd853106c61dec3af80950f4224cc45f85b1223a24d487482a915fe5684582409594320b9c32f865306c6158c0dd84f3012a1cfc30086f30e9218621b1c3630b1e1cfc04a87110dee56bc1738251138a0e6c59383fb16091c460dd80950e8a2a4c17382512d1614c425f877b14321d7c5b986570f4224cc45f90e71609163e5b3836386c606ec3b784f30a52163a31ccdc3035a39ba2c7c1bb05ce09442988f4905ce09440dd853109e6025439f90670b1e031470291fd0272584230cc5cb0fc50d8e04a83630ebe28641738251037614c425f86030e7e4a5c2dd8b11251e2e4c59d43638ebe28641738251037614c425f877b012a1d1439f86192d160d8c9f28933152622fc2dd92af16210d8e2988bc506c6170c928461994320b9c12881bb0a621dec64e8bc5145e28c41cd85ee8bdb451c31e8be286c72f8c1b18b7483770b9c12886392d161c442c7809514320c643af85ed05ea2c1417a899513320e940dd8b112c4a2c6a2f6c2e704a218e4b45809514320c643af873f0c322bfc4cc8995172617b458d461994320b9c128858f0e22025439f87710f4e18642f747a78f4e0b9c12886392d161c442c7829b012a1d1c39f8b930fd60f0455185c72a460edc0628bc50b1637b23d3c0950e7e2e4c5ba477185ce1df41288639038a5a2c2c7809514321b2432f86e3184e4f9449d89070e160b5c59383c124ae296231cc7110b1e0a6c128809505ce28643b8876f0e8a1cfc2b385c50fd61f8c92987e70d561aec34483a90bde18e432f82f5168a25041008a571f0a3cdc10a471185ce094415485848c77378474481951e3518e6364860315fe2c142b68a931621186637985672be25a2c5c9861905ea26644ca8b11074a2c1230cd1a3164e2cecaec844511b622ac080928525f6295a300c251012a0b9c93e85ee8b0b161458745ef96360bd45a345ed83762c122c7c251012a0b9c39f906715120bd493e8a8c8b0b0bd459b456d8f960fb229ec6f3223106ee2d485390cbe06ea277c6d92bcd1266262816d0ae5070e0e1857287db16d40b684452102221c46d833789324b92128cb0905522cbc1838337152e0eac173877d0496094404a8a190ebe1cfc5ab86ef018a2e145cb86f724a64f2c2cb85c516fe2dec998958884a32d5c12882a9165e025450c87450e7e0fb493b8a9687db2e1c4ed89df074a592c5bf43a58b520e92128cb8705522cbc04a82e714321d1439f859707da2dfc2e38b5716f61dec29a8c9d173618f458483a9078609441838883152d0fb62cb8b8705522cbc4ed89df14320cdc54b8b57074b0ec40b68445036a0fb444388db0749126639d857287db06e406286ef088a0ec412587cb0c0642a445590810202433c15792850d92087424c82e2866f0cdc04a41b582da11140da882721d2410c1d2c5730e7643121b1c77b08061b9c1d242618726098216cc13306c50aa693e80948387237c41581b6812b02540e18b9e84d30314ad685b525a50406301810083870aa404a82e71432180c18c875f05b22fac5218a3f0d92)))) (q (q (ReplayFast.packedGroup 6 0x16fc4dc4c07a92a121c8b140a38146034216fc2a105bd300e383842b23f1300606d9490891b1e1c8c5448989123fc42438fec891312342448fea88631d2c3ab84310a4d2fee5e58c9e97f300141f48bf58d7a1ab423c44318862505a5f9c6bd0d5a11f25e5c0dd01ae3044a138bef17962fcca6593ee979703746088bcb284e2ffc60580d717de0ae45fd8c07180618dc5fc8053216a2fd25fcc0050c1618340228a0b0c2a2fe25fac0dd18222fd460880dd1796035c5f79427183606446004c1b857a4752608c0d7268230a249ec783060e24f2603c60d0c1e4de2602c2bd01912ffe21f912097974fc49a08c1a95db202440a90e7015d269620e912291a710848914543857a506a031c123102a519a002cd0b29f6342c6958543000a018c697822125aa3312031cd0b179611bc03148538c16184466c931910a5018e00288d304422bb42a18d0b1796118464f89a5198617a403149a5a5aa150a031c06300be0864305861125aa30cc5fd8853179a07c418c826717fd234e576800500c6017c10c85431a162f2c2308c9f0c161844a0e8c45134a2f340f8831904ce234c6058bffa6a6519a5f8c0eb26d52bb60028543283e269696a8852800b34cc6858bcb08c242746858bcb08c2327c5768bcb1a1611849788543134a43bc0028bb3193e054c1ad8bff180a2fc460687fd00d2202445a946f180e30f40bf8c74980f1184603817f18f9301e61f8c2d0956121c3838c1123da30d2602c46f1a152ffe5e58d0b08c24bc42a190ef1766327c0a9803b100220bc0de8c9e800b2ecc64f815306b6342c230804722ee01cc237942717e21ff40348809116a12946878c0528de31dc0579495000a307c27c90b518b12fc601d803d0072503c5f84bb3a5aa3302576c46f284d2696685860d0c82327c6858bcb08c2348c072815325e2345c02888d3181600e43fe880922ee020405794950116032c61248d39a1611bc5e545439a162f2c4698543134a11bc60549a59a162f2c46985430e961d0c3df8c9f08c211bc6038c0517fe1e7c2f48aec91a71afc30586ad0c1a184410c88d3045a089c1108ca7197a50f40f848d3843218343088cef043e084c66645438a86327c9f38d0b1796118497888d3193e037401c8d0b0c1625dca448d1691a7342c5e5846111a6150c64f80dd00724f9c97889a529123392469c543193e037401c874b0e861efc9f38d0b1796182c4698bb3188225dc6889369101630825d9c79f15db16545eb48d38a86327c055874b0e861efc9f38d0b1796118497889a511a61e7c6258bd691a7234c6884543993e4f9c6858bcb08c24bc4305941d18f24ef42a18ce911a625dc68848d3845a327c06e80391a1601449b4880b00721ff440a860b0c2245dc04380af0ea2002c133811d03e245922a1cc9f1a162f2c230941d18f24ef469085d501ba00e43a587430f7e4f9c97880470eae18342f48ce70f3e08b4671857721de343c028936900d2202c46985430a5e347c8bb8c1f00e6021c85a8aed0a4e4b9c5d945438a8613cc2e550ef934a342a671cc9f1a162f2c23080dd0c1a50e49e9808f0072521263ccc9f01ba00e49f38d0b17961184305897702fe50e404780af101631e49b48d110bd2343a63cd401045a338a610c0af292a023c61090ef18f1503e5fc941f17fd5006116822719ce507c65653fd8c16183432f86591419210602a8840a7f310a4252916b0a812f2e685860b0c1e51ec5e553a9883e2d825e5cd0b27522f2a9f8c0e301ba2ff262ec153028a31729f7c18d17e946a627c8332979717fc64f940f0d6a1ab45e54cc180a2013c6604c5798ae344a5e5d1a917ae1c745e58d46a7cf054c9ecc15119d14f5e5c1865717012b1e5eb968b158d2bb6306861104252bae697943f1a2d2b963068ae515da306432f8aeaa12709048494aed8c1a2bb457253d38c82343a68fc4e31a3e11bca4a8c04a243182c3069120a767107ca6153a9886e45da890c71b237934ae305860f28f5315e69584f918bd279e2c58b56934b1834320485b9a8e448469244f790b6269227ac9e7275213d427b8c56a753344427e8c5c87f7015408583faa7171d2c3ab805500b2149a979c43d15e12f2e305860d1795210608190dc8407051c1a5820306da210443e50ef80a64bca490c60d0c1e24821fdc6110c1e01041fd42b984620ae48774935926a1e829b5c2bd242100569c58637002a101a9a5c5f50ab14cce02782210ff94ca600680aca5df1d643a1833d1951496e13a931a8407087c1a582029837035c0718c1aa2931ad4356925b25de452438f52efa5de1ab43fa9115210308d484052ef8e961d0c96a92ef0f75306632b865517d1305660c818d031e3052990c6b50d7e014c02b82d2a5f71d2c3a187bb0f7a057c5ca50bf8e96182c3068743217e1eea97cc60d0c2208c41094c19989a068460c52f380861844307809f020a00d2977c60d0c2208d41094d079696341c57b42b185622e7a973d2ef1a1d323e9738c8ea5e34bc4216842b1a394bc69948d2ea5df348c31b8cc2a5cf320c31b8c9aa59b4b346a352d58c1a1844a0a52d389f2525a966cccf0c6e3462951d2a3185d4b1e6a38d0b0c2a32d2961cc47176231f2957cbb118dd480e35f875924054a9e5908ab307562d2a949cae32cae4f0a948c44124f94a3e1209080a4fb08fc3f852758c16) (ReplayFast.packedGroup 6 0x451c4f685b3131a007c51086551421007e00d89e30b66282a00cc13b003201d4064897d008601146e78d910646379a00dc9e30782006c51a8c1b13b9006e09d896f003601d403d85b312c612ec4f183c1008200dc023899308fe57c44aa89c5140a26c44fb83a5142d006e03d89e3132e01dc00d81370276007400f840f29ea27c24b1c99713c601dc00d813713da26244ce89f100f6007c20885b3027601e44b1896912ca264c201813312ce1a3475049f180f6007c2088a27003201d409d80c9138a27c406284030266368a505c0750082011c03d92bf2a1a1aac35c847f08fa17cc25d49ed8b6628ba209c045008e01e403d84130dae1a4431749cd8d8a11e24d6c6530e19267603d801f1312104403b801b0b8a152c9ff49898276007400f807b133a53d22d9c5b3146a25f403c807713c60dec4d6807900ee0dec4e68988935b010c020801b003226b41e78185078205ea4c4c07900ee0dec03d85611f4e0d844c481c51f9d278e25c8a40939b282c4f142a784960a9a4c6c9cd1319275e3b492da891312246fa8df7090a37ca4e6c65f0cae28724ced2530b8a103a492c44521725762319cf5d0c6635b225cc043008a27344be84b9008601144928a5b1c65249603a8925027601e44ce82ff13da265c3c18b5313ae26c252dc99d097227b4022831f13c60f244cb83b91ed126764ce84b9008a3d724cec925145e25644f644b9924a28bc4f684b912b30b544ce44b98972010c0228f59124a28bc25c8a5b12b2104c50b86c90086011c59189171346185472083231f852c8e4f689450fae265a52dc4b903b2264c50b44b9808228d425c8d6d2ade2564319c2751f1512e64928a2f13da12e450b93ad0772265a25cc075124a04ec03c82ff145e27b402280470dae49cc319862f12fa1d7c32984b9132d267616b956f12b124964ce892500822c8c52d826f1aed296e492899d14b62c8e02080452385282e0218045063a0c7c71949e3808601147af83231c7526760218045133a25f44e6c095067241444cb8375136202a451a499d93da24944ce839f13620ef412286ed008601040c2817913ee16dc3ed894d2152433c4e2499d93da249412286ff14162c8c4ce8a17139a278c5134b53860a4cf24f1ca350eee25f4376899713c60ee418195289647282c4be892503b2296e0228f64941727b449282450dda272c4cb93df136124960208045124a25624f6c13b12dd275e020804504ae50224e7c6f1164527363678045008e296a4e5c095194926fe181898a935b010c02085910315264e3b68a3a8b671b44035413b932644bc4fb89dd0982264c6058959256e25f42d98a1703b21dac1df813b008601140238399249e05944cb8301234a0eec71784e71ecd16ce4ee8993256e25f43b585b302760114023876d0c6219d451389ad13ee13049278997060216dc95c49ada25e264e4d88993132d26a64a6890709b1264e60589ad12b227744df87670c06264c09d878300860114123897d073e07645b189a909be38b24dfc99d0b6526de04a9248935b302c4ac899302761b7cb28897c935325644be94f72cae40fa4d1c6df0e152686364870a882701140238412933b011c50b86c3145d264e71585b38b660104022925f12b116ce51a899d12fa277409d80770082011403c89a313621f4412e8993129626841bd89e313521bd4177926b18ce16ca4d4c07900f6265c09d8a2f2762285c3058c110daa1be4363844d0b65264e47889dd146a268c4d8899d12fa04ec3bb8763008a011c9278747132e278cb5f87a50ca6071431895851325268e1be8c1a93432d4c4e2499f8f062d8a4cec13b256e26c405489969327285c32f8a2e931f01348f9498d8cb2282a4c5c60322e524462628911250d261e0d481a11ce5260e6e381a51b2d220677883231e1d13a675e93111cd104ee09d906b1481104e3b69270827726dc4ce89b702761bec03b801b003201ec2098881135a264c09b817b2be215744f684e91306359a274c1330086011c2d2852f18b6385474c84e92659220620986fb003600640bd95f1137e01ec03b86fb003600640bd95f10aba104c03a8041008e260c6658987110215dca228472930f16940218047244d104e37d80770036006403d89a1131205ec1d695f10aba272c4c38983139d04ee4db8413134204ec4e7807700f615844c483ad130e475c4e5498780ee006c09b898913ae14d409983c31d2104ee4c480770036547c09d89cb0266260c9f189cc8827104c51a49838b864782209c41300ee01ecb45951f0aba260c17a8986930701dc00d813b0086011c4c189a30a6204cc70a8e9909ce165475549878086011c4c1898b0a623ba47fa8e4b09ce3fdc2c8816d1319104e03b801f00f617542b08413185a13cc207899f05ea261c4d4922d131d26a629c8c32933f01ec00f84f3081e14e44cf83c3228e26a4619c403200130b661691d7134530b629c86fb05ea262caf891dd131926fe4c582f51345104e4c9807700ea006c00f807900f60f0c83391470f2641b45108413027627b429789bf08063dec74e834f1fb530862c58942983f100c8574c1b932e0bd44d84a3b8daa57724f1c99712fa0d8451a49b780f201dc95b837b077e0f3a4cec99d13c628ec17a89b68b6727142d989f69823011402386d52bba18bc3b6869098170b94ab749b98b7a)) (q (ReplayFast.packedGroup 6 0x186e3658e2a869b1e2c94b4347944a0d1c5198a150eda0d3451f906b0f16270c4b6886925621ee43de897b0ca60d6c4ca83b70c3521a6296854b13b627bc3c284030b7642bc4629137130226521a6ca33144a0d1c50a877f0dca21a44f7834d13b612fc296899507db16f409990f707d923ae07782fe869b28945198347142a21a44f786e50efe0d3447587c0869b21a44f78653132a1b941f6894d226e0d32475c35b06ea25ec4ca8303077604cc8be83ec90d31db42a5878f25921ef44bd835b132a21a44a592b3138521a6181803d00762194194876b13b5187608395408c370c0c94e45fd86b61f0227dc3b918150fb62de9062869b4fdc4e14347944a28cc2fe899507da41ac51f9585145a1954364861b11da23ac495877f21be23d443489451a1a1b943e38605068e1f741a6897b25923a844f7434d87fe00f401d87690606243419484fb06b627bc2a58508868f00f401d834d075e0d1c4d792b712f61da419445fd87da5614516906b147e1dfc364861b11da251437285970fba0eec4ca43ed92da0fb451686c90c3623b4475950313290fb6258896d1d3227d41f685fd147e1dfc2cb92ed129a270c68689f50f9200f401f84450ba60404964895712f60be43b487250ca618722fec5c5138627bc3c28e9d21e90fb64b68e9913ea1f2430285fd147e4afca7889c3078228b44d786c907d917f64b6803d11f627bc2a592c912f61da44ca88ef145a12c42fe48fb91f625b2750c40313853a6674c8a3f27ba27bc47dc3bd138623ec74ec20113293a6601e85c329e2276c51689950ece23ba745c37906ee33a42ff4e2f86ea0f5230dc03d007e195430d461f807a00fc3b4861e9c5b0cac8bc827e9c5700e401e967e9c2b50c419188391bef20644ce4df5863e4e4a6f9c215042e021c01984108033006497d4841803221026eac0191ba9379e00c9202972b00645ca48e580322392514c0191451098600c82609b9f006491c472780321c9a0f0c01903c1364600c90029a570064b344d2380325a32345c0190d15348600c92ca9a3f00648d945838032160a687c0192b39342e00c953e99df00648234ce9803241a22c0c0190b01339e00c9508896f006425b4ce580324d9a671c01921c1333600c94ee99970064a5a4cc58032457a431c01910c532fe00c923a873700641cd464580321912653c01920c1329600c9022993300649f54c7980324c8a63bc019236131d600c91e498cf00648134c598032454a625c0192321310600c8c98987f00648ac4c3d8032438a619c01921b930b600c9086984f006483b4035803200d2044c0190111306e0a491a8982327ec4f989c911fe28aa605c20111f509be6bb826f1ec926c6b5f89b1126530163e6962291f7163c47d8bac9803180c3b4830318f51d4e3ab874d0ea61d148464b7d803210f489f4b69a39606b40cd8e76934f0eb44d34b638baa309a4efc0eb13bd2d4e2d2932c932f01444cb48838f92220a59ac3b7259d18ae31593be95db03745764b2380a24eca101c21f0405296e1868f3690570ec441541b5876206d2128c5d504a10e26b45838890b353ec42c4a418096300251ec39f22310f8635c83e091ff1b9c47f4a3b8b624a1a4e5c39f139526760a1899c946b0c3409d4a2f81d63012513c7931d15288604a9278943b025492e4a17812a4eba1a0c09506810cf604a833c8ee702543b94a118b8e2da2505c15d02be1f02502c79120611aa63e486a890df025443749f7876256224f8c6d516f90f3636883cc93db1e1c89c49e3812a54822bfc7690afd27761de968e93971da4a0c49c58f9256c24d8c765278d26963b093b4866b00fc19a499d81f204724cbc0e51349264e4c98f291ea206cc6e5499393263f9c0cd8e0c9327067c0ce8df0931b3acc70481951e9926264fd858b13c1217e27380f902864e3216fc21d10be0b7a4bec05900aa132c3c785268f4b054c0a887a492df066c0cb8da88c57006437a90710f1a19dc084941121220254315433f812a0cfa4b4c50f2505259e04a90a292cb056409b813d0a3a4e5a00dc6d1139e458430686b721964fec00d9079211e238a4b1c01920c9081e8d680cf019612ec05086f52965081600c911a802f013c00b8204838307044538657040d2566211803f01ca05443fe495582be04a404a938508721574a3b87af29ba0f7c04e485982be10e42b085590f6a1ebc3db948b013a4e1426694dc8c5f00e42dcc8010b67202ca4a44b9810201fc348441381ba51ba19dc5b90e410846181836113ad04ee04a833a80f700f49864079829e039451e4077812a0c441a04075838a359c2978b3480d70a3c14a81cb03e5011e00c808922be08fc3dd4045803203cc830915f0f75010e37c954b28225512020c6cf0cf6533a01bc01900aa32fa00fd28523a6557a00ec02d089e5a4c42c847c80371b4437884af0cf21c7200cc019012a28ec00d8a2f0da2272c4d8806b132e28d417a89dc803704ec4b78959142e1bfc03c807b00361a4c09d896f0dc612e45208019003a01e44e589b1041e265c12583ab2b02461c513401b9c5600664f1813b0036010401b801f003225ba01bc045008e18c4a82862e8033010400e80790276278c00d9147042200dc00c404193c6006c8a385b3003a011c03c807b0d1a1a44209950d0d56503201bcfe9054a3e1200fc9e30036) (q (ReplayFast.packedGroup 6 0x3cf637d92009e6b1c1c7e94f2d8a164dfa56fcb1309362c1218bcadf062e1f6a771cf631f9618547e04e65833a063c771491d923a29d270fd47926b2470a6d1c0511b4538467328e11028e387a775c5c702f53ad635596c69c1700b4ab54dab9c1606646d54e6d832e3ac272fce5f031a064c75a4e5f9cbe06647754e23834a39b270ec7071c39365621991cc959f3cd47118f2d1cda418479e4ab5959e04cc55a44e99b2a13a28d8d1b104c9134e35984d29867045461950ab8c1e42aa440c17d1101387670e818d03263a9a6ccc04d1b313966072842b16c1387677181991cb1376601f80e5237d36860718dd889d313a46d08daf035a394a6e0cdc11bb122064408e1c9cab39540c98e82a3bb06340cb81991db1384e0a58e129b83039c6e05163847e458a8e9c033081d472e053803495bf2b7c0fa91c38c221d728dfc42316c1459618f91649de705d401a4d99809e012c6cc4e2180ae08c4044488191020c7c1908ef29c3b388470f831d1c393e6e7678f0d031a3a127b3c5e10bd23e6a5b4cb691be23ca40ca8e96950b2a147b351bb81c20354700511b8076508a76bc22d2235396e72d81971dad46ce01591b1805e05ea89bd06721653c0607291369ccb05340a581431cc93be677c8f00a353517c0bd4d839b0651647004ff180a63fc2857c819101a52526cacda1215e066c0cb8d9486d70d2c1b55011a35240442108ffca35310ac20e9006802b108400a51a59d8e372c0d08e769bb706540cc8ddaa32338040ca8ea89c2705440a28e12a317014c0748088a26f035c7004e639fca179c7ef4e31a26e38a26ecd32b1c6237626dccdb91cc606bc78551878bce3e628becddd1e1a06547425179922e1c228bbc6cb12b90c4618783111996342c1f35173869651428afcee522be3d0a8b2c14d271e0dba166c25f23760b326e0c0d91b81458e3488b250111457e0c68ea8a2b3088c3a84d81883e36026d1c04b1b45454e07c81349837013460d513f9d7206547075139833a065475a4e17833a065470b51379c3206546c9433f8c221ab43ac94d1067d234e02888d280c7052c0315121858a4efa88dc42d2855256640a8958a233146c09f5111942e04da091c14d2722048a827c6d715a71db48274acd959a2b4a87bc4f913d11b0636086af08f10fae2cf83ea865f0254197875ca1eb013c0258db69e333dcc10e8f869df308841168ef89e033c0410f8f18a1df072484d50e7863e0e82871c6c70afa47623a9c5170ea543860ad8a28a1bf08b4ae050dd8512538a86ac231041d432625f83ed8f020fb285cc53514752d8e2608b629bd73c8c6f581951d211f6626087d8a16b1e5429350af9cae3af40ca8db09b4336840d381910346365a6d0c4e9031e06346d049879306261c0c681931b51260e8578987130542be6d78e53035e3b0a44ac0cd09ca002c0098894a12708941148f5c8c673acc2738e9a84df18cc8e1826e9fd7162c7f54c0398064b02846d5811689125610085bb08061252843c6e72789025e0298097187a0f9c01a507781de25e2836cc3d21a924f60b6893ca0d3094c4d9c60b0dae1b1a24ac0c50dde44a44d988710d4e12526eac0531ba90a1e14381cb03dd419601d9424a0c3050ca2b505780b210d48494015907a228400a505183920aec02b8627212230f4b5150478df2552a4c3c18f130d40c604192a0a04f1dac84450238a5e43242d1905695ab12fc3c492a894d718143c2852f097e100c63d88c1215d299e0e8821294c3294c0998a6094cb1f4c52f8ad514cd297e532859d0b46297a532ca6b0b322992585c7830efe1e0458550038bd23b9257dc30515f53fc607580889f573c6c7d785e91f553fb631393c895f70c0c57d4feb8b3e05b4af692dc9fd30ffc878448d860612327edc1f727920ddc3e04f7ba0ae4dc256fc1cd03e923a612388e895b3091c1c64ad58b5e2982566cad50b3a168c5664ad595aa16bc5674ad395be2b642cc8ad295d31d9c3b58ae89ed303144564f67a6fa403a3e1c7c306dd2c561da8b1491e7275c479903e9eb309d430a8a749e6f020404382fe9ddf3b3c77287071ddd2c5658a83ad16812a162f085df20150eae5428b41162a0eac5534a85950a2a2c1dc8afa950b0ecc1d78a849e1f19549494b598bce44c22fec6530bf92cc62d58b3084a32d641284bbf805a00cc13244f7810e020c2ac425189ee09445df42c3858646b43634ef18b564dc2755c30f03e13a861ba83ce9af70c1c4ad816d1af53a7610086e9076e092c18391bf12613a6606880cf005601fc1074e2b8b8a44426bdc25b10d923961148b6088a3114447249b18cbe26c26bcc23b04820cfa511d5af1445262e182898a9adf04ec187820e99e303e4a1440df8072037c8914c0b8bca054c28f4c038d3e1a74b2c4895912a51c23edc60b0eda1d723ecc8b90b3a490a399c59d11721f643ed88dd0e6528b636b94ce944b08ac6014a1582be51ca3eec58b25b115ae3c188b911ba16743e3858b098215ac34f86a30fba27be83f894893b71e3433a89c38eda1eea4c0c35b0ebe1eea45cc59d129e1f644a787830b3a440458246e58dca22e24bdc15528a108be11795a8928b0b5caa7492b81e625d490c84ba921b02f4ab9924c91f7112c1f348f5807200fc6bd8d6f0f3e35e2477c6d50fa21b1c86a826319e200d2434c3c12309) (ReplayFast.packedGroup 6 0xb2e35586b3059539567a78f0b0e0e3cfa70ecebb1d8a1c1c75f4e1181ca035c6ff4ddb846e07da516c1e91459372601d91889b434e9c3874a4d8d921b2c53a41f79d5607da523c2871d8e39dc0d28f508f6308e4830449d81da4842143c49d031a064c75b4047808e0a1c3d8852902be5aa40bf94651b421ec4143815f0a52536437f804724a63cacb54817f28ca3bba3d8c047050e51943d88a4702fa3682523c0470f620a1ca328a4d148e36e60bf84d0949b1ec402391e70d7647a495f878b050e057c92986ff079206240828129149a02542a985fb0f7646f4a5b8eb50c4e42da6d1c17d23491ec602391e70d6a1e2c14387cd07aa38bc3da861c8bef00c41fe4287a50617dc3d882870302011c6d0ca4709a12b3e22090ba8f63011c92985f7050e3d8c5238acf0f62011c2fd85288f6317dc02392530f16471c7b187b1159f11940d78db9124f06740cc8dac8f63011c2fd85f723d20a1c07786ff09ee02f417f42878bee0a1c9a082d183024692143c927008e17dc3d882d124a61bfc7b19341210a368c6cd8f2b08ca17546d581af050e2b3c115803f1b4206ba493c0470bee1ec492986ff0bf64dec78791e128351ec62fb804724a61bfc3cc878b238e3d8c6d187b1087a03c425d84650baa0d1c6cd83d5124e36ac0d78acf045636860718da116c136e60d78287203a401475b885f1c9d1ec602385f70f16471c6ed42d185a203c42fd45f78bee1ec26d5cdab1b9106be73b8f51035e372a523d1e523be42ca161c2c319ad270e72f8e748bef011c8f386bb257e1e2c37f85f7148e0f041e48185031616542c984f720ba382c8f989c32811291e37f804723ce17dc21c83d502c215642ca818a938755449a689c28bef1ae43558eb508f217dc5234d9b9b3636e26edc3d50f6e3c3a6cdcddb1b363a0a6d0c14b028a3862567c42708423fba4c1c14b02a238ea268c983130e127673081991dd9113e72a8e8c808f1344023817d09a2011c0bf815f089e1574a6c849c889f1344023817f020a057c094844f142a1564440c43d08e5113e3c585c30bea154c239844f2386241450e817a8c3329d432a8a7680ef1864790404791024d0437f804700ee220470e909f28ee3cac6d0914680ef134444081811102011c26886ff159e170c7088b2b1c3a427c79891f305fe0f3c901839520c210e4a9d91b3258a07c403b4f3189a22b3c2fa93051e1d384605e88809b4302f48f983d4959f011c2944881808e1ec60c584a98b2a14a224ec43908e5083e89f8f5283eb3a140cb8f8c808f134498287cd0f16083c2ea85c30bea17c42a985551b4202649a08f3d1c1605eca34802f01ee044c0888da30fb655440238e11142e470c05d95630f6231840fa8219095212748088f0116c112762548e111b463cc47148881159e047440c9123093a2b12023c0230f6e1ed40234f3d9b424d04268930507822da2787d075227e45f43838a809b43305c1074d87a3fa2da260bc5f103152a8616291fc841f083c37f8a47a0ba4212470c0d701ba3552143cdf9032a3a6a107c6ff041e1edc27b905d050e41ac6c34287841e13443e686ff088215644ea8aa10f6e0a1c3f085cb07aa15f4142458d8af654d2143c7b7079d083e2688aa10302305c1e087e10752417427b906b1542506c26893050dfe172c2b1857b26ea05cc8f984f720d6083c7b18da3042a470c82e8b850f161f3483a8da107aa1ed41ba8963062e0a1c21c9191095240342f38e490296291c0de882d11c216348e6821d236d305e8358aa1283613449828b6895f702f483b4a478bce2d8472c841d148e3e42550c4d10b9615dc0c54495876e1252023d35d008e216a540d1911e85134626885f1150255c4a3291a4953f3c6c73b834b1e052a2ea3284e8950313442f8818694db451c79e4a618e0e3fca268c6ff20ba4214294906b09a2506c94191a494a711342e544d18b96164c2684a4d8a52057caa08559012a11043dd44d1a07a11ccae784d1087249b2523ca4715f6293416b8a80948f291c16b8aa115162a047878a9e948f29845298a47120229b260acc15182d48e636c8294a46305140a88e889b833ae474287071d5136866d08dc0a44f1eec083809ca4070f441e780ef1989458e0779162a3e70f0c17f49f7898a27da8f2c2bd2165011e07780469ddf41d4777818d22be3e6c3838eb8a3b347647638e7703463ca28ecd1d91db6065c73051d9832248c22afc07300de157a724ce391ca21c1c724501f831e37c2806d00d1f421c1c80f51cd9f4238e42738f8ea34b46948e68db5032a39828e6c18f031a36b289cc0eb008d41d683a8f0c9ce3164c8ec4dc59ce206b46e242878daa18b490e828708e136ae89c8daa939b1acc4e651c3a9f646fa227c473005a113ca4f4bf5a37e060c5fa51bf8d5a1af423a4eab867a3aac19c4c338eb21d5c61951a999960cf273ace751e9e06947624da3809a368a70ec0871c39427e040807d0ab93cae22086911c3b020c2ae443b9cbe387472a43df88720f7ca6e420fa46a10ecac0840f0066083a766cf2b0ea1395672a8199031a3b32830c16106f53f4e11f8ff09f97054484f42978462299a146c6ad0d7e0a5a142c285051a1b1a7e0c6b12501384e355964c926b1d9463d89349c23384c7084f6388661052796cf2d08753186a3091a88143032c01580a118c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36606c82de80d71b640354f9f82c215627a5c1d90d9a09fa56fcadf1635307e3c28c1e96ab0c1c1a843b38a5e2d521c2c3b31e9e0e12798d05f110d3c963b686812431308e2628c22961b1e045864a198f1226fa44cca1911323c8e25882fe9ddb52dc3e04b0d8f062c32773c3610606537a2c2cbb90b0a2dea76cc15927312c363bb8b0c9d8f2adc0548af489e313c45ce492d8f960c143b5892c9d8302a452a42db85b62dda49ac305126939ce33a8e7321e13ade3a787bc9d631bd4177946a9d2b12fc9b04e73a46e413a397c78d0eda1cba736c6b108e939a606d95469cbb1e24183892893b72f4c4ed8bce8d631ac435c871c9cb7025419e874f0f75394e383900695331d143a687ba8f672a643d98f2696bb069475e81b11ca52d365a6853916b92c1e58384fe9c2f087c1148f7081ab238406a8dca8b1b3bb45cd420b841614e489d411382261632105c20b17392d565aa85351699382e04291cc9a1f02948d84b29965a14d459441a39a1e3b0479181a31cdd374e5108e0b235119fe6e9867e9c0f400c7634343a0d2094c1a14dd3950a374a33fca851e9119f611d81f6871f19fc33e80888397072c88e4115a72a0e3c13181150069380e8d687190e2a52b254cc7b31ce518e654c86389bdf0af41e34db39c06063c7734d898042009405e826526c9251e6c48191128d362676c819b1b651ece6c491dd1cba067c72b47ad8f661eb43ae4dd39ea217747a1411d829e04720d2c1a5035639a26e2cec71b96069c7944d8f959614bc5684d898322063474a4d0f9ba6396a5b8cfe7032e3ada5b6ce171b1d16062c08b6d197e09425b6c5810ba22db41cc818703125194a0d84d096db16042e8915316da3f447a5901302a62dc40be94651b123ac406e81bd105a2024a4a80b11c0e09c47cf819717e23f8a5d7c25722812dc67a58baf077e3f8c5b88e6c975f062ca0d90fb175d33966f78e95032a3c9a5d5c0dd037a20b440492de96db160465f85d122a62ea45ec8b6d077e2dc458983bb21f92db68a98b8717b22ea43c08bbd02ca397cb4192ec8b0317442c0915329da2db22c0d1530b022db659f8ba917b22ef449e8b128b03454c2c08b6d02ca480a2c0c5d122a60e242c0837502e6343c67245818ba2160412a8bab03c642da5d5c0bd2c6e51340c54b6da2a617447f7964b0e8a1d3429087b906f23cc2598cb31175616ec5b6486f8cbe21ba6d3cda71b8a3c925a0c30106792c5658a932f1681480e5388b3f048e2cfc5ec8bd516261b7c49751f395ba29c41cf8b3ea3d3139c72551cd80fa12ea8e5c2891bb535866dd80d51ac1471e11693689ce73b0c0d18e729aa7037406b8d529aa3037406b8d50a38b0ecc86249a993524dc28e1cb0b0fa946f63c683e0a36f0eec58d51a78c061d9c5a94ed7812602444874d719ae235641a58d689533065c0cd8da4952b055476b4a91952214e42978a9895232a5429a8a90a2ab09741df9154a3230ed41dd8afea3130bd458c40f5817203d2158c2b117d9454e2e885d6a2a30ed41de8a8c9e1f1d843d14ced9a7634cc2f28c9e98471b7c611857293171f2c4c5491f8dbe247a2f1c5e319d9175e2eb8f0ea27f1d143a687b8a2732e543dc50db896a12bc044501d839608dca68501584aa00d2787cf4d202a177c80e4c9d9fc2179479445e3993a3d242f18f428baf175c78750d1888a4714a8e4f0f9ea2179480c45db8d0a3c3a2ebc5d70bb63d22798c6851e613fce7f98b3e9853327c69d8c690bce065469294cb185106b66e381ad1ce50c4604a84cb0621427e35886b90e45425600283e9196a333c61892c7114d3fce7f98bd8a10b00141f480bd17e541162d583b52089300e2ce858b180541169e19045260d300e2608c02840f03b41034e939d463ae431b8e809bdb46cc705810b2395369e6d38197032a37b26d3ce930336369a81ec441087a1c92440c4391101404600284270836345a7fdc7770eca53f41b092129fe702a45894fef9ace2e1a7c8c7650ec62b2a7bcc5931a293d3e89e94a49e7f05ec26842f198c21342175c2eb05e2022279ec4570e453cc6368867b172a12d405d844a91ab162c46a4f2b89824544aec4f0f8cf652e45ca4eed8b162f12762d2cd1419398636493d49bbf469c15a444b889611ea6dfc05322710b0616090b28897112cac84d31857e0adc32845d99a6217647a185db201d17662ec85e71ea12ebe6ef8e611d62065470342a3835236fa14fcf79053e0a8c6eb431186222eba75fc16d0fb1228645084069c471bfc9b648d58b3623520d7c1af124f249c8684e1d8dfe42526dec4cb207910ee21d844f1386387472a87071c45007605a801c92ab53ec4aa40e1883a03826cfcd9f1b791f662c587d8930f05944c3493d875e24f275dc5b52d0d3a361d696c8928b1b2c4a2462b80ae18aa0dac5b50369301e0a19152945b112cb2146838d0628b20f3c1ed03cd28163778a0485bf013c16f4045887a0112354c6ef0d51070611081c081c303846034a2581ce2892687c0951a1d218e3e8886299c71b146714e83968a19545a14e759e063a040ca8dd69cc306640ce8da687d7580c2d583ea9cbf397c54b4b898dfe4dda4c4c98914110e265eb8389171129867fd8a611f1d397e552858b153929ce22087ab0ab92996807936f1f45297e5328a5f14e51aae86990db1345) (ReplayFast.packedGroup 6 0x2ff40de8831116612ac6564069800a00fc0348b61116a12ac64849598032182c3068b8c85730ae467c492189c234ca218c4e118350fce5668a5f073e0fca15cc0050c1634fc6048f5919610a0698c8bf8819b08947e540198572182c30884310eb2006409d93190d7e42fc8a0927480330ae43a5874308621eec5ff800507d22fd415c8ca90e961d0c21887bb17fe006400283e9237e00141f486bd0d5a11e4024828080330ae43a5874308621eec5ff82a105721d2c3a184310f762ffc85f86ad019a00141f486bd280a11e400c939b02b602d40c08c3288630ae4066874b0e8605843db823d0862507c49080f325aa0114514800507d2182c30692c71d8924861508431019a1edc47ed41f0306225614684f488630dd435680cd057208f40b0800507d21af42189405237e10f46ea8037806e1d261e48b6888630ae411e80cd02c200141f486bd0d7e1d6435694050e9210c421e846928c2517c1e490390b2658ba218c0cd057208f400283e90d7a1ab4a0287b70e961ad45fc871d03020bfc83383c9264210c47bc900304a217246a14749857232a405e828c89eb00143058cfd1a8e30347ac8cb48863033415c823d02c21d2c3a185530be236fc01b84d0882733f4623832319690ae61ea8375019a00141f482b9237e10f45f980f1082648cc4b14413819a1edc15c86ad0d6a1c7c00283e9237e2fcc21e9377019a1edc96a8cd90c1a183c2ea854b242e2ecc8088c9f0826311a15cc3d50d7e1ab415c8469052a03343db8430857300141f48759057213d45fa833c89eb0ae45fc80cd0f6e13d405e854689eb00141f4875917ea0d0215cc2b907a90a060c08280857300141f48bf5179a03343db885b22162fe43058595016a02ec0c084f506ee400c15c8a0e89eb2e149418c328863151c1494413800a00fc5e5814b16c10b8e0a58151186d0a060028c9f1a4a32d46238c7d19e608944ac828085271afc3568293000a0fa430590688573001447e8cb4854300141f491be819b033492b4205983a0ae46604149843e087466940cd819a05745fb82e303120b8c06682a101e244ac0ae81490e961d0c3dc8b3319da09041029057006e4e2c4f2898918ad0b8e06682a1030605743a587430f72104c1718205020603b460a441380aa22521fdc37523e50b8e10280ed18cd0a8600283e90d7a1ab423c80cd000a0fa40c191be81cf34dc2f28d2e819b0a846768c3501ce05240c5860b0e961d0c3dc8bff0c220fec21880cd12420b8c842874885c70fec35f87590d5a0d0414891f302f2379c2e584f513c90a861508c9e819b30e406680f918a50a86305874b0e861ee430680e71666482437f8bff179630d40c090a5000a00fc35f86ad0c220a543a48cdd19fa0de496a8ccf1946453c02784311242104c8fc82e305360a84138849d17dd30d60c380e708d20612467d4a904a1039e00283e9237e039c00283e90d7a1ab40c0847881cf05243cc86b50d7e1d640738375079243ac84e950d1876233c1d582e523e5275628d813c8a8f00141f486ad0c2208e4a6840e781ce442c68e87990e961d0c3dc909d0482275489692ab25aa309c5e68bb3186a151a073cbcb1922039c64341498292495a5fbc3752afd05260a4874b0e861ee4599860b0c1a12c4904489580a63052209cd11000905263a587430f7a22540a4817f0bfd052662e88950baa0dd4a0f8d1d0c1a18448518bfb029250546618bf717fa104c1e48c4f032e06346394c4f989e086c6284bf7800a00fc3fe8b6110123244636948717ed317644a81830bfd2ff6640821b1905104e002803f037a2d844168ca310122ff42098c6e9763322c0a98cf6912b175444a85ff03022ec2066c799000a33dc0668c3897631e642ea8005258634ca467c00519ee30e45d88c708a8f42943cc8005007e448c5b088cf192634142a34c35800a328c66a92af1869052662e8148989b31349ec8c92983b01440258c1c9a3b001421184251a3943f62708546a14b50bca1a4895800a34cc2128799000a34cc6928c47112a3032682c00507d24a8a644cb7f16ae2e5c47f8b7a98771e640028d0518762ec46394c4d82aa054c6444149992605246264cc3809e01346284cad9986086c6564ca384460874651508b97ae5a2c9eb50838a5216024f4c63713d1280621694d293ff2f5c4ff8657140141a6963915d14e90b2635a86ad05921c7a3f8c07300e21fc282fc4410a4d0b2694787228243048416450138de6404a7f0c6f30da249640514fdf9fbe17a47f04fc98e264c5279ec2fb21b53c660a381511ced385e1748fc8969b1b4479e86c6871f0bf435d86b3187e0e3c38e84372c9113c62788b2e87670ecc5a64dc58f9e420a0cdce171e3106466e2819b032236d2827c5cf1b7a1742051c0a30d8d381e7038ee89f130214043837a986330c47c450138e4a4e0c3914d1188361094688468f8e4a1bc43474fc984260b4a7c6c6f30b9d3cd6845841098633cd47e442df885245b416f48d38442234a572cd2918622b92155c8e101aa358a152c6ed05550a7e14f8f8d1ee20a946ee4f098f1e14842934dcd8d66373263cc75b0a4d148e291805918f123d62ee8f08868f23d41a34e25829a05447125007885212948b582dea00715442a780889fc708cc85246fd8c7e1bf27e8ca9715120bd454645ef8bde2e6a16fc4290a89)) (q (ReplayFast.packedGroup 6 0x233e0028e70917f001491348b5800a4e62450c00521c52256002906c859b0014166485b800a414230ec0050c39214e00288ee908b00144b24471800a11c2420c0052d45081e0028206904f001460242a9800a0aa2053c005014d0b1e00282c68fe30014a5547e3800a287204dc00501350ad600282b48f4700149ae409d800a02723aec00529151d6600288e28eaf00149cb474b800a4b8222fc00508bd1d0e00293648ddb001466b4107800a041a363c005212d1afe0028f408d7b001436346b5800a1d72359c24b23b51ab682992408d13031412589a68c2b012485e93f68c2343ec6c3460f908a4b645ab460d840239d2305c6d127f516be35986bb0e39157e09f813d005201f4065454797ca100c5dc451f8782451c37d825d1c2e43321cec5ef17d10ae615c839c89eb1cec07344a3860e1252218d0fb16d1104e2518be687bf195458b438996da36321c2d0b306d700140758dde867f0cfc6f2819d0332369219fcead1e890cd6302865912690cce8d291e523b10a8eac38be881ab1ecc06a8b5d23ba395a0d9c7770f4506ae0cf8b5c834f0a8c0d381ab033e06cc6d741a78546251c76181a71b8d0a8e199833505463af219ac193033a36c2199c9471e4d0b8e5f68f17173d0ae63a38eb683230ea40c842a18b5e308a149c5a323a10a463768384851b162c79541a5ac7a278a06ac193034902ae05580d485030c1c6a04069828e01a2109c5a5251508160aa8e2483af1d141ef41cb8506072a0a4c7891221039e3c293b880d3087c1b540498b762b5200cc4e1181500160348019000a0fa4305860d0c22039c038805700b21fc40248c8f19362834646908503e1012607380190fe201bc0388073040a01a400283e90c161ab43068611029227fc02485e5210a53442b080190fe2016402b80050c16183465793270c2a2832024c0e7040a0064146804909e6157a0a4c01901ce1fc402a805318ca0654612404980321fc402c901100aa2fec02b804900d2001401f8c5f1992344c69b814504420f5c31b88a10fe5039e1028069003200141f4860b0d5a184407381d7237e10f48428af104262cf42b08c2f029253440b084e719360cfc64689fd1591084e034800507d2209c07391bf087a075c10280190c161834109908b0ac2056c6148c32842700640028b3d0ac205240ad8c4518ca066442f8d3f1a5a345a0ebc069192a2f2c0738205003200141f4852909162cf427981d7011210f48df41d7800a01a40a48d37084e00fc30686110282057c0b0815b188633ac62f80f9045a263c1a582131991052600c926e81cf01a410280190c1a182c0738ced2115039e0a48069040a001401f860b0d5a183469b8c9b1a5e2f2c073842509c2054c5c089d11a2a42149ce81d706660cd427989371a2d075e30586110432075c0f88cb2829301a41028019000a0fa4305860d0c1e1a248df84af17fe4a3c840841119da31340a48bd72d162e0c5a88d1907ae0cd42018bcb0a3e324a102c0190e961d5c14082a1040a17d44de8b2a840b1754258828d00d200643f8805900ae015400283e90e961ad41028bf310a60a4445a93fd09c24c9c5114291a0222fec002803f1a5e31942188d16851b4e2c00c87f100b2015c02a80690c1a34dc6648d1318ae27a2140c28105420a4c14682910d5a1ad438f82c9087a30fc0af92ef25f20b8a148c0690d7a1ab4306860f1e6a17d43a58069003200141f487570522139c623815f29b214ac413884085030a04150c06905410a4e03485ff096200141468921052300644c4428d9a7601a60348595003201bc039856100d24e2c00c87f100b2015c02a860d1a6631a496690f71a3108169c580190fe2016402a860b0c1a27ac5078a1f18322baa034c7590e861d5c102874b052205fc45f81830526165400c806925e62ffc00c874b0d6a1f8c1c48bff283e0a3446782b88713504c2098bd685230e2414884f50a8e13d4002803f193e311c6a38c0d1796052c2138895195249d418c826726a64ccc96a8cce8a8f4bbc44a42e3800a00fc64f8d47199e42545e582e3084e20d499944f597fe2fe2209cd43193e177c699438988d2165410282910c16184498c838908261ad4356871c8827182c30893190712182c308931910b50e263ac834100324a445ff8c9708262b1a140c0190c1618342a38688840b0a4c03482050502060c0bf8bff112a32a493a8a1705ca47546334281840a0a4c977916900d22ffc23484f4840b0a4c0348bff11fa1d2c14986b507921f94034859508d2492c0c24069800a0fa42ca82931bce0a045fa806925de45a435f406980321ad43ac860b0c1a4a44344927d213a1bfca959149086a49d4102813b23e601a2140cde7052616541c488fd0d6a1ab438e860b0c220a0442dcd47003200141f487590c161834963834108262b821c4c0190e96182c30692910d1242741e4863d071101a66458bcb00d11afe00c86b50d5a256227ad43709e90b26079843d198905260a48cb9045232f2149c3d50522060c164941f0525151e947925085230f5416486bf0a8e1ab435f829109ea1ab435a871f13ca11a442d49e580322fa43ac83410c1618345f1841314de351a2a3d03b0a8d0b2600c860d0c161a2416486b50d5a494439140699a3a2ec40344989916a34a24acc71d15c922d600c860b0c1a2e2c4ac406980d2) (q (ReplayFast.packedGroup 6 0xf7c04d83c305aa0ea422f856715122c44587824b02da16c42628b0509b7433c22288d7109d117e1e4809b07862a241ac83df08be2c7417c8a5516222c24589859f02da1d8c0e2858b09822bac96c8ab711b2237c45d913d09da4b9408b8b4088bf0bec17e82f908be104452a8b1116262adc5758b0887bf026c1e483c305aa0ea458d84db1512092c1ef8b1102da2c147438b0887bf1b8c3c58b05018a433c42a87f92286248c2a68b1315be16a424886990e1a194c3dd8a050eda0f7c58c454d9202170c3ba44db9636026c1e483c305aa0ea426d8a89163a2c1412590cf109e43a482183371622170c92987751632011c56786590a9a587c8a7860c866f05b42da8445066d136e7f7809b07860b541d484db0d361a5434c8a89160a2b7c2d480c5219e402424844db85aa2c6c5448b0515be092c37190cf21ae1c3a04dc3c101362bfa208cdcf0f16136a142c0470ee9026e04d83c107520f0c208828520622d1c52b86cb151a09144628b3f1e6e42cc40e9499164d231654682d521662c9c46287751203152c02348c5818a170c2e28b3b027a2cdc354813318250a16208809b0f160d641e483c307820bdc17988c5188216543ba87bd0f82312c3f0876d194e10fc4e0828529ea194412a93bf216d231617982f7118a400c3e08b4712ea2cbc59f867f0b8e2a345939049167523163c582d5168e011c3de87c10eda194c5978b37167e084c4628907151a2d0c37189a08823026c3c5835907920f0c17c82fd05f6373c22f841109b702549588eab0f76057c5ca445f988216544f48c4a88230be41ac809b1b9e47241e083c3079225045a2906f05f60bf43e684db0f821a1422f8a8712023c248d58909082124064b08a7f157e2af455d8201026614bc73f445f85fa026c1ac83c90f822e543c587bd2326026c1e487c10ca60f041e1835912822d141d4812b05aa117c18189011519117e53f92bd1571099687d813f030a061c017802904ca117a26dd0032506258453f8abf157a292c55d82010dd2091410984db16a1258652b8a8d16862cdc10081d9026639e24a0c2fb05fa1bcc33b9549139e528427f84332006474a33cc7910de61f34ac0865107c219e42078909977e251a3bac5950bf10b667818f83032606747658a5f1bad0a1617b86f724a61f3483d85c50b2a423c91b8285108213ba0f3c2311599026e1e0809b0f222d143c987df0eea0f241e183a903ce0be417e8a5716922a3459b824504021ba40998b5110a245ec9818ac3034a27920f3c3c101361e445a2906f07860ea40f382d88c1b270c52f8daa85b30b545a48a8d168e183432c80bf1211079e04d879307860f041d48a8721f6250204dc35907920f0c1e082d50752079c04d82d924a62d145a48a8d168e2c9c062955c91c719fc7f742d983ce1f841d483c107860f241ac809b150e25045a38a8d0f9a0b5487d914f2be240c459388e305b2031436b8b451d0624224a0c185017a03bc5a38a8d16923cdc8188a5722c638844a0908c81372a1c889809b0ace1654275d0fb030d026e5a4896905f21bcc54387cd167e1b444b088e3030a061c04d846908be3eac275836115852586b12931685b343ec8d9851b29e9079e1e08b4907820f0c1e48961168a0ea416c81e697035a2c5c341e7a4a61bdc8598a8d168e2e0459d81e715860d8431d4b81abe2170c0238b37167e04cc8da41e78dee2e0417b82f303ce35bc19c86512b02049c6134b81968e494c16a8f3714ae1b2c1228b81166e04cc59380c518261aa25c0cb470b8a2c9c59f881d09362a0216cc3c1078625845a290b3151a0b645c091a485b3589459b82d9164d2e0617c86f724a61f348d98d0f160e560433987170ee622824b0c3c3078225845464985878642ca4b0c63520de0f0c859860c86b30f0c1e0805500a6015c5928359168a2584306898486b30f241e183a913360c1c592805700a628ac4b9878704021ba41258b5110a2213c8bd904306b2431468181a11b6d2db68c688b496bb2cec534839f15ad2d461e783d5075244ca5a6c757027d2cf624888ab27112cce02392b096571e3c15446758eda1e3c33a90f10a161ee24edc6050c06276a578c16d098216dc12d482b8776453495940a3a4b2028a264c5b5088a1bbc06292fd04960ec40b6882b036a221c444902d01c642a4455882909920abc75d9285036e087420e8145131d2bae1238305073e3faa47fc777260e4c7489347858c0a1e1474a93f68ef3196447f43358ef20cd2572c49b11a92b860998eaf21f604e47a48ee9031e381256ac8c10a092b369df8d6e8ff71b843fd4ac992964bda563c0950f1e0dd495587bb0aa22e5212cc2592029115623184550d7915262a4854d187d29be0c78e0c94bf0f3c5f883d494474a0c4f2c9e5148d1ece85e8c1e83573f9c79481991d2d03563d981ab01a928765888bc705ea2cea507ca9b15122a348138a82941b05c477949ff8efa4c0a4fec8450f7927a677683d493cb48440d749e3877633924e8c3bd1ed126f6085914f241a43624d3d4cb229e06ba4c4c6750f1a1ee224ec49d035d25961e4903892b32bb44654005800a37124a3c0051f9124d60028b4c924300147f040a3800a028a488c0051db123f60028d888f5b00143d648ef800a380a197c005065d12ce00284b2850b001414248e3800a37b2161c0050585) (ReplayFast.packedGroup 6 0xb9417b83c10b9e27921a3ca810bd257ca058c3c10b9d017e9ca910704ae42dc0f180bd09ae05fc094944d010a11cc5d7881c803302dc0158257272a135c36c84a70d7e441c892927b216e07240f181bf006608dc1cd80bd04ce17542ca9563214604a40ae944d2a8202140a0847309620064ac7868d0f3246f431a84f3068e2eac02f8f151e2236ec6b08f1309c2109487e808d07ea232a02fc05f0162370c7378eff292a0d2c10f95b3101502c62a2806700c210940588efd1cd6202c1a595b280bf23444658843101202c4b00805f1b6e2a4c6cb43478f3205042ea8d631b3235ac6ba821f068e06546aa43479ab2355c6a5803f01ae56ea00cc0850032103c94f94f8803305046cc85d504ce19341a383c10eea174c27984eb1ac600640de882f22ce14f427d8d8b0a3235ca29ecd711b0a35fca278d6889f713ec2168d8089f715042708d7c8033354c06b8d511a9a353c1eb801889d702ac0588809105a06f477c8ecc895b46ec3a844a784ae42dc05b81e3006602f436c86b9094e165425644a7816e00ac883912524f6095c85b81e3039a00cc1cd80bd094e11fc9a695510782095c2e789650f82238a253d1070736135c38a83c10b9e382c09b81ae816f441c05e86d909ae095c99d8ce3094e02dca7582f702ea00d41fc847909d61d1483d8a2c89d70fe436c892b08f102de88384d705ca53ac05e82572676129c44a81850252382c23f83f9006a42cc05b44d7862a05c490344a799c6215c05e85951d6a06241fc8a0c89231c6c2ff4411973e1b945cb42658f0e09921e6cba5079a104425886d10aaa124426b80bb0bb512461e684110d0e124405d8c40892310442a586530962182c608448980aa46921e6c4110cf616541e644778b2a312a228c4891c8613947ff441189621654368871d0dea14f430585ff0a9610444f98973148a272451584fb133510466a484b10b2a17fc2aa8553187d0cce6d48d5b1d3e0384753432789c61502153c5c50ee9099637482012b05079e6eb834b1b59026e275809b03ce0c1c1e182a704ca0d345cc854d27ba1bdc45d426589d60a9c4c281e701360d641e483c305aa0ea4193826524a653c48f386b90db60ccc46289871b3e10445418aad073e011c524854f0aa23162208c45112262dcc4438201094d0cce3e085210ca625d42c3867f02ca2a948ad8bd284cb13ac3c582a707920f0c1e087cd0fc2171c1998a8716da231409f813d0eda1f04018802f010a020c2078b0708ee0be41324333854e171c27581e701360f241e183a906661f044ba841109222ea2208c78b0b8e1ef43af876d08221f044ba83070f960b543c48491170e2a944ed84bf0496433c3fc873c89231a542f1441196ae2dac5af8b6f0c062d4a199c2a70b8e165c19384eb03ce026c3e5835907860b541d48047066605942088491122611444428b5716d62d7c461821289232a6c54b8aa5155a1e2410984bf1b9e23046008aa888a3092cabe891288232b14541868915a10c9e153898509d61e2c1ac83c907861f3404a92b10c1a1044b0f84d10fc20c9c2bc845088231f34275878b2562025430683c307920a9c4c28359035e1f842e3857d064f417427b878b0f9a02543dd84410ab2057c19c8841082240c2153c4eb0136079c183835907920f0c1e082d507520a9c248860f04964b9444388852152433c4618b6b16ae0c9c296854b14762d7a193c78b0f7a16543af832721122d7a307c09b092205b41d483c107860f241ac81e709d60a9c54b8aa5151e557c46f913d1d1a292417b82f318824ac42ca8327141d12461e1849115390c9e2a5832689230ea41e083c307920d6404d81e709d60a9c24885951779124604d824b07520f041e183c906b2079c27582a70f160c1c3e582d5177a42cc5b380c5219e21444279043218a05940c38a87130e165c2e28ba32d621e249988729182624a2193c5c50bf10a9e153860f153a1e2c3e58bc516fe0c9c5d180470f124cc410992b10f7a230456b876d18022f02193c6e304961e2c16a8b67064e031486785a9093621543fc91431246124434c870d0ca61eec3e080950a9e154462c8b5c8c1f175416a816d0b3e1a7c72f8937152e183c5568a490982236c46c82f705e6250c48388c30d361a849448a9b20062a3c3e0849b13591a7e2cf816d060e092c9728887111242a446e90cf13ce183a153c5d5060e0b5417c94f10b2e0a9c4b0824b25ca221c85490cf13ce0c1c972888911ba221c854816d22624b6434f90c703f208048b08b9692c3397c5248937848e250c2608a96854f2a7417c82fd05f610445ae94f10baa0b5415383270b962d9480194a089d70ea41e083c30136079c275893712833f44557493785aa2424183824b25ca221c85490cf16ee0bd45ab4909943a2dfa3abc25b118114061a9879d0a0113ae1e181e70eae13ac2e38fef078214a42c2820b15c1235e09989fe918b4a0ca23961e89d726143ab8593293613ac7f7852904160cfa3abc09b03ce0c1c1e185c324a61d5c9ee965511772edc5f18aad092a2dd23abc5c30eea4f7402346958aee0cca275ca87293613aa33cc5b113ed18363ab90b088bf063c76a43df9716083a0f3c09b07920f0c1e083a907be117cb1282f905aa2a2452a8b0f049642cc58280c5219e213c82193c3156e164c0f386d10cf224dc8e08b1888bf)))) (q (q (ReplayFast.packedGroup 6 0x1a244e4469580b201542e294c88d1b0b5c03c468980a6016491580ab00aa2a040ca84871d45004640f883d002204d2343c05900aa1d3c63c463f880628aa307c3b5230518363798b2500a601c417783c32401182e3d6877088bb1b8422e45f38b3645c22edc4cb0f9e1e3c3ed45878daa2b4a2bec1892702062a2bcd6091fad15562df85b5179115363bb93e10c5101d603a8b288a7b178447a4519812a332c35a45138db2095435e44fd968e2bcc1cf8a7889f71dacae144eb8b7e1bac0628b3c89c34dd4b1b8437017a4db440e89f100d512ae18387831601129688a967d235a4552207c6fb07864cfa1a1c15101c62392190cf1b1da2064c7d94239845208b4385421ba2a24a9a10ccfdf1e5107c6794901f1db507be3068513250504762e38046816f17fc2fd86c728ed02ae6f48dcb00b237ec02a8dad004a01c40a280ab016e37440f78e4704ce184c08e8d5511c207c46fc83d7102201646fd8df90836099c02a8dad028a001c3a841f180b237ec02b8dd7000e189c707822108421d420a5c17f1c11047605580b71ba201c401280bd03dd02de02a8dad028a01646fd80571bae00f410d80b71bf204740a58d930472206423289971c01052e02a8dad02fa129208ec0571bae02ac02a8dad1aaa09d470a92331b2502de02b8dd7043601546d6814500b237ec003841b016e355447082750ea102de05b814b1b2502de02b8dd7043600f402a8dad028a01646fd82391032265c05b8e00815701646fd80551b5a08646c980ab11c2047478040b788d202da08ec46508d237e405bc85f1c1102ae18c80551b5a08646c9899d1032227440688150076051402c8dfb00ae375c013800711a6383c1908dd106861ff49a68df907ae4b4402b8dd7043a01e40558de100b237ec012807103e24c641338d55016e0474a7087b71c090d0e02c8dfb004e106c1a14321863201546d682191b26267440c88390076051402c8dfb00ae375c003821b24b6265c8918d551c02106c2328df884330c640558de100ae375c1988dd10432052c6aa827526a2496a10cc8e1029705f424440ab80ae01546d681e70642103c055814b1b2502ae02a8dad015605f42528dca8157355401c832100b237ec01380ab0956108420d8e0f1bf24d34a3d8dd10c260862255c40f00ae01540f38dd7043e36b40a3800728a1103e255840f1b2512ae18c9232894b06346da432180aa36b402c8dfb00de01cc27984f909fa3814706934b0641103e18f8de8864301546d680591bf613e470284f300ae079c6eb821f028e01bc039832110fa15743cc836c86874d346fc432180b237ec700805700aa079c4a98dad1bae087c0a389971b95086602b8dd7043601546d6814703ce08646c992330632229c41a887906d10866190814b9042301a08ec219023a08746f08079087e03cc01b411d883e372c0a580ab0072001c10f91230ffa2064404834309ca37e42078dd106424d1c08e440f8476189c9a6803326be1d421a1c0070156372c0a5803915da1ff2191c21f0696263a11cc3231339055621481550ffd07d602791fe8387259c0c2419b8c7e4dca081c78f0f7a40ac2844093812a08e4509876d06f502461478e131f820d0a03ccf0d02063e6c8be84fb1d0a06647d194cb1f32138404f840f009a07d40e18cdf19b601e47d0918716c213ac0de85191ada20b4418880911664b7c05784a509561b2c04980912b3e1b84a97407982063e6c03c81811ad901e60818e851f3645f40cc8fa302fe38e407c81f51f1615dc0cd84fb29963e64270809f081e065c0c6804d0386337c66d80791f4a1c9428c8b611002448c26e880b1032267418c83231eba08e429e91b303de099c3a8453d8b122a8c3808703015e3b5c46d894d25b23bc41e08bc880f3040c7428f9b22fa06647d1817f1c7203e47c5819b29963e6429e85451f3a40d403c831906463d749a68033298d15160b085f10f6e539229ec19b020645f47cd8e8503323e8ca658f99013e103c0e180f926b6205441681bd0baa17a47ce81610f6e3654aff8f93271a3e3a28cc22704423d748908f7089d7040c9a0917c8337040c7cd84fb09d63e1c0818f9b22fa13ec74281991f46532c7cc84e1013e103c029804d03864d048c38d6d1f4205fc2bb8e391ba63e2c6788819101a4d8c8918f5d03365044133943289f700ec01c8e3902fa35b2275c1031d0a06647d1917d1f36027c20781c329963e64270804d03ea2d84550819a89c310a420e84231f3a3e4c7c784ad8a1648da081c1031f4606740c98ddd1d9e129e085920d14bd040e081920d07a9110e88d85391f950fd62f9810f886e081a081c10b1d9e063c6ee81031c72043c08680f7005200c41fa8f9d19c2032c040807d01da3e642f48429027a13cc28e944b17423e8481a859507fa1f6c7f743f592d20fd2207c0d301950fd60ad8fa30326453c76741c3828a052c7428a871c7102de8dd94331b0502c618f821f2235017e00c80b724f60e6c05880b70056095c9ca84d70db2129c35f80bd0736006402f927b220e0fd40c5845b08ae110c89290b70392103c1e09107017a062c2c4812b075205941f584ad170e2ef426081c316d6031427082e5154d1386356856e895b511c542440f817a135c906826721ea38a46b18f331e063d0c78d8423043e053425643f5873602dc00c910724f6) (ReplayFast.packedGroup 6 0x118ca3e8643039e53e435e456d919a0c9a25dc23f097513d621e935688cf050c01d804d083e4b4a1b5d1d508ce0daa252ca8709d1125671e8fb688931b7c39643a5892a04cc2dd840309e90e2e6ae8d55032a358a192c3b1088a16d40b6856d0e6e1cac39887390e6905be364886e823705bc2ca811b0962184c2b185ff2aa60e2c6a4946306490e2e2ca84b10bfe5a6c2a485d282df2de45cf811b0716158c1f591a1147e05bc46d438b8b162f620b7c6d10f922f645bc844502de017c53e8101094a2aca0b7ca4302de2d2c77d83a5156505be57b816f16950c9625883cd0d1e0e9a08dc3250236017c5a543498f922492192ca7d0d9a0c943018beb1566091416b8b21076e1aa45bc432582362d2c57b8beb16f22e7c26086030f922c8419289b117d90c965cf834917ce017c53e838b2bb20c921c5c6f90dc2111446d8d0d11562b8c32995b907fe0e2c2da848e8717126c192c32517b10d2659083030982184c57486030f92460432a883311da2b8c02f8a7c864b16541df83d1079e0ba417683790d120bc208dc11b15ed09fe3e484450ff5046e5f5827f06fa184c5cf8ae91a0e29f418282472c62046a0b7caeb14f9046e12381d90d920c14476884710c2187c57183090656290c3308663023605ba13fcbeb1df6180c3648ab30ada2de20b7c247073e0c140ec86cd09821da4400880b02de0e2c13f8849108e21944c5905b064a4f0c3cd83491b910e2e1c580ae82df091c1cf830503b21b343b489cb1c5a05bc057438b873e023c224838a893316c424c438b8982091c18289cb0716221c4448d0d11ba40fc273857087672a4406283b284c7098c0ba855a912b596c1da8f4e8eff126c3bf85a7222d1e8ea9d87a3030d21f6365845c90d30d6c5b14857a166069a42aca870309214eab68188820f041c3d1818490a3416445c44e18dfe138203ac5d500e9213e083812890874b5c1e2853c858703b416148399c0204e48fe915e8e77586439d83b52529208636c840e83c30f5404d83ce8033078400c40238b8a1e4c01148118b8a494a2eec5e90bba395228cc2fd0e190086010851889c3008427040198042006223bc02108ed017e010805e8ff300845634259804209622a4c0210a910b2601082c8871f00841c747e780423cf23edc02121051f160109002822b008408a47ad80424eda188c02106211dc601091388b0300842c0475f8042436a175c02105d51cf60108e8a8e530084429472780422df2022c02100891c360108b9484c30084130470b80421c9a0f0c02103c11c0e0108d908e0300844f846bf804234aa35cc0211a451a2e010868a8d5b008469046a18042347a2c1c0210b050e6e010839a8d2b00846774689804233a2343c02119cd12de01084b68c9b008466646458042332a31fc021198918360108cbe8bf3008432245a38042329a29ec0211949147e0108c988977008448544a3804231da244c02118e90d660108c5885e3008462542a180423102055c021187d02260108c3c806b008401a407380420222038c02112c501b60108a5a80b33d9c7ca40579ece3e5a02aceaf1cee17a475440539e1614f478340259cc63ca2011c3c10fcd008601284a30042008c51883cd0a3d008e010805700a645540114021804a02ac3c084890dbe1f544a5917b0d12125c02a802705aa008202ac0571df645da010c057004227ec89789b5004a0ed40558781133604cc18396c106a5009e36f8da08043158c0558025004e008401189ab127a2642011c057091200940298055077e168c4f189908043015c03680250fa6008c010805300aa45542e98f3e804f01640558025004e0a8202cc4451391009e0b2802680af02ac0128689092e27244b987c5077a2eb44a690a9115612ec518805726024a144ae89fb02f223e202bc4bb146201cc34480ab139200941de8bad129a22ac8548489092e016402b8071136a092c9809285018a433c4ae89fb09260b5405e963705e20a3c709864d06b24d522d1c06d004a1f4c89785d289771a2425884a2891301b424444a3941201b401287d3170a02ac2d185d1094502ae4f9806d80aa01b402981ae80db1a2403680730bf212ec2fc86d1004e00943e985cf02f2272428f868900a625f405580c512e61fd43db92508bf3009c0b28689092e008c01085f50b821a1c0bd924f0d41147e4cd89b5015228e2251c05900aa406457c9004891326e4012435980b2015c95d42f18c7e2722012c60d004a2912037cb9917d100961788025069a21a4038806f00e601b4630802780a61222012c2f120d601c43c587cd00da008c2ca8359004a4fd41e086bb07a20f3c81c82ff0eb60274ab140258d2a2c94037806d00460084012802700e201cc63085c30bf224044da8a1f13d626444dd84a312d50d662ca805500a6439426884e906b21ab2178c68909622c94036802300420094029805500e201cc34882f101361ae417f851f23c2170c0bd84e88d73026c2ca806f004e01c403980bd03160f3c1bd862306620ff427742f18d12165403786b90bf20bc450894d885e301b403887e900de014c02a807305e11ae62ca85c30d5b1f34344806f00da01c403983d10fc20f041e18c6111fa0622350c9e1139227ec00f89728c1b1834522469f813652c2306c05301561a24036807309762724062860d12e50c8e0a383228d13)) (q (ReplayFast.packedGroup 6 0x58147e78e3f09c63f542308fcd08de10bc1ee80df1a023c842ca8fef0b2606140c992372056516c03b83ef020e173c04f851510c63baa074c00d1f9e037c74780451c7e03e40a18d011742047c2148425085a107c33188131f9a3f0c7ec8fc708c6207c9c38c07039e3ddc1a78fbf058601da03dc00d1f9e037c74780451c7e03e40a1804d09e613e47e38117023e2064074944100f503a60748f20822f00347e780df1d1e13e47e384f3008a08ea074c0df1d1e01dc0c681971daa3efc08b91fc801b003479082030baa037c74780451c7e050c01d804d00ee06340cb8ed51f7e2fc403c80cd16c23c8406f8e8f031a3b540eb8fcd03323f5c20e84231f8e12b47e140cd843a088c7bb91211ec90036066800d01be0c6a066c0df1d1e3b540c68f20801b00340668fcd01be01dc06f8e8f008a38fc79080e5053603e40a1804d023e206440a819710ba20b47df81bd057a0b1403c8f77043a137424f82e0801b033406f8e8f008a3c8403b818d0332065c76a8fd71f7e09bc82e80e90a16062c7e3800d01be3a3c790818d1daa0c6e8fe8076801b01f45f880791e423f3406f8e8f008a38fc0a1803b009a0a6c08b8a25132e3f6440c88250a8a00344ce426f81be3a3c7908077031a47ac76a40cd887a075c76a80df1d1e340406641d7a99601a208bd1e5058a0c6c03c40cd8342033207dd4cb08d901ee91b8fc280d3037c03b404581be3a3c790846d008a3f3c06f8e8f1e420514026810502fe3f542f2817d1aee00e406e819700ee3efca658bf11f9a01e421483431f4e4e147b2826f22b1011679080df1d1e11b408b8fc30872116c02285f51f9a3c8410185f102be037c7478145009a34040be8105120a35dc2be80390632075c4aa855d1f4e03ec3cc807b14e6187c9dd8fd920e210ac7bb87ff10fe01a203dc43902be157404a80df1d1e340445f832f268a3d947e3841d00f5075e22d810501be14342e087e3232a01da08bcf2101be3a3c2b6845b008a17d47e685f1084600fc79082030baa037c7478145009a34046bb81890afa041404a819700ee3efc5f8807906863e9c19680b7270a3f64137822b0ea1011606f8e8f1e42121408b8b871ace057c22d80df1d1e3c840a2804d1a0201147e680e503ae1d143a685070ab2285420c843308823f0c7e38fd90f7600fc1eb845f1eca089c91183f083af045c5c38d671a02075c7d3875d0f5e02720ebcf21008a3f3408b8b871ace057c06f8e8f028a01340eb85710f56020421c84331fb23f0c7e3822d007e121c03b91eb0311075e0228fcd022e2e1c6b3815f01be3a3c7908145009a34040eb8559142a10cc2208fc31f8e3f6445f803f045a0254243857c83af3c840228fcd01ca045c5c38d6702be116c06f8e8f028a0134680850b0a9e06347e38ed5083a05f46bb857d0072025447288bf03ae3e2a022c117170e359cb45815f08b6037c7478f21028a340421e85590ae2141c2bc8fa70a82057c18c8095065e011403c909301c61f0a08bc15f08b63c8468084a71faa179c7e6843d0ab215c42b08507022e15e63ae809c822f057c79084a71faa179c7e6843d0ae215842bc8d77031215f4a658095008a045a2bcc0df1d1e3c842b6c17d08d91506aa0810508d9129e79080df1d1e12160bf846d831a3b5222fc75d2709116e06f8e8f1e4206647eb43f584063c820c9c15301ca4fe4b45900681bf3c8406f8fd72c12064c2538ed487df1e3c71f8fcf2c0a138c7ea83ef12ee1904815925487df3f5c7e3848508c23f3218dc21d1eed08ee91b96048467211404a87470e7e5124119920d13aa182c017947e81bf037c87d80df28ca3c8476a818f2c5a37a207dcfa7044a0fba06fcf21040613cc287851b1f9e3f1c0a98051083e2a1c71f803b04763e9c07d8d7701be0d0c2b68f8b06363f521f7c68f1ec90c6e71f8fcf083e340418d960508c211b422d8fcd01c237a415a90b28637054c4ac854081bf3f3c20f80511e4234048d785e51faa037c1b58de908c252547e196051016226c1f740df9e423f3c2f28fd5235e3e9c71f81531a0201e408b822901be0fd4a6588192c0a4d2476a40fb950e143c7e7851b1f8e3c8410180fb0bca4d047ea8de90302117a07dce3f1f9e107c790815309e615b47ea80fb08de581207dcba101f6060476a423b8476483c76a423ba2962a1c90781848407037406b91451aed045e6f48f211f4e063c03b85791daa042ca298fcf1e4201e401c822901c644647e38b230b65003608b91751f4e0c6c747804d00763c840a88cff19f6065c03b81991f7e3f5c5f894cb00f23f3407182290d2e301c2798aa11eee1aa414d8a251fb25784220823b06da080c8c58879001a4d0c6bb46a9813e506c0648c1720b91a5e1a591211eed1a3e7d38d01043e08a41168f771f163f64a41885a819b081c6f4407b807a10e4790868f1a02013403d815f0aba1e640c68ed5020a25540948fa7063203320ebcfd300ed01ee71f84391e42051402681d50d1e340434b816128ee15747ec81d70f5e1ed403d94dd0d6a20640cb818d133a3efc76a8319072242aa34bce3f03aa3e9c8ba93631bed1a3e07280dd1f9a11946bb4663883e10947e383dd1f85121e072841d2a8e4d042438de88cc30dc434b813a87df0f5c20d83ee8c87510c3ac461f8f1a1e542ae4571971e15620e7c3dd270e) (q (ReplayFast.packedGroup 6 0xc1c58d445f8a5e2b9222dc6e90f0e54a222bc3150069069e0d3934110aa0352228d3410582384a1a1c52f02660d0a089caf515962b0c17a8ab6813b06240c581130139113e8ea85fe8867532c2ff42a58dea1c34175871e828f2f948c48b4480b301340a3917280af429c152405380a6015c2ef8058885f1ecc2c7441582b622d2204c4bf0ece079a1fac5a114d50eae1d5929287e70ddc1bc868887e32da41f7d1fd23b10f5e24d89a88773059435043ab83b21b343b48247073e0c1444388851a1a212c432903f23360c244eb832b084e08a46e4432f8f920cba10cc2191fee47a47fa40b791de475405b8298871f5a049e8820d1a150e262aa8b670b6e2de21bfc44f23fa366a1a7c9131116500a1a1cc5b16a50cf63bd833c86830a24475433d8eca0c1433c43338836228a0d8c24f17d5067e0cf8b711ea1067e0d8819f1ced075e0eb8948865f0c1c1d684c52cc612642629660865b1bec866432782be0d6218dc87906dd0c2e144823708b223ac3ac871908ca407215ac23d061611ac22c80bd056a0bfa185c4590c850b7e3c6864e8017002c9a742cf802a1fca166c5e90bc21c1c80b405780ae3c2a156c1250309097e0e281938b161d8c3bb859d032613045b18301055a0d6c19e88b72b35094e0548b16813b041404e41cb8f2a102c82f864e816f1bd412f4031816e00c411991f7059e08cc05b81cb1b9a0c34875803123ee1f447f782530cfd02de0e5903d00620c341198dcd21d61c9404a87d1059a0cf40b094e5016e35e495b91fd245e01ca166c15f29ca057c0bf855d0d8e17ea0e5c2cd024e0c2c166830d02760bf401892b7046602540e590eb242202ac16f430b85fa00c41668233061a1eb44b283c90b5e4a6422082df82fe17fc167c5e31fdd0b361868095067a0d044b2837303970e3c0e542c7824e01ca162c37306e201ca119c2c504661d7a162c373024e2882119c30d0cc107c632f8e60832306440f8415982b208ca10ec22b043a3e12161c4c10b3a162c1568933116e1d8c0e282f516c6449c0c984ed045a0c141859392852b1bfc705425f84be0b3416382ce84a715dc7c689348123094c14a86af012109c6543818a82bb0574abf426f9d663d344c6819717e23f92130c6d108721104736423b89e20ac2055c15f05f61c9c130823b001e14a405584410d621a7c2948fef0bb2057c28685070b9e463c3e794a302ee0084abf426182be060c055844108720bec39386d108fe1c7211dc54928ca08ec0bf85f109a108ee0af95530155089e04d90fe84333fdc271880682c71f1c3c189ef20c5050e29e87e282831e5c3f14115871609c403c41118e66252482188b911ba1cea081c4c51af503a632894750c9503962d590628063003c717401b801e1bcc3688723096a15a4342807107a9003e007809b2309003e17780e5018e0bec177800f0036050c08882fd01ca040c17c85d1019e03a408a8141166208643e0867b0a324dcc0b1813f00622e1ca3d845116d508669418f631b3a367c268838903020c7c55a83328283288c0a0420381f237d208ac2fd05de003c17d80e502061744067811128ca36e2074c6b7001e0bec072801b02220be417794b70ebe118422b84af01d22a643e08759082a056c47d8115079d03a6a5b8a0b01d1050e08882fb01ca050c093817f079e03a428c954d0b5e4a920a1c2fb01ca0be40a141e78f9639720a7c14f064d075e1da8af083a71d3442141cf8fa60fca0a4c7c9029104561c9811483271f24601408981121ca20a9c1e71bc105064f4867e82230bf417d80e50206003c0888141030e0bbc2e890fb13c905060af814082873aac33d8e5a82831b4417d80ab01d210e4aaa8b388223039417e82fb0206003c2c041038542165424887c081cb0bec17e810308ee0bf40388685020616bc35883790792039493d90390ab61d1c3a7875b02221dc48c781750069039608182fd00e20de41ba83c9001e0bbc17c80e502861a1435886b70da2506c0a087af0f6a10e445a8475030213a20a0c581028211bc8d78b87075612547dd40e586f20dd435b81290eba00a406480e48287062c17e80710d0a040c3588375001e0be43688479087200340a0d1f3264a19fa081c3790fcd03962c0817f1515003e17d810306f21d7c3c782fd05f61f1408183790ee21d1c17780712d3e003c342913f0792467417c87f91fb60f3427985af2072074c0a080e51c0e08648d78d07022e0dfc1dc8a8c81cb1e641d583fb1f723c747dd8f611eea3ef40a980e5007a089c02795c68283483c2938525081217e42e74103879e0bf417d87c50f821c340a094a105de1a1438b871b0e261fe41e684f30d6e1bfc3cc81430cfe465c2848103170e428c1e386ed03260e4c13083eb039e3cbc7a284e51c4d073e7088db305be39946ff4193a356251a0a1c2fd05f61f14290954d079a49a42e7413d97c2046c5e4411794aa2bfc1cf8ab6821b102429340fba16613a2074c5a30e4e1f0206fc31f1585033673d82751ab9027e9df82e5282101ee1de83b7163d01de7608a5680d304dc09e84cf021a209a022c0bd051e2434277843706b100361fa8069008a003406f8e8f1e4203ec8d74045801a3f3c04f8fc7008a38fc03d80e909c63f5406f8e8f1e42063476a8077032e3efc5f88079019a119c2ca81c4813f01ec022800d01d2) (ReplayFast.packedGroup 6 0x238a064c18f02e1022e04d83c706fa048c04f800d005203ac2a180c901160c8413a8d5f030a063454380cc8247479409141df88b208c483c875911d5048e15581db1e02116406b8c2b01a6027c0148225001a0c7404d83c901620efc0e891a5072606043ac846504de05f479b90311bf238c471084e702a6048a0e8c3bf08b22a1c2858393229e1d6481840b198560f1c15f82b30e85000641a8809063a09d400080ac8053027c00683c903a23d6c027802905de0af41608dd1032a0e8473d808502ae056c71983411ed600ec18f810b21f6067454a8f6d1ede147488c8d3121b242ea014c1db01360f1c01490b31ba2077c018800f058207447ad804f013e05440068a871c660c7c57a8341288e3dac5d281c500ce02c21a0c3411ba100a681883a11ba203ac5f880c91d9200a40c681371cf50e860ca8e7b229e0d060c78ec883a3076c15b90d5005e0d049ca8bf11ba20744818813703bd074615b90d506824e545f88dd103a200bc1188215001e32dc0ca819d1cf63db409f87530a3a446435a8ba70ee50d0615b814e85970b2c57a42c181ae0d042a18dd083b7076c16041df832a39ea0edc257216d06fe006803d063a08941d0888f10f620dc400836f03b6077c98d84190f3219940df86130d2613fc7c2436b801a3bd418e83a1111e20dc0ed931b037e13fc78143419dea03746b24321863a0e844478891106e203498d80ad1ad5076e18e822503b50b06172814f81360f1a04fc3c9013e35d478d83410582150c6f0818f1da24c141e48faf1e360f4c1608341013e35d45f88de10302035c7d885e5037a20bc8b3810b21f62a1c88c84f31c763ea420f814e813f0f2467a8f1b0136027c2ea8341058225a47d58faf0bca3ec41b58de1031e492c76842c19e363ecc190819d0581027e1e4809f06833a2478d863b031a2fc4768409f8792003478d80dd07a606f44168809068209d47af823704ce20c401c809b150e07dc1f88a21013e538c91e8f73005600bc5178de109a206747d944d1827e33d488c85170a3a3ea435a88d30c4a3ed21f8cdef292a37821e9c983150e48c21a0d339015a3b4404682c197e2378215cc237068109fe118810b0e9e074486a8a67223248fa0c8c78b251a06440ac83d307e106463c581590fca0b040c8417189de372a0acc1590f160f4489b8b6882b30ae43e6878b257e143c4fe876d02e257dc3f286db251a451c050800d02b22a3472f8aa915562a3c54e8aa50d92195424d827f22f1056695f87cd150e1e2c9469185228e0f3c0ac8379137a04dc01480d1053e2bec0c242b98f1605c4afb928d230a2ab45a38b75178a03142684171a57e05c4287878b0fca1aec8c29147137a12b415c41718f162b6c9468d86821b3a843c7839902ea49ec1e7817109460ddc29e8071021a00d21e9d3ed07a5096612c92388adf47f40d3456d950e38a22b0d371260e2fa22aacf1b1e922a547a9454f966e298c1cf8ad08a8b2d14577839f14ed15062e6825114c914f63e290608a0704cc3c496210a0514961058fee8a430b14a4043d78b4e0f5a28cc5c72c3e494c4de41ab856e426c9ca83c6833f067c0d5451582e254521fbc68107ee2b4a00ec64d0db202f400e88528a17061423481868a13172c34f85ce8a0f062c467818489df38142f48e0089c71e9472c44dd843e0e02242cd070152045a204c60308110fbe2a582a68707131c247427fa20a11142f9859b0ade1cdc1c1827e853313042cf8c20827329ec03dc29900f502fe1e4807880f704e4133807b00f212148f286ff04ce04e403d8079090a0f1c81880bf234a04dc18a90eb04862c7455783ef17d902fe37f8267027202fc03d8079090a0f1c818914f035e133e0bc9024817f04e403d8267017e01e4242c485079d016610f8058890b1bfc4bc80eb2cea34244c98b69012a211205fc139078e01ec13386cb0dfe01e481883c9090a183458e8a33146e2abc5f68bc7048a1e0c3eb85b70d5625347ab8027044242a40fc9335153e02fc49392311cb217542e74485950e453c0c3445d9e3a378c388818f229e3b4a03dc9c700f62ac21f7c82b16ed0b2e1cf8b4882732ddc55782d7059604e45eb86cb08ba245c4269301076e2c72165c09b00f20a6616b8aae846b12545c94121878a028205bc09b01430fbc09c91470f9a0bbc0508121046a02dc14c891b059600aca0a43ef82724a3424291df0b2a170c37d950d228e289c267839d008e10cc2c2890907de32245cb865917390fbe0a383ef1692488459343ef82da3b6c77483ad0a622c72050c1390df6451c0408087014229b211ac1390df654348a3872320261c9411a82ca8273289c267813907dd13461d8816d1be247f476d434f82da0d3a267ca27032112b69078d392419129e7a6921f1fc9127624a90f300460f04308930a890f121c5db449587821212248c49d148d121e58d8aad16ea0e945f14431963a2f9455783a516ed06462188190890b1d3caf2874f20721d3c24284870f160f3c1e88595047a124401890771131124611e90612cea3c8c8fb44878f261d3c1e0839702f2172c3f444858782498202dc6b500b648f43184477801e51aa1d2c2010dd20e9223ad6930d7103c6078843d00e1019e033831f22ca14fc031446d84ba4962235c40d2169119e0af87268097012c7344463888205840394461968e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e02c809f0002017484880570696063473a8bf11d95017602c804d002200f404f8f19000208dc006805d20623cdc17f8ff101a603cc0318203032a0e2c8d28a811c6200e404581bd0bce052a045cf19105e20c486f9491041e189c6fc406386964efc73a405d8022027c00082fd00ae0d2c9df80cf1ce9015e02c801101360ea416a8a5515122c840ca819925d2091402b4059802200f404f8f1900020f2401490b30002027c02c821f277e3c0a02ccd6300720aac02c8f431b960234026800100ba3d4c031841d08463ce479983dd2699018e01c875480bb3d0c6b18dcb055600e404f90df0b6501660268001046e027c00683c901e652dc17f8f53045a080c71480ab1e9247ec21690a0802300f404f8f19000200341e4829b05da0bbc1df82bf05660adc15e805d00c600440148d631e06372c08b821f06320da4a5e887880230aac78c81951aaa054c6eb8039022e087c18c83690702016443b85d5107a004483d8209080237ea031c2ab000e3c6473b8dad1aba31ac740821f035e18bc03185d50bea06f475788312882115474d406398d641ec751845508363a6a02ec03d057a0aac00382b705da027c78c8001046e0f2402e8dad1aba3a047548039043e16e4030c419085210ac21180731d5e083c74d815f0c4e19f202ec03d057a0aac00382b7077e0bbc176809f1e32000411b800d079201740148d631e06372c08b8039215e087c18c8cf128a238a420c82c680bb001c0ca8d5502a6375c70080391636045c10f831928a2127c1c0403d813e00341e4803d00c20afc15982b7057a01740a9808b032a035c6358ea9234a06040be8eb308e238642f3831f0c66018a045c19518d61d0a030c03d0002027c1e482b92836018404593bf02a6025c6318064812f035c0ca80071e323a04754821f012e179c1688eb2812f3aa49e786130dfe06f46ec882f1d3622943138eb9085619b43208e928117506c00082b9007a027c0068061234a06040be808b296e019423287412c91022e78093cf045e09bc7188a811cea179c18f84dc80cb52dc1854061801e0f248e48ddb01562e940c181271fde1f9c2f1403d80020f2473b802900ba506c6d180010572027c00683c900790176000800d07920efc15f82b3057a045c50b81af234a06040be953b23961b54002403d9c52472c07c8df5045a087c7a98f030ce608ba014d0ef153d000604f800d01360f240ed802919423bd418e82250116018403280011ac600f4714809700ba39dc07c9393153e08c415b9079042a077c47586f11e8611c42118f32812f00a41e4809b013e022c03080650002358c7a48429084a3d0c2328f3280bb027c01483c9007a026c045806100ca00046b180ef0832056ca2380730a1608fc7a1842b1ea500f601483c90136027c045806100ca00046b1803d02fa150c85191a4807b00a41e4809b013e022c03080650002358c077841902760c3c27f803d153e0304093823f00e500f601483c90136027c045806100ca00046b180ef00ba10640068ef5063a00f4a32815700e608fc7a985550842144479c40019dea0894006831d04ea000443c836906de1e641b5837d01520ac2045c0290792022c09d8339061e13fc04b8a87153d025e01483c9011604ec18784ff1e06013c3ad83392b32027c77a8225001a0c7401e81db14aa049c13a8d6301de030411f85a3184e12ec0398f43012e11046e58f4901b625ea060c029001a0f2409d83391dea0c3c27f8f032776027c112831d1ea626dc0608369150e3c62060c87710f220f441a81c11639022e04f800d00523bd418e81db14a2027c0148ef5044a003418e803d03b6026c1e4827504ee09ac6b1897f0a86372c064837d077e0e8c541888f018220040a6808a81932bdc55b878307520b54aa683c7158613f415b8ec70dbe1aac54f892f0ca606a43e089691ea1022e2b68f188053076c04f800d02a200a401e831d044a048c07b808b17e203241be8a51000e04dc400888f074504de0ed8029024603dc04580c9077e0df404f800d063a05e4112815101360ea416a826b07462adc5418af715ae223c44687d70f0616dc43d8837105a252c7ab836f037a23c4453853f0ec219943d040c997e2027c04d83c907520b54aa683c705d20adc064408b813606ac04540f7879204ec186809b02e20f1c1e48339024600a404f800d057a03dc2448a8702fa106409b4171879258d209bc007044a00f40a887fd00020e2a064c007044a003418e803d026e001c0b280c905b239d44b4810b1f02446420f8f7c8193003408b8d070f060c740a88345019206f4a7e85ab1292410c0df88e9071a293c34d8170837f003418e81bf158209dc0b8c49f004d03266838225063a20b4417883510f6229c1b793ad09f9022e091809f001a00a40ed809b01160efc15e800701ee46945438185030e05c420c848902b616548f984690192381a0b8c225063a00f409bc15110023f2c4478485074503de15e83c9026e0ce2045c09b07920f1c51a808b01ee061409bca87234903de04f800d00520c74045809b078e1f44112815103b60e6c0b88db5234a2a1c0e881871c363b942ca846f026e3b7407b8a41284105c604591a501360f1c04f800d00520c740ed839b01161f4454381d1030e16540b880c915b905c64b483eb14dd04de04d8137216240c400780cd8b9e) (ReplayFast.packedGroup 6 0xb2464e400f86f208f400082ed23ea122417882a10e8e1d3c21f87b8801700ec17c82ef001e0bf4000804d1fde0f3c008800b006e178c2eb82c523aa1424306801480170044026800f0076164c00984af0a12002a009c59301990046000804d079e003c7f786d105de0bf400880130c7e1ac401b84390b2611e4284818110ad013602684b10b2a15242ff404d85fa00041e7804d096216542ff95530c7d013601d800f1fde14a43ed85930b9a19fc257800a80770bbc00780010f9a028431e8227296224847f783cf0e7e14a4422804d0a4a00ea026d4b1007b02842e5403b8b26369c31c8c9c8073051c5cb4037895e09842f14029800203ea00ac00d1a0e454464e84a68027000416483ce80230bec17e800108c60f3a005c2ef000215bc17d82fd006e0f3a003d1c52d6a0e32002c2cb14f5000e306817915461a2a000d1e500020014877809f001a026c1e480070022004c0148003078e00540f7944705064c4a001c0050002004c04d83c900062a1c1e38a2100164e5486e81848017002c04d83c702f21dd41f58f508007003404f800121de001c00880130792054406b818f033a000c01c804d043e46e416c800b800a002c0004039800200147749019001700e400582708073026c1e3817905722e94284400b8136133c1e34003800a002c0018a871c95002e04f8005000243bc00883c9045a087c8dc8e3705b23e14a3281570a36168c0be817f1efa3dfc6b585e301c1000e008819d031e035c04f8151000a0004003801301360f240058e1b1c9e042c0a78a2121f644642798e45083e00ec0de8b61195620c401c800306c203144af403b8baa17949258e4c807320bc418887b28820db45da8e410f3239447f682f928a900a63e887cf194233440a880d7031e067410f8c7f1a8a042c0bd9305013234d4607804d00723124a32817f0a3634f468d85e52751004e008800700020014877809f001a0f241728a87002a08140098ca119a2312469a80d7043e013200ac15b216244440144013800208dc1e482e5000a2a1c0fb861305de0a6c00890ef013e004c7148e371c96063c0ce821f1c36393c8a790fb0a36147404284f31c8a34c420f90d90d22394431b879f002a240c3374013800a2a1c04f820500220bbc17282bf0566004c0008237079207dc1df829b000e43bc01d803d1e923e040c7819d043e3ba480c914f21f6146c28e808509e6400469890d90d22406c21082ce807b003418f803b150e08140038a95007a013410f91b905b23e1487d851d0c421894450404d863e0134033853b0a6e1f0a026c03b08862d8201ec03b040a3c0c2aa821f0c4e3ccc81984252235004e06b80db05561d0c7a14011800200148778237013e003404d83c91b9630ac0088dd702a2087c01e83bf150e07dc6c9831f009a381400982ab01623c02026c15b03de44443b68112807b027c000800521de375c10f8dcb02a200446158237001a026c1e4803d150e0f1c0fb8d9314420c7ca718013005e42c4702403d855601947804029805e538a009c03b000e2a5470786271bf21094272911a8023027c6e58151000e00140008237001a099c17282f705120aac6aa93bf1bae087c0088dfb21c238145438d93063e419403393530a760c6a008c09f00020b949df8dd7043e0a246aa82ab05f2099c6e58151001a002c6c9831f26a621e4003906506de108420d87991c1e51546fc400b950e00160008237013e00341e4801104ce0b9417b8289051600f4009819500160e1400282ab0716083c9df822d0072013478c8e7502a6080c71880291bf6013c702842d248d013e0af8a28805300e48e3944f10164ca2005cc2b17e245ba002c03d0026065400882f705ca2794000828b05120be4133809f1e32003404d83c9070a0aac8d2838b277e39d40a9821f040638c402b80051c0a37ec10f8039009a107c27c83231002002a009c01105ee0b944f2803d00020a2c14482f904ce027c78c8237001a026c1e48ca10052358c1c28039055646946e5808d015a202c44b8817104633c4714804f1ea6015c7a48059026a004c0028f39083e2c8c203821f0c6a08bc78140058dfa0414141828b014e00142e7801902f5016665084f3243610d40cd908f1081015e2208326809f013411690df14023d0c2338f48807b39dc00080110512357406e803918d60a2c17c82e504ce027c78c800d01360e140038dad011a02b4405880f1012224c41681bd0baa00f40e48e81043e013a01ec09f000200441458c6b05ee0b944f28385234a0a246ae82671cee03746d6808d015a3c64404882d037a1754141809b007a00142e7403d813e3c6473b800100220a246ae80dd04ce0a2c63582e5070a36b404680ad101220b40de85d5101e224c405800700720be4006809b007a013e400841906b20f1c1be90e71c32057c40e8346807b08b410f8eb905763a02008c0112166027c02b80591d02087c0278e77007a357406e80391e3236b42dc801101360f1c8d281af00ae39dc01e8d5d01ba004404f8f19000208dc1e4839300c6202441681bd01162a0403085e7093e0bf402e408b98d608dc07994b705fe3ae438a8455084e3a6a031c0571b5a00f4a4a8d5c80bb2a8c7594059800200449df4057802200049df809f00ae087c73a809f00ae087c008822d1f0a3344000823701d60bfca6687130fe1)) (q (ReplayFast.packedGroup 6 0x19ec00140ef8cee000a075c6f5000503a6379800281cf1bc400140e18da6000a06ec6d10005035e3678002819b12d400140c9895e000a060c723000502c638f8002815b1c94001409f9ca63ff2044c00b07a101a611a801280cf14e47fd40638b9e148a009c39b0006027c031806700262abc5478a9d20aa2a5a033c013093a3fba031c3c104c64adc00980ad2bca0f0418a874724f6556c12e92b722121bec009806305a6019c034911904fe02140444067abca1bec12e83c105a6018c14b82630156556c0bc83150e8e49ec95b9109002612742e580671a163cb491a8089811252ea056c9df019502ae189845681234d0404840a784ca17f422d409f892a0f043f2829b26160f3c93d920f23fa3f8c3a4829e813703bc15a40998a72064a04bc5bf13a1022e2d8810280df0ed4088406d887a0982033c4cd08d5019600590ca80c70f1419640618016352202ec24108c5016e2da84da80b3016c70f40578f960cd2027c5b10291013636a81e508e901268fb92630045010e0008e2e805347dc1f9802387aa00041e74019889a4934b1b8437280e01c41e7401387820642001c003178a008c5a3816d00322f540218b9b0b1a4b6400983a900322f540018bc511ba22e45f588df227a008c5a3816d16360f0c4898aac8027004c011839c8027004c0ac8beb00462d1c00c8bd500062f140b683b50051008e0118b1b00261e4c1e0806d15e60c0c5ba801917aa000c5e287c917361304aec876b11b24a6c2f6402396362fac00c8bd500062f140098023009205943508be904be2e6a024cbeb00322f540018bc5236e00a63ec8b9a80472fac00c8bd500062f148db8af30ad62e6a00ccb1b002600641f78beb0f06152c3c7804300062f1495a8af306062dd48fb86eb088a4acc1dd8497129a252c4e888ad1a1a22ac8bd8aad091e0ffc011835b06a604ac0d08527097a4342011c013256a2bcc3c787c10f7a200c329876d14f22b8c5ee401996ea008c5f58b1b25662524874894d1156000c5e2844517d206c43be804300262e6cb0b955f0b12059400c8a79073206249ca8187155a02d405d84a3160e2a1c4e88ebb22ae00a424b83ff17c60f548fb87950c9e072c29040238026008c1ce404380062f142da8b748007004c00193dd17a9000e00185a916e9000e024816500862fac5ba86eb16360eec83189492086000c5a388e9095629e477d8aac8093004c02485c10086562a024d6890025010eafc801380262c6a01dc409129500b671780011d4100560688e99005a03a2009c04317d6004c1ca83c1228e121a009c015168e004c01d8be880871f4c021804d168d010e5db85bd0f12012455692ed1296230c0998b9b097e010c2824049976e16f40278b4700922b22027d2b700ad010e02787d3176e2dd4021840317c5015e0278bb715e62e6c18183bb0b7a1f1c0998789097e1dac95c805717c62ab49cf805903f244a4436917b20fe252c34e93c080b31e343c490470ca22f741ff8c0115a9013e1dd8bb70b7a2fa40278af311ae45ec4a58560809f013c5f492b7049d013e5db8be9155a16f43c492ed129604cc0274057860616f43e381330f124bb44a5917b1186286459a850517ba3fa45f1404f91864ab45cd404396ea2fac959894b11862e6c3c68bb702662dd42dd8789097e010c28283ff21e219445ee86030ece013a021cbb716ea16ec5cd84bf163604cc3c481f900b22f8c02b8bdd00862fac1dd92b30dd6252c1f6917b0a5a0a8c1ab835b0e5d010e02b8bdd176e2c6c0998b9b097e2dd42dd81f900b22f8c24a805d00c22fa473981bb008604841e291090286172a030c1f902664ab446488752252235c1808af3256e0f0493d876e80bb0ea41db805c80af2edc58d8133173612fc5ba85bb03f201645f1805707520eec1db8beb00bb2ab4050937f225e172a02bcbb717362dd43b38603163604cc25f85bb03f201645f1804f0f12015c894886d10e654cc63d88c7178a1f1c109930917d601bc5ea405988061b9c073405796360c0c579809506022e6c3b3860303f22edc5ba85bb0fa212fc0998789009e015c1ff864720fa141435a8b4d1192230c1f18875129651a41ab8bad06b62fac3df82a307823a4202bcb1b06062bcc04a830100ae2fac8398059024244240e985ca80b302543e88495169a2edc5ba85bb163604cc55692291d325464062802f1b52147c26a405796360c0c579809503f22edc5ba8b9b097e04cc3c492b30dd6252c1f6917b0a5a0a8c1ab878d06b61ef2027c5bb097e2c6c09987890d761bdc9cf8beb25da0ef406287c71292253c63d8829060243b40db404996362e6c5db837d073a2dd42dd8048809b0df40d88be9176e2fac2de8b1b16ea4acc4a58b9b009345ec4ad81f9118604cc3c484bf009210242828be317ba0ffc5a7403b86fa17ba01bc3ad0b4a131485c816d0ead005605080150f220f0c243401596ea2edc58d8015178a170c9e592530df6121a00ac5bb014211141e183c1155a0d3c5a34013976e2f542d2878b168e2c6c1d684610f9600540c892530b960f0c009401597aa2dd458d8bb717c62e6c201852f0c2a0fd428186531301004e58d8b47155a0e743c58b75018a004cb0f85c727ba146426591fd24a62f542958be30b5237cc173401397362c6c5db84870dee06ec5cc8bdd234e2f52008c0251fca) (q (ReplayFast.packedGroup 6 0x179c29484f71a4e1ebc3da83751452244430e8ffd1b82217c0fd403f8176565ca3b803f20ea058403680ab0012157420c8079013e038c02893ed1b8205145b0821d044608aca608f6e8157154c038406da8ee14a482e8f9f0f5e10f4440806d017a011c4db80ab001a47cc30685408157074c0c680aa853f1db490a4209841229c2044c6d901110a5e52a82f514f50a2e260859d0b162142144c78f0eda008c3dc868100e1063e75290fb0abe3b8479d818f1bf9065e0cb8f3a85070a0c2d6859916d50a0e5d4859b16bd09fe1e18a8884ef2c445828aff064a2a22048c6fb07860b9404892e284eb170c0174265892e1d940244263801638ba12ec0dd08f508be01b8b26835b10fc5c4419f8d962d2c5908b791e6223da0cdc0230336482a0c6c3bf0135061e38382d5092e17741668f46821b57e42c9849726ea048c02385e31fde004c01180ab87f60032007c023001e0f4204dc0ab07a20f3c907800fa3da1d22001c3d1046a02ac00794bf0006026c5b4400f801e0f42055c55b0d8a0e5c18a875b04c602ac1cc81a7021a061c0c2941b09d2446423783e6830f156c543846d09d104360c4818728361292031c06300d2099204dd20f229e06341e5406384ba0ea403184ad079d018e13a83a900c6003e011809b0b2a003a04dc023021a0ba495b825d0fa241842ca85ff045e026c0c5410d87320bb495b817f0f5a003c7c4406384ea0ba495b83a900d20f3c927839924f61d3c0bc8175021a4184031819e821b0e640bc82ed00d204348f681ac84eb0ea41e8419f8b9a067a138d1ed079509be52a83bb14f909ae5268a770c3229643bf8a7084cb099459083b7156506562e28047029103b6683800c819738c427386331e6606546fc402fa7ba164401785830056032c07685fa805f06bc2c1802f027d09961de83bb15110986568853515b9096e5bb80c5155d093e5d18b110c061da45a98b7e847f4a1426392e4845b16c40b684c50ef60c1c1978133075a096c43688c10a0100de045801300ae067401b80a1045a08f492985970dee1e4411f95a111b249142c2423f888a0ea45bd877b093223648bd88c316120c1c97f832f0f3a28ea116c057033a022c11e822d16f61de45cb422d80ae00dc0ce801302da022c11685310b0908b60238ee90b2a10cc87d95f4806f015c7f7819d0116004c2c2823d20aa2c24183803680af022c3e6819d047e475c71585c50eea1bdc0bd852d045a05b4127826116ae2dcc02b8ac484c316d4860424f952e2aac54180578982015a11fc19d01163fbc11e849b20aa08fc54b9285115243a48218336847f3fbc045801323461bec22290550dc2167c0b687931df629743658247047e24648748805205d08fe365905509361b84222859f11ce194c32c8b970c922c241ff83831d1908f65ab82f516090676009890882f706bc8fe8a46811708f40ce86f7178e004c5a48b77011638ac5eb8efb02f5022e5e38b77088a004c5a4816d047a06745dc84c50932236c455823f01420ea40458aaf04960c9402d87052509022e5dc86f70f221f343a583e1163a07e4045423f96ee06743c88bc700262d245eb85cb24ee05ea11ec19d245a04e20cec19d014208f41e18138847b2f1c5f2801316922ddc11e8aaf00262d240628e9d163908f65bb87cd0df6475c3a58bb90a8e105c58e816d1dbe04cc87d8ea2833b2f1c5f2819d173a2f5c0098b490dba18144108a7b0d96091c1a48b76833b2f5c5e3801316922ddc0bdcaaf02da126c00f8b9c814b0294ab64153801602b20a4c0b701d2054a091c1230b86002c0bd81490eea066c2ae81610045048e00183c3033a048c8fe801b0b8e43ec11e82078a4a57d20cec1230b8e1f3400580e901ba03040ac843f040e06720ddc58515fe0e94593419da62e4692091c123033a1d343d34123837608f40918fef047e093a12fc525067d093e1e184910cfd08fe87d80e92be108f607495f1003614a211bc6391bd506b612885cd035a3392117c3d1045e0f3a0f1c1e30d7108d602f825721320004883423396ae025c54b4231954a03145b5422f895a1d220d6c96f035908b604a81ee844f1d94561422597464bfc588420f95de195457341fb9c9202b20f9c28f136607ca063c01b018d01ee09386888097241c387842b215256dc42582450c36245499b807b03f6138c6428f05121e0d94241804a841359cc589420594fa0b5c559420380761ea2058c6530cae02c406b8b1683ef10342fc41e58d8e1732044c0bd0a0d000e044800280271bfc00941df8dfe1582018c0310005076ea5880028017002c00141d38dfe25e2032c065000507461528002839708cc001406d80da000a0e4c9d90005006e00d800280c3018400141bf9d62000a0dec3cd000506ee87f8002836f11dc00141b18966000a0d5d09f000506a63af800283430bac001419da226000a0cdd03d0005064e37f9076831b1bfc8184183a4ca000a0bdc34d000505c6315800280830104001415f8dfe12e20add029000505662b4800282af24fc00141098212000a0a9c3a7000505463858002829f2e94001414d870e000a0a5c703000505262b3800282871afc00141379e3e000a09ac939000504ae25b8002824753c400141219672000a088c6ff2409042e8ce800282071b0c00140fba2c2000a07cc7f5000503de339800281e7) (ReplayFast.packedGroup 6 0x7a00ac03d0f3208d400280e1002a048c17a8a1d0392103c2c584c10b3e2c9c24b8941143645c201ec015000a0524091801b00d2468c484803909e6076c8eb83a9128200fc01e8b49165e2c9c52b81c50b161d8caec8445018a1bbc1228269051a236c8548101055e0804199403d82da0c1c01e891316ae222422281b5047e23745ac403f94aa26545848b0515fe09dc12384c9098205b4139805a807300140918069003616149988015041624242cf800b029203a42e591e124a6250401c8431037608b411e80b1210d00f614b8247053100560028149002900de002801a802b006c7f74013800a050a007ca8305ae2942002c00d000a00dc0078284800b001401b8b331fde0694023800f007e004c0d79341030a47f4a6591ed23d60f0c029808126fe04440c38525009d004e01b8005034a2ccc023800f04be00540028125006e2ccc0d2800f002600f41e19277034e1d348ca817f23dd00fe01b8005034a2ccc023800f002a097c01e83c304e2069a01ed0b3019e47f48ea815f087500560028037034a2ccc023800f0dee1e4493b801504bd00deafc8005005a0014007879324ee02543e6803f1fde0a9c0f7817a801f00140078055079e00dc8eb803c806f0144023803680a302840c88050806f451c1b88215014206447f78013006e2a3403a8b451f02080457f4055801e001404a80130f9a0f0c3ef87e100aa38ac0f08595032a06943d1809d089e368a02ac00f0b9600040028e2f00a300fc7f7400f800a09d408685c7023a2ccc7f7800f0786014480583b3107101460d291d5040d013e7ee8197031d003e00282750b8e2ccc7f781a5023a149411b81a30aee532c2f14005800a013c007402b819e0344859925908a201fc015845303e5013e13a84e0801f0014007804f002601445de8b3f00aa2ea2028c0bd002602dc2ca910f014a40ea027c013001e001402c8ac3165e004c59b8b3b0ed614bc027845f045d013e0098b37017a011c3e6878b00a22bfc0998303009e316c4fe90fb0385016605e80470f9a01645d18ad716fe1dac0ce878b00a2093c5888bc106861db44fe40598baa0a0c77d816d00b22b4454d83050762431444488dd0fba2dea02cc5d500ab3bec02a808b045a2a2419e8ab680ab02f42e580518322479c0008e12801f001405e80050db2003c2ea80910f26004c3e6803f03220004709828f1f82028c289805500a1015e24d8b6680a303d40284055852a016201fc013045e022c02b8b2f20aa2cea007c005001e0644000803f051e3f04709879300261f3402a807d00b3008c2898093109e022202ac005001e0644000803f051e384c7e087cd0a26014601183770a7a0a24509403f817a0012007c0051fde38ac05b82a721861ec401140058026003c01f91f307de4f7440891d700ae044c0028b45022e089cb298a8c807f003c009803f002617542b1859f00aa064483583a9022e014402c8a57165e2c9c5468e67260101668bf805912620a644438a9714ba2d5c85486e3018a0b5c98f4059848e092c5244055801e004c0028563002608bc82a805700262cba01fd5f916b9003e009854f007e0154002853500b24c5c0074055807e1754009854f008e41ac08b813300464fb402c805523aa06bc2e585931cee17944c6403f802647cc13a803e80b3004c2a780472d0a045a028d1f316ba162c9ce8b2f073e2b2a007c03f0baa011c3cc802327da003c2929612801f008c9f6800f0f32008cb3a93ed0026045c01f85d5008e1f341d483c3017e2794687921114a61f84afa86bd0a6a1b545318261123a40dc59b403f808e004c3e691f30b2a028414291f700460f0c3ef87e123aa4fb48d28d0f0e860272004c009004500ee5cf8b2f159629745c8827b08210096011800902c2009401d843d037a156201dc00928ee054a012c00902c251dca6c8152801300242548161001213d402394770f5e1ed401287d11222026c00090751b823bbc0cc839102f229942f881e4804b00242ca837506ee1ed43d78161001213d4a3b8f9f087200942c980bd0db22734360810708f250241f28058804b3e7c21c816106ee417451483750f6a1ebc00484f50b12011ca3b85931e4a009423f86c12b72213c0c28165001a045c68381cf16ba43e4585891f12962dec5688b3722fe413444140258b26011c0c085410f6a1ebc02380010b92094406a8d4508290026023800906ea00fc01d80251f3e220405e80ec807f00241ba804728ee017c0c6839b0afa02ec078819301561502012c0250dbe00241bb816128ee00ec82e8f9f00da28a421c843d1e4a2204aaa803f0bb202f4adc82d50b2e29348e1894d120e3a0c4d1402580120dd41be803b1f3e01b421c843d110200fc05e8001004a00341d7811680770dd405580bb0af900260b0947706b614b429494d90012157421c8881017a014496280e3013e1f1c36f8b0d007605140548b1714aa2d6c39089a50cbe4f940f882470b2e075449d82d504da20ec0178ee318623f142b28481088d05162c28b4306760b6a01dc0e3013e1b7c2968bb900762bf48648b2c80772ee402881610aba536421c80e3013e2c3436f9477258a14a402385fb0b2e1f5411d8b1d00762f7a071c05102c253642ae843909a60c344b2803e813f011c158405182c23e242ae403fa8ee4034530907502c211cc05d803f0baa)))) (q (q (ReplayFast.packedGroup 6 0x56b4ad092251685013650b80950daa01ec32984d9092e0134b49813b2816191203dc6d5012a1a5431680b52d2607ac03d818a811b005c278404b95ae225459d4017810e0634031860d046a04e4314894d2152005c54e8a6900934c045b3401780c608d40c681390c52252c47887770042005c5248a5d0ec6296422284eb004f125c02440178042021c1be818d00c608d409c80030b6e18a44a490e9129623c4461894d120e1ddc36f86cb013e1d8c013897112da2a249848a9b002e2a0c025830d0a2a05bc4498aa9011a1aac26c81b30a9a08a416e8154811b0c3404a818d0ca6196434a8aab02ea1ab200bc763098216dc478917b0eee1f1c1b089ff02c642b4b5f930f02621a8c30386090442005c0b5857280970df41d1800c804f1d8c3658629129623c44a689072152212c3bb80010dbe1f1c01085d5011a091430d82d7266e251448a88b1115e009c05f80db018619a40fa804b106e20fc40480af06ce070413e409f8d9616dc314894b11e2253448390a910961ddc2ea8a971612023416b9337128a245445888af004e4eb406d80c30cd607f441b8809111a09940ee80af074609e2046d3010d960b5c99b8945004e036cade40878b2a0082042cbc715ae4114534406b80de2a743598ad68043008c0108e23052a0dec03580a300ea3d440108295001238742eb8469134e0a1c156920c80d7008400487cf0736164c06a844d02ee532c035803f1c3a008c0428095108a0034afa898d0e92179404f829b010e11940be81ad0432487418883de810f372c03c964f0716045477a808d04464f6a042c0230042388c14a837a80d7164c0048e1d0bad0086004806b093600842c98075014619fc254848b09e6008c02e8b7702c22f4481095ff200a197c32c83331ff10086004806b093617642f1859700ea030401f857b0a1a1f3c1cd9375089a05dc006802300422b1405086df164e225452c40218042463c905406b801201ac2c985d9010700fc69380090bc6143c54080232682062c42c847280d701d4051900e80571f3c2c880bd008a558c01590a31319011608e8589017a01ac043808305e601140f480850252062a042c6d9017a3f042fb847c80d702f42c4806b031604140c4406b817a1624035818b0016049408e8129010a0a5436c80bd0245049605e811d0b12558c0c4815d0045048e225890d2d26078a035c6d9017a04742c48fc104b21804035411d8b12558409380450662008a08dd5ab2c6e02f436c95752ba210dc73e8359013d0446ad580188077002c13180ad2902178a002c00500750436002819e820f00141374101800a081207ac005239d03c6002838881db00140a040e9800a1122071c00502790386002811a81ab0014ac540d1800a104a066c00505c50306002904e816f00148f840b1800a086a055c005056102960028580814700141f540a1800a341a04fc0052bad02760029198812700148c04091800a290a045c00517c102260028a3e810300141e3407f800a174a03ec0050b9901d600285ce80e700145cf406d800a2c82034c00517d9017e0028ab280b700145dd4059800a2d2a02ac00517cd014e0028b7880a3001453e404f800a2f22023c00515ed010e06e80eb0342074406680c0807b0014ac581b102ca090c1404015800a492a009c0052cd900260028015008600f4004919900263fbc5c382630982046c59f8b1315ba06343c18c01154a16dc4a49102802b00f459f8015046a29c2021c009177900f60048bbd170e00145898bd90f060df458a80092332130418380130ece180c494894b2a3a2daa004cb1300862ea40028b870026011c027803d048e00241be831923e61da430184bf133e2f62027c00914e1011e0028fef15ba098c5c38043007a004c5ec8ba904062c4a004c593000a010c0a580090b01010e7f7803d06fa010c00cc0050b263bec1e38018808700147f784cb007a2f645898a71048e010c13186df2ced010e0028a7117b2280c5038b81007a004c56e827b25662daa01fc0050ba100f61cd8b3e80730d6c0114037801603cc056876d0f1e042c3dd8551003f0ddc0d4401b86ea07b4311868306721a04093807306b21faa009cbcf00261934538800517b22c4c3c1801300362c547f98bd704c6434c4a588c322f62cfc12386df125e05944a6816d02d2059c5de801f274200140098bd7170e0dd450b8bd904c61b7c58983070f060c645018a07175200948cf813f026644a497f90c90a6612fc3978c55043e0dbc2828bd32d7a21dc1ed81ff0fd9007e002801300363fcc0218bd6803700541318fee802b00145ec806316261e0c00f4013800a2f64589878300261b7c00a8a710036018c00fc18d21a62a944a682d7048a42a411894a6803700145ec8b3f23e6082200ac2351df6001459f8bd916261e0c00983bb21a625248218add06062a949728bbd000a2a9456e8b3f060a2f645b585bf052213848f9401381ae002c5898fef036e01940818bd303062dac2328e1314e2004c0df8aa4802700148ab8bd8800b00142798038800b001401e80e1024600545bf801b00d207242078013165e125c4a0917f047e2d5a00ac015000a00f40708123006e2c7411a8bc7169207242078307092e250411f8b76802b1e6400a803d046a00140918908802b005401e8235000a2c3c57f81db039205b411e827f092e) (q (ReplayFast.packedGroup 6 0x196c32e94df03720464261904a802319d41bf400f802200a4013800f17460094010802b1de2253c3fb85ab16fe14bc00e40118052009c0178a690d96003c01085d500fa2e8c4fc89f5004a00ac778894b11862534483801116fe008424f84a10f0216ac36f80030f3214bc10985571f5a04bc11c90a0805f003c01380291746008402280570042009c8118b7e8053003c014401d8baa17ac2c480a4801f003c9d1800f004e007411a8a68803b003c0c68027153a00840158ef1129a42a4024400f805600842d5801d005e26a4329800e805f007401780030f1e00840158ef11292410c2ea80270d361a6436486cb009a01ac02584e10eda29d2035ca6916ce3bec2758a9c809b1b2c364869b00061e3c04a804b14d2006c5e0404ba7424e94154401d805e00840158ef11292410c013849709362d9c9d0937502ca29644748b04801f00bc010802b1de22524821894d120e00442d580270dbe000c0078f7b0a5a485414f809500d6099c3658895009601344d4801d041e4e840bb8173071d01ae0018011242a02549d5802f004200ac778894920861754013807914d201d477d80bd2ab201ac0b281c280f300842ea84e100f1003e01780030f1e00840158ef11292410c2ea8027008a003c53493a102ee05940b98079012a1a54154826b06020e3c0034079804e29a49d0817302ca05dc26587cf005e000c3c7802100563bc44a490430baa29441828007071e09ac3b683172b69003e022802f004200ac77889492086253448385ab004e1b7c00186cb112a1c3c4d480790096003c9d0817702ca05cc1c78ad9041e0c042ed407980061e3c4db402f804200ac778894d215217540138b3b005e2a340018b272602295c08884e0805f00bc3658efb14ad00be0018027167600bc2ed802100562c9c1eb8653274256d42c383f9039a17e2017c02100563bc44a6890716861b240178e8311ce2c9a017c0271676000c010802b0df22c9c1eb86532d0256e49d0820d03ed0046008802b80c64642008c00306ea0d6c01080271de2252c8bd801109e600ac56b822506062c42015c01109e600a601280210baa164c05240118042000c014802f001a0dd4778894d002200ac26582d51292410c4a5917b11560d6c2d585d50dbe0e6c2c980d52c96045c0b2920f0f0601dc24d8083299601e48bf8b55125e23a41a9869b0d4e255c09683d7115a123c21080d880f32634001837514ae0454597815d08ca032a03bc04d164d004601080790002164c008402f80060dd401085ab004e1b7c534804b031a026c0178a9c805700842d586df15a2298c44a82d7005500a6010800306ea1754013802909c22d9a014c02100060dd42ea80270052138458840298042126c778894d120e22ac854800306ea16ac2ea80270dbe1e0c77d8029012e031414e8699055e124c1eb84e103f208041ff865305be2f0a014c02100060dd42ea802709c22a72010c003001200849ee802500510136562965b14b1009e02680270b6e1b7c5828b57164e418c18381d6809b158c026802180420022026c09b0002441c03188b9118e06340018077009a2a2454b82130ad61f6454d83b9150501de45c88c714ba29543ec82130ad6059453186a114a1013604d802f80021a32013c445004e002424d84eb005e0634031828b152d00be0178b2f004e00242229191051500be0138009088a16dc36f83b502da01bc30792eb051625342b98737008a5af452e402b966e063454d40278ac60086010802500fe1dd2010c02300060de42a591f706ee1a2200ec00f10fa294200bc0630161000e00b8003031a02aa001c017000608d40554003802e0074027805f0042014408080270006000403c40278d96005c02c832500a5007600b80210b22183405540178042005c00e8b49076a009c01781df0056252455790e9208601345e3825b221e011497a404d82da3d54359811d15e900be2cb85b7005e2f1a015cefb004f005c00e8b490dbe29ec1238027178e05b49e64027803a29ec365801716920ed404386df004200bc9ee85971772077c44a894d12962bd4483917b173a2c74183840925fe2f7c1ad804c803b005c01380771df60234010802b00f602a4013809f003a295204fc07b004e005c0578113076a18a42db816d1292410c3bb91db013e3b02057c0171211027e353804506c5023603d80a9004e2954010811b003b005c043801c80f7009c00b80870042023452b965f129623c403d8b2f013e410459b93dd0039027e329865f0c462d0a03dc021002e02348c8965f129623c48bd894d11561ddc561822715fe235c1b090ad2d7e2cdcad281f90ca64f74068968129aa01ec4844027802e4644013408d8b2e16dc0178b3a804f005c314894b129223c48218027011a044c9e196bf15fd0236013808d0c522524821894b22f625344558777002e1b7c01086530cb2044c0a393c315fe235c1b090ad0b0a07e49ee94d52d0203c4025807b85b60ffc75d8a8c804f02343b18629129623c44a689070d961ddc36f802100f60b5c013870e80f702343b18629129243a44a588f10d96005c0438021128201ec1ad837303665694aa18653028e16149e893dd2d02102c48482db185a557c0b291e280f718a44a68907002e021c010804d00f6197c1298b4280f718a44a490e9129623c400b8021208216149ee82db1212) (ReplayFast.packedGroup 6 0x43241498b1c8023001c00480050006003c2948ad115ea00fc149400f800600b45658d8f15a22b1455b86eb2191001e265964b2742000400a8179000e002c002800900460f440088379001e0202008c5e30002008c089837306e206a2003d68927420054000800b0012008c0cd8161003e00ea002c013000200443cc8009000616ac0058007232200144cc8aff2cb644f41d58951162e1b9409a8b18800b000c1338319000a22144a592b300ed00160008003232200242d5800b04ce0c643e780171292410c9e18005020606fc0c18037021e02045468077007e2772002c00122f6219444f830300061e0c8c8800b04ce1f1c5a181d9137e2b8c81f865302b600141ad801b166e44a40fc801901f62d1200dc0010f82154400780c68033000410081b1151900160008b430ed226bc00187830606274c3cc831906a20ca40fc84df01f6001200bc00122f6219418180030f06464400485ab04ce0c6407286e50db606dc00b835103f203ec2a289d717b5005e00080090006039436d81b70b56464437292b30f06219444f83030f321f1c1af835d002e2dbc3b481d9137e2b8c81f832b084e137c07e86711036047a00bc39f164d004600380130012000c2d591910022252482193c316922bfc7fd81c5165d001e00c80170002002c0038a7701ce03bc0ac4019802e29ec001800914aa3fec0e28a5c802f00040a5400794aa0c0c0008009000616ac08386e51292410c52a801301aa295c0b2803d000d0046001930722022dda001c0010022000c079876d01ae3c9400b878f02161eec2a884050352054200bc001000600440798053037a0024039804102e203ec02a80d700da016c29785a1085e080407c805e802301a4036801100b6006402a80730156033425f8763031a018c02f8201002e183434381790d1615d4294939501da085c0238cc71dcd005e00080ab031a017c031806900e61d8c008805b097e006402a806d013a005a00cc0010006002c0a6801100b601a403680730156018c0e586a5008d004600080ab031a017c031806900e61d8c03693a3013a013c260801100aa005e7738031008d0046000800b000603dc0a6805302ae125c00481c511a9000e00080030286052c07140038002000c0088031015500460168002801f000407580dd0086032409040038002003c02d8003008e0144045806d00e6038c06e8593274636f403280590142059402a87cb11ee272c0498887110a34344df84df207d000e007805b00da011c18180f501160144366860300d20d843be800301420634031805f048a00440fc835110e2014c4e293a3009d0046000804700da01a41b080030142063402f830300c627b402a80e70efa014494f865315c6343449d8f0e8007000403680690efa011c1b087690606014436686030122022410888f30afe219c43086530cce195c425886b20b6015409b81f906aa0d44031801700b2000c14d87cb048e28f407f88331e960c240e382e107b2023c3f7400f8116003c070804f07360282007c08b01c2013c02380510022003c3e5839b00b1004625f8072801f01b43b483030c064fcc430803913ad000e023805900a2028493340018032003c00d804f0736003c039800f00b2000c0288047000222149e183ad00d9000600780470022016c0008059097e1da430181e700d9000e007804700b20c143e5801b009e164c00087690022016c3648613000658dc9ba8efb017a443403983e912ee10dc02f816507fa0ec48628033110e221499d8d0d09f61aec30b80550ca656e200dc00f01c20002008c00f0022013c00080e1003300b40014011801e000c1cd801100320142008c00f0736016403683ad27ba0024029849b01d24e840bb817302ca000436488e9110e42a4483962b00be1c240008613001e194c1c780b68003006c00080031d420f3c00d80010006003c04580111e4a01641bc837700da0d647f883ad0142117200dc00f0022022c00e80730042011c3b58059060a000caa280550daa533c32987cb0036016c3c2805280370044007801b1df6008405080470006022c36a801d299e194c039805100b200940048aeb009e4e840b2810c804338bc001401d801e000c00e802d008d0076007801100b2006c77d8051048e1f2c001808b06320c141cf9411208e015400e923d004201cc012805b09f6221489a806c804b003c2ca800301161db43c7854b0e7a1ef2010c00f00223bec02880590006022c3b6800900422cac0278aeb00e50086004800f00b601cc007801100b20c143e5876b07ea014a00ec00306ee008a00dc00f011600440018f25003a0dd403880bb003604040508f8a8037005c007808b20761c0403986bb04aa0a3c02784c1001e022c001801b008e0044039876b00b20c14022868300be1f2c3b6806d16060154302809329be1234419892d063e194c45b958d28f100761e580810023000c007808b005a0044000809a8023003c03680470606063402f806300061db40088023003a01440808245014e262402a401d80061b5c9f484d704ae55e405980b9006a0fdc0384011831a003c001802500460ddc29e8011020202e49f44011804a000c01183770a7a034c1ad854b001215443b687d10f1e213c0f7800f008e01cc3b5806d0606063402f806301220224008805524fe080422d929d19763bdc71a824d0492))) (q (ReplayFast.packedGroup 3 0x2f1c5bf8ad700ce2c42006c001001a001c011967506b6002c0cd818d000a028c0018009019e01d4706867f04b6125c3bb8b63046611145ab400d80060024008800d07520ed41e78b4910d22cba006c011000e000c00488b9001e22f47c8800d00262cbc565904500de011452e401380061ddc00484c10b1614e41618b6301be13b2008c001000e0014051800b0006002459d8bc716fe0ed404288ff0ca602b4084807523aa2d9c88f8a9c800f00040028009005a00c4003400f80062d2475f8b9c800f000c8c8890909e202643ec816d16910016000800500060024003800f0a52149400880310b0a13c416d86eb007e) (q (ReplayFast.packedGroup 1 0xc000800b0046090409581ab0bfe017400080bb04b9000e000800500160024001802306f20ddc0d480ad00ea1edc33f4003800e00140018009001a) (ReplayFast.packedGroup 0 0x4001806100060004011800502c2053a002c0030b2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35209 : (runProg 6 (evenMask 217) (s35209,get4 s35209 0) p35209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h91 h94 h96 h102 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R (R Z7826 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z935,Z4656,Z935,Z935⟩,⟨Z1773,Z5994,Z1773,Z1773⟩,⟨Z2507,(R (R Z7026 u64 64) u128 128),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z170 68),Z3589,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,Z5201,Z1102,Z1102⟩,⟨Z1978,(R Z6294 u80 80),Z1978,Z1978⟩,⟨Z2706,(R (R Z7226 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z404 1),Z3792,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1235,Z1235⟩,⟨Z2212,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2212,Z2212⟩,⟨Z2865,(R Z7421 u80 80),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4308 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1452,(R Z5768 u106 106),Z1452,Z1452⟩,⟨Z2344,Z6867,Z2344,Z2344⟩,⟨(R u57 Z3011 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3424,(R (R Z7852 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4698,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6082,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2599,(R (R Z7072 u80 80) u94 94),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,Z5293,Z1135,Z1135⟩,⟨Z2050,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2050,Z2050⟩,⟨(R u53 Z2729 53),Z7276,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z464,Z3831,Z464,Z464⟩,⟨Z1302,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1302,Z1302⟩,⟨Z2236,Z6662,Z2236,Z2236⟩,⟨Z2908,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z716 15),(R Z4382 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5789,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2406,Z6908,Z2406,Z2406⟩,⟨(R Z3073 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3503,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4730 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6150,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,(R (R Z7151 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u15 Z289 15),Z3718,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1165,Z5336,Z1165,Z1165⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2749 117),(R Z7302 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨(R Z1339 u94 94),Z5571,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2264,(R (R Z6705 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z2931 121),(R Z7477 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4543 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),(R (R Z5826 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2428,(R Z6940 u80 80),Z2428,Z2428⟩,⟨(R Z3103 u128 128),(R Z7742 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5158,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1961 102),Z6222,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2678,(R (R Z7187 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3743,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z5403,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2147,(R (R Z6492 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u53 Z2809 53),Z7383,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4200,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1398,(R Z5724 u103 103),Z1398,Z1398⟩,⟨(R Z2294 u106 106),(R Z6782 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2948 57),(R Z7522 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z895,(R (R (R Z4584 u62 62) u106 106) u126 126),Z895,Z895⟩,⟨(R u65 Z1698 65),(R (R Z5862 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R (R Z6991 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3257,(R (R Z7790 u64 64) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z7834,(R u1 Z11 1)⟩,⟨Z942,(R (R Z4668 u62 62) u126 126),Z942,Z942⟩,⟨Z1793,Z6018,Z1793,Z1793⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7033 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3595,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1114,Z1114⟩,⟨Z1986,(R Z6306 u80 80),Z1986,Z1986⟩,⟨Z2713,(R (R Z7247 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R (R Z6600 u64 64) u128 128),Z2219,Z2219⟩,⟨(R Z2880 u64 64),(R Z7429 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z4330 u91 91) u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1471,(R Z5773 u106 106),Z1471,Z1471⟩,⟨Z2348,Z6878,Z2348,Z2348⟩,⟨(R u57 Z3015 57),(R Z7648 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R (R Z4703 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2606,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z225,Z3682,Z225,Z225⟩,⟨Z1152,(R (R Z5301 u62 62) u126 126),Z1152,Z1152⟩,⟨(R Z2054 u38 38),(R Z6362 u94 94),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u53 Z2736 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3837,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1312,(R Z5542 u106 106),Z1312,Z1312⟩,⟨Z2240,Z6673,Z2240,Z2240⟩,⟨(R u57 Z2914 57),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4402,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1553,(R (R Z5800 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u15 Z2410 15),Z6914,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3078 u64 64),(R (R Z7717 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z88,Z88⟩,⟨(R u53 Z1036 53),(R (R Z5071 u62 62) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1891 53),(R (R Z6168 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,(R (R Z7162 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z328 u79 79),Z3724,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1176,(R Z5376 u106 106),Z1176,Z1176⟩,⟨(R u57 Z2102 57),Z6434,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2754 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1348,(R (R Z5584 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2273,(R (R Z6712 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z2935 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1637 96),(R (R Z5837 u62 62) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2448 u103 103),(R Z6944 u80 80),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7755 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1077,(R (R Z5170 u62 62) u126 126),Z1077,Z1077⟩,⟨(R u102 Z1965 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2683,(R Z7193 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3762,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),Z5407,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2156,Z6514,Z2156,Z2156⟩,⟨(R u53 Z2819 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z613 15),Z4234,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1415 u32 32),(R Z5731 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,Z6813,Z2313,Z2313⟩,⟨(R u57 Z2955 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z903,Z4604,Z903,Z903⟩,⟨Z1712,(R (R Z5869 u62 62) u126 126),Z1712,Z1712⟩,⟨Z2472,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2472,Z2472⟩,⟨(R Z3261 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R (R Z7842 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z966,Z4682,Z966,Z966⟩,⟨(R Z1814 u103 103),Z6030,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7038 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3602,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1124 u94 94),(R Z5268 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2001,(R Z6326 u80 80),Z2001,Z2001⟩,⟨Z2717,Z7260,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z430 65),Z3808,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6634,Z2224,Z2224⟩,⟨(R Z2885 u64 64),(R Z7436 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4356 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1485,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1485,Z1485⟩,⟨(R u78 Z2378 78),Z6899,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3036 121),Z7671,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z4716 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6114,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2610,Z7087,Z2610,Z2610⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3691,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1156,Z5311,Z1156,Z1156⟩,⟨(R u102 Z2070 102),Z6390,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2740 117),Z7287,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z505 15),Z3854,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1328,Z5551,Z1328,Z1328⟩,⟨Z2245,(R (R Z6685 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u57 Z2920 57),(R Z7466 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4414 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1567 15),Z5807,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2414 15),Z6923,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3092,(R (R Z7729 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5086 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z6182,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R (R Z7172 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3730,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1180,(R (R Z5388 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7352 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R (R Z5710 u103 103) u106 106),Z1363,Z1363⟩,⟨Z2278,Z6726,Z2278,Z2278⟩,⟨(R u121 Z2939 121),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4563 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5843,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6958 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7763 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3577,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,(R (R Z5176 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u102 Z1969 102),(R Z6254 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2691,(R Z7198 u80 80),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z373 68),Z3778,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1218,Z5412,Z1218,Z1218⟩,⟨Z2162,(R (R Z6529 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u117 Z2833 117),(R Z7400 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4247 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1431 96),(R Z5743 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2320,Z6834,Z2320,Z2320⟩,⟨(R u121 Z2981 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z913,(R (R Z4614 u62 62) u126 126),Z913,Z913⟩,⟨(R Z1735 u38 38),Z5958,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2481,(R (R Z7008 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3321,Z7805,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z7847 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4687 u62 62) u126 126),Z970,Z970⟩,⟨Z1818,(R Z6042 u80 80),Z1818,Z1818⟩,⟨Z2582,(R (R Z7052 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3633,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),Z5282,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,(R Z6340 u80 80),Z2035,Z2035⟩,⟨(R u53 Z2724 53),Z7267,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z450,Z3827,Z450,Z450⟩,⟨Z1288,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1288,Z1288⟩,⟨Z2230,(R (R Z6650 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2901,(R Z7442 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1497 u94 94),(R Z5783 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,Z6904,Z2402,Z2402⟩,⟨Z3052,(R (R Z7677 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4724 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z6130 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,(R (R Z7117 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z268 78),Z3708,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1161,(R Z5329 u103 103),Z1161,Z1161⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨(R u117 Z2744 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3861,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1335 u94 94),Z5559,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2254,(R (R Z6697 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u57 Z2927 57),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4520 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1571,(R (R Z5814 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2418,(R Z6934 u80 80),Z2418,Z2418⟩,⟨(R Z3099 u128 128),(R Z7735 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1954 102),Z6210,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2671,Z7182,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z340 4),Z3737,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1189,Z5396,Z1189,Z1189⟩,⟨Z2140,Z6486,Z2140,Z2140⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7367,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4182 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R Z5717 u103 103),Z1367,Z1367⟩,⟨(R Z2290 u106 106),Z6759,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2943 121),Z7494,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z882,(R Z4579 u106 106),Z882,Z882⟩,⟨(R u1 Z1668 1),(R (R Z5852 u62 62) u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2456,Z6976,Z2456,Z2456⟩,⟨(R Z3234 u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3582,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,(R (R Z5188 u62 62) u126 126),Z1097,Z1097⟩,⟨(R u102 Z1973 102),Z6274,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2698,Z7202,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z389 1),Z3786,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,(R Z6558 u94 94),Z2198,Z2198⟩,⟨(R u117 Z2845 117),(R Z7412 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4303,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1439 96),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,⟨(R u57 Z3001 57),(R (R Z7604 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z917,(R (R Z4643 u62 62) u126 126),Z917,Z917⟩,⟨(R u102 Z1744 102),Z5974,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3339,(R (R Z7816 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R (R Z7829 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z938,(R (R Z4665 u62 62) u126 126),Z938,Z938⟩,⟨Z1782,Z6002,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7028,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3591,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R (R Z5206 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1981,(R Z6298 u80 80),Z1981,Z1981⟩,⟨Z2707,Z7235,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3793,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5456 u91 91) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6581,Z2214,Z2214⟩,⟨Z2871,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z696 78),(R Z4314 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1455,(R Z5769 u106 106),Z1455,Z1455⟩,⟨Z2345,(R (R Z6873 u64 64) u128 128),Z2345,Z2345⟩,⟨(R u57 Z3012 57),(R (R Z7631 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4700,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6092,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2600,(R Z7076 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3644,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,Z5294,Z1137,Z1137⟩,⟨(R Z2051 u38 38),Z6350,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u53 Z2731 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3832,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1305,(R (R Z5532 u103 103) u106 106),Z1305,Z1305⟩,⟨Z2237,Z6666,Z2237,Z2237⟩,⟨(R Z2909 u128 128),(R Z7456 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4386,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5794 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2407,Z6910,Z2407,Z2407⟩,⟨(R Z3074 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3505,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4731 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1871,Z6154,Z1871,Z1871⟩,⟨Z2649,Z7155,Z2649,Z2649⟩⟩,⟨⟨(R u15 Z295 15),Z3719,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1169,(R (R Z5338 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u57 Z2091 57),Z6426,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2750 117),(R Z7304 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1340 u94 94),(R (R Z5575 u62 62) u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2266,(R (R Z6706 u64 64) u128 128),Z2266,Z2266⟩,⟨(R u121 Z2932 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1588 96),(R (R Z5830 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,(R Z6941 u80 80),Z2430,Z2430⟩,⟨(R Z3104 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3564,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R Z5163 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1962 102),Z6224,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2679,(R Z7190 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),Z5404,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2149,(R Z6494 u94 94),Z2149,Z2149⟩,⟨(R u53 Z2810 53),Z7385,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4210 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1403,(R Z5725 u103 103),Z1403,Z1403⟩,⟨Z2295,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2295,Z2295⟩,⟨(R u57 Z2949 57),(R Z7525 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z897,(R Z4586 u106 106),Z897,Z897⟩,⟨(R u65 Z1700 65),(R (R Z5864 u62 62) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,(R Z6992 u94 94),Z2465,Z2465⟩,⟨(R Z3258 u128 128),Z7791,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R (R Z7836 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z950,Z4674,Z950,Z950⟩,⟨Z1799,Z6022,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7034,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z175,Z3596,Z175,Z175⟩,⟨Z1115,Z5228,Z1115,Z1115⟩,⟨Z1990,(R (R Z6310 u80 80) u94 94),Z1990,Z1990⟩,⟨Z2714,(R Z7248 u94 94),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z5476 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R (R Z6626 u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z2881 u64 64),(R Z7431 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4334 u91 91),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1472,(R Z5774 u106 106),Z1472,Z1472⟩,⟨Z2349,Z6879,Z2349,Z2349⟩,⟨(R u121 Z3026 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z4704 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z7082,Z2607,Z2607⟩⟩,⟨⟨Z228,Z3684,Z228,Z228⟩,⟨Z1153,(R (R Z5305 u62 62) u126 126),Z1153,Z1153⟩,⟨(R Z2056 u38 38),(R Z6364 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2737 117),Z7283,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,⟨Z1313,(R Z5544 u106 106),Z1313,Z1313⟩,⟨Z2241,Z6674,Z2241,Z2241⟩,⟨(R u57 Z2916 57),(R Z7461 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4408,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1564,Z5801,Z1564,Z1564⟩,⟨(R u15 Z2411 15),Z6915,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3086,(R (R Z7722 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5074,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6170,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2661,(R (R Z7166 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3726,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1177,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6440,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,(R (R Z5586 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2274,Z6714,Z2274,Z2274⟩,⟨(R u121 Z2936 121),(R Z7483 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4554 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5838,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R (R Z6945 u64 64) u80 80) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7757 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3572,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1081,Z5171,Z1081,Z1081⟩,⟨(R u102 Z1966 102),(R (R Z6232 u64 64) u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2684,(R Z7194 u80 80),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3763,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1215,Z5408,Z1215,Z1215⟩,⟨Z2157,Z6518,Z2157,Z2157⟩,⟨(R u53 Z2820 53),Z7395,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z614 15),Z4240,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1418,(R (R (R Z5736 u62 62) u103 103) u126 126),Z1418,Z1418⟩,⟨Z2316,(R (R Z6817 u64 64) u128 128),Z2316,Z2316⟩,⟨(R u57 Z2956 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z905,Z4608,Z905,Z905⟩,⟨Z1720,(R (R Z5871 u62 62) u126 126),Z1720,Z1720⟩,⟨(R Z2475 u64 64),Z7004,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3263,Z7797,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7843,(R u1 Z16 1)⟩,⟨(R Z967 u91 91),Z4683,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z6033,Z1815,Z1815⟩,⟨Z2560,Z7042,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z182 1),Z3603,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1125,(R Z5270 u106 106),Z1125,Z1125⟩,⟨Z2002,(R Z6330 u80 80),Z2002,Z2002⟩,⟨Z2718,Z7261,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z431 65),Z3809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6638,Z2225,Z2225⟩,⟨Z2892,(R Z7439 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z709 15),(R Z4358 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1487,(R Z5779 u106 106),Z1487,Z1487⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6900 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 Z3037 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R (R Z4721 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6118,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,(R (R Z7094 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z262 78),Z3692,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1157,(R (R Z5312 u62 62) u126 126),Z1157,Z1157⟩,⟨(R u102 Z2071 102),Z6394,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2741 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3858,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1329,Z5552,Z1329,Z1329⟩,⟨Z2246,(R (R Z6686 u64 64) u128 128),Z2246,Z2246⟩,⟨(R u57 Z2921 57),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4415 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1568,Z5808,Z1568,Z1568⟩,⟨Z2415,Z6929,Z2415,Z2415⟩,⟨Z3093,(R (R Z7731 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5095 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z6194 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,(R Z7173 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3732,Z334,Z334⟩,⟨Z1181,Z5389,Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z6450,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2783 117),(R Z7353 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3914 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5713 u103 103) u106 106),Z1364,Z1364⟩,⟨Z2285,Z6727,Z2285,Z2285⟩,⟨(R u121 Z2940 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z859,(R Z4564 u106 106),Z859,Z859⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5845 u62 62) u126 126),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6962,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3211,(R Z7764 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3578,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1091,Z5177,Z1091,Z1091⟩,⟨(R u102 Z1970 102),Z6258,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2693,(R Z7199 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z379 68),Z3780,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),(R (R Z5413 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,(R (R Z6530 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u117 Z2834 117),(R (R Z7401 u80 80) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4248 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1432 96),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2321,Z6835,Z2321,Z2321⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7587 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z914,(R (R Z4616 u62 62) u126 126),Z914,Z914⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨Z2482,Z7009,Z2482,Z2482⟩,⟨Z3325,(R (R Z7807 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R (R Z7848 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4688 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6054,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2583,(R (R Z7067 u64 64) u128 128),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z207 65),Z3635,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z5283 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2038,(R Z6342 u80 80),Z2038,Z2038⟩,⟨(R u53 Z2725 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z456,Z3828,Z456,Z456⟩,⟨Z1291,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1291,Z1291⟩,⟨Z2233,(R (R Z6652 u64 64) u128 128),Z2233,Z2233⟩,⟨Z2904,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1498 u94 94),(R (R (R Z5784 u62 62) u106 106) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2403,Z6905,Z2403,Z2403⟩,⟨Z3061,Z7679,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4726,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6134,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,(R (R Z7127 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3710,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1162,(R Z5330 u106 106),Z1162,Z1162⟩,⟨(R Z2081 u103 103),Z6403,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2745 117),(R Z7295 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3862,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1336 u94 94),(R (R Z5564 u62 62) u126 126),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2256,(R (R Z6698 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u57 Z2928 57),(R Z7474 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4538 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1572 15),(R (R Z5816 u62 62) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2419 15),(R Z6935 u80 80),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3100 u128 128),(R Z7736 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3547,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z5150 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1955 102),Z6213,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2672,Z7183,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z341 4),Z3738,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1192,Z5399,Z1192,Z1192⟩,⟨Z2141,(R (R Z6489 u64 64) u128 128),Z2141,Z2141⟩,⟨Z2806,(R (R Z7369 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4183 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R Z5718 u103 103),Z1394,Z1394⟩,⟨(R Z2291 u106 106),Z6761,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2944 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z885,(R (R (R Z4581 u62 62) u106 106) u126 126),Z885,Z885⟩,⟨(R u1 Z1672 1),(R (R Z5855 u62 62) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,Z6979,Z2458,Z2458⟩,⟨(R Z3235 u64 64),Z7777,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3583,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R (R Z5190 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u102 Z1974 102),Z6284,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2703,(R (R Z7214 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),Z3787,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1226 96),(R Z5424 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2200,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2200,Z2200⟩,⟨(R u117 Z2847 117),(R Z7414 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4305 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u91 91),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2334,Z6861,Z2334,Z2334⟩,⟨(R u57 Z3002 57),Z7613,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z922,(R (R Z4644 u62 62) u126 126),Z922,Z922⟩,⟨(R u102 Z1750 102),Z5978,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3341,(R (R Z7817 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R (R Z7831 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4666 u62 62) u126 126),Z940,Z940⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3593,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z5215 u91 91),Z1105,Z1105⟩,⟨Z1982,(R Z6301 u80 80),Z1982,Z1982⟩,⟨Z2709,(R (R Z7237 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z418 65),Z3795,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6582,Z2215,Z2215⟩,⟨Z2875,(R Z7423 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4316 u91 91),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1469,(R Z5770 u106 106),Z1469,Z1469⟩,⟨Z2346,Z6876,Z2346,Z2346⟩,⟨(R u57 Z3013 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4701 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6094,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,(R Z7077 u80 80),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3645,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5296 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z2052 u38 38),Z6351,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2732 53),Z7278,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3833,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1310,(R Z5534 u103 103),Z1310,Z1310⟩,⟨Z2238,(R (R Z6670 u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z2910 u128 128),(R Z7457 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4398,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1525 u14 14) u62 62),Z5795,(R (R Z1525 u14 14) u62 62),(R (R Z1525 u14 14) u62 62)⟩,⟨(R u15 Z2408 15),Z6912,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3075 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3506,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4732 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6162,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,(R (R Z7157 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z301 15),Z3721,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1172,(R (R (R Z5371 u62 62) u103 103) u126 126),Z1172,Z1172⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2751 117),(R Z7305 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1343,(R (R Z5579 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2267,(R (R Z6708 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2933 121),(R Z7480 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1594,(R (R Z5833 u62 62) u126 126),Z1594,Z1594⟩,⟨Z2433,(R Z6942 u80 80),Z2433,Z2433⟩,⟨Z3105,(R Z7752 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,Z5164,Z1070,Z1070⟩,⟨(R u102 Z1963 102),Z6226,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2680,(R Z7191 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3758,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),Z5405,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u53 Z2817 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨Z1404,(R Z5727 u103 103),Z1404,Z1404⟩,⟨Z2297,(R (R Z6805 u64 64) u128 128),Z2297,Z2297⟩,⟨(R u57 Z2950 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z899,Z4596,Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R Z5866 u62 62) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,(R Z6998 u94 94),Z2467,Z2467⟩,⟨(R Z3259 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R (R Z7839 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z956,Z4676,Z956,Z956⟩,⟨Z1805,(R (R Z6026 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7035 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3599,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R (R Z5233 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1995,(R Z6318 u80 80),Z1995,Z1995⟩,⟨Z2715,(R Z7254 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z427 65),Z3805,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5478 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R (R Z6628 u64 64) u128 128),Z2221,Z2221⟩,⟨Z2882,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z706 15),(R Z4338 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1473,(R Z5775 u106 106),Z1473,Z1473⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z6886 u80 80),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R u121 Z3027 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R (R Z4713 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6106,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,(R Z7085 u94 94),Z2608,Z2608⟩⟩,⟨⟨(R Z249 u14 14),Z3686,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1154,(R (R Z5308 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u102 Z2067 102),Z6378,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2738 117),Z7284,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z499 15),Z3840,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1317,(R Z5548 u106 106),Z1317,Z1317⟩,⟨Z2242,Z6678,Z2242,Z2242⟩,⟨(R u57 Z2917 57),(R Z7462 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4410,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1565 15),Z5802,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2412,(R (R Z6916 u64 64) u128 128),Z2412,Z2412⟩,⟨Z3087,Z7724,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3536,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1039 53),Z5081,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6174 u80 80),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2662,(R (R Z7169 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R Z330 u103 103),Z3727,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1178,Z5382,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6442,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2760 53),Z7340,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1352,(R (R Z5708 u103 103) u106 106),Z1352,Z1352⟩,⟨Z2275,Z6723,Z2275,Z2275⟩,⟨(R u121 Z2937 121),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4558 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5839,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2450 u79 79),Z6946,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3574,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,Z5173,Z1087,Z1087⟩,⟨(R u102 Z1967 102),(R Z6234 u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2689,(R Z7196 u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z367 68),Z3775,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),Z5409,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2159,Z6524,Z2159,Z2159⟩,⟨(R u53 Z2821 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4245 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1419 u32 32),(R Z5737 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2318,(R (R Z6828 u64 64) u128 128),Z2318,Z2318⟩,⟨(R u121 Z2974 121),(R (R Z7565 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z908,Z4610,Z908,Z908⟩,⟨Z1726,(R (R Z5872 u62 62) u126 126),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z7005,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3317,Z7800,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R (R Z7845 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R (R Z4685 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1816 u103 103),Z6034,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2576,Z7048,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z193 1),Z3613,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1126 u94 94),(R Z5274 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2003,(R Z6334 u80 80),Z2003,Z2003⟩,⟨(R u53 Z2721 53),Z7262,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5493 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6642,Z2226,Z2226⟩,⟨Z2895,(R Z7440 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1495 u94 94),(R Z5780 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6901,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 Z3039 121),Z7673,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z4722 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6122,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,Z7095,Z2613,Z2613⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3696,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1158,(R Z5320 u91 91),Z1158,Z1158⟩,⟨(R u102 Z2072 102),(R (R Z6398 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2742 117),Z7290,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z517,Z3859,Z517,Z517⟩,⟨Z1330,Z5556,Z1330,Z1330⟩,⟨Z2248,(R (R Z6688 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z2922 57),(R Z7468 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4416 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1569 15),(R (R Z5809 u62 62) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2416 15),(R (R Z6931 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3094,(R (R Z7732 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1951 102),Z6197,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2667,Z7176,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3733,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5390,Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z6474,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3967 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1365,(R (R Z5714 u103 103) u106 106),Z1365,Z1365⟩,⟨Z2287,(R (R Z6730 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 Z2941 121),(R Z7491 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z864,(R Z4567 u106 106),Z864,Z864⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5848 u62 62) u126 126),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2454,Z6968,Z2454,Z2454⟩,⟨(R Z3232 u64 64),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3579,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R (R Z5181 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u102 Z1971 102),Z6266,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2694,(R Z7200 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R Z384 u80 80),Z3783,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1221,(R (R Z5415 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2194,(R (R Z6532 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u117 Z2836 117),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4275 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1433 96),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2322,(R (R Z6838 u64 64) u128 128),Z2322,Z2322⟩,⟨Z2999,(R Z7588 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z915,(R (R Z4641 u62 62) u126 126),Z915,Z915⟩,⟨(R Z1738 u38 38),Z5966,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2485,Z7010,Z2485,Z2485⟩,⟨Z3331,(R (R Z7811 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7850 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4694,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6074,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2584,(R Z7068 u80 80),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z208 65),Z3637,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1132,(R (R Z5290 u62 62) u126 126),Z1132,Z1132⟩,⟨Z2040,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2040,Z2040⟩,⟨(R u53 Z2726 53),Z7273,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3829,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1299,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1299,Z1299⟩,⟨Z2234,Z6654,Z2234,Z2234⟩,⟨(R Z2906 u128 128),(R (R Z7444 u80 80) u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4366 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1499,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1499,Z1499⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,⟨Z3068,(R (R Z7681 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4727,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6142,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,(R Z7128 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3713,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1163,Z5331,Z1163,Z1163⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨(R u117 Z2747 117),(R Z7298 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3863,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1337 u94 94),Z5568,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,(R (R Z6700 u64 64) u128 128),Z2258,Z2258⟩,⟨(R u57 Z2929 57),(R Z7475 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4540 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),(R (R Z5821 u62 62) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2420 15),(R (R Z6936 u80 80) u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3101 u128 128),(R Z7739 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3548,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1957 102),Z6214,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2673,Z7185,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z345 4),Z3739,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1198,(R (R Z5401 u62 62) u126 126),Z1198,Z1198⟩,⟨Z2143,(R (R Z6490 u64 64) u128 128),Z2143,Z2143⟩,⟨(R u53 Z2807 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4184 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1396,(R Z5722 u103 103),Z1396,Z1396⟩,⟨(R Z2292 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2945 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z888,(R (R (R Z4582 u62 62) u106 106) u126 126),Z888,Z888⟩,⟨(R u65 Z1689 65),(R (R Z5858 u62 62) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R (R Z6981 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3237,Z7782,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3585,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1099,(R (R Z5192 u62 62) u126 126),Z1099,Z1099⟩,⟨(R u102 Z1975 102),(R (R Z6290 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2704,Z7218,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z396 1),Z3789,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1228 96),(R Z5428 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2207,Z2207⟩,⟨(R Z2857 u103 103),(R Z7415 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4306 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R Z5761 u106 106),Z1447,Z1447⟩,⟨Z2336,(R (R Z6862 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u57 Z3003 57),(R (R Z7617 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z928,Z4651,Z928,Z928⟩,⟨(R Z1762 u106 106),Z5982,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7022,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3351,(R (R Z7822 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R (R Z7832 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4667 u62 62) u126 126),Z941,Z941⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7031,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3594,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z5219 u91 91),Z1108,Z1108⟩,⟨Z1984,(R Z6302 u80 80),Z1984,Z1984⟩,⟨Z2710,Z7245,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z421 65),Z3799,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5466 u91 91) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R (R Z6597 u64 64) u128 128),Z2216,Z2216⟩,⟨Z2878,(R Z7428 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z4326 u91 91) u103 103),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1470,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1470,Z1470⟩,⟨Z2347,(R (R Z6877 u64 64) u128 128),Z2347,Z2347⟩,⟨(R u57 Z3014 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R (R Z4702 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R (R Z6097 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,(R Z7079 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3647,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,Z5297,Z1151,Z1151⟩,⟨(R Z2053 u38 38),Z6358,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2735 53),Z7280,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3835,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1311,(R (R (R Z5540 u62 62) u103 103) u126 126),Z1311,Z1311⟩,⟨Z2239,(R (R Z6672 u64 64) u128 128),Z2239,Z2239⟩,⟨(R Z2911 u128 128),(R Z7458 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4400,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5797,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2409,Z6913,Z2409,Z2409⟩,⟨Z3076,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5066,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),(R (R Z6166 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2659,Z7160,Z2659,Z2659⟩⟩,⟨⟨Z310,Z3722,Z310,Z310⟩,⟨Z1174,(R Z5375 u106 106),Z1174,Z1174⟩,⟨(R u57 Z2100 57),Z6431,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2752 117),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R (R Z5582 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2268,(R (R Z6710 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u121 Z2934 121),(R Z7481 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z833,(R (R (R Z4547 u62 62) u103 103) u126 126),Z833,Z833⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5835 u62 62) u126 126),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2439,(R Z6943 u80 80),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3568,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨(R u102 Z1964 102),(R (R Z6229 u64 64) u128 128),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2681,(R (R Z7192 u80 80) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3760,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1212,(R (R Z5406 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2154,Z6510,Z2154,Z2154⟩,⟨(R u53 Z2818 53),Z7389,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z611 15),Z4230,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1410,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1410,Z1410⟩,⟨Z2302,(R Z6808 u94 94),Z2302,Z2302⟩,⟨(R u57 Z2954 57),Z7531,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z901,Z4599,Z901,Z901⟩,⟨Z1706,(R (R Z5868 u62 62) u126 126),Z1706,Z1706⟩,⟨Z2469,(R Z6999 u94 94),Z2469,Z2469⟩,⟨(R Z3260 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,(R (R Z7841 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z4680,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1813 u103 103),(R (R Z6028 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3601,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5266 u62 62) u103 103) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1998,(R Z6322 u80 80),Z1998,Z1998⟩,⟨Z2716,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6630,Z2222,Z2222⟩,⟨(R Z2883 u64 64),(R (R Z7434 u80 80) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4350 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1484,(R Z5776 u106 106),Z1484,Z1484⟩,⟨(R u102 Z2376 102),Z6898,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u121 Z3028 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R (R Z4714 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z6110 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2609,Z7086,Z2609,Z2609⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3690,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1155,(R (R Z5310 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u102 Z2068 102),Z6382,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2739 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3841,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1322,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1322,Z1322⟩,⟨Z2243,Z6682,Z2243,Z2243⟩,⟨(R u57 Z2918 57),(R Z7465 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4413 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1566,(R (R Z5805 u62 62) u126 126),Z1566,Z1566⟩,⟨Z2413,(R Z6917 u80 80),Z2413,Z2413⟩,⟨Z3088,(R (R Z7726 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3538,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),Z5084,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6178,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2663,(R (R Z7171 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3729,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1179,Z5383,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2780 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R (R Z5709 u103 103) u106 106),Z1358,Z1358⟩,⟨Z2276,Z6724,Z2276,Z2276⟩,⟨(R u121 Z2938 121),(R Z7486 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4562 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z5841 u62 62) u126 126),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6957,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3575,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5174,Z1088,Z1088⟩,⟨(R u102 Z1968 102),Z6246,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2690,(R Z7197 u80 80),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),Z3776,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),(R (R Z5410 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2161,Z6526,Z2161,Z2161⟩,⟨(R u53 Z2822 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z619,(R (R Z4246 u62 62) u126 126),Z619,Z619⟩,⟨(R Z1420 u32 32),(R (R (R Z5741 u62 62) u103 103) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,Z6831,Z2319,Z2319⟩,⟨(R u121 Z2976 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z911,(R (R Z4613 u62 62) u126 126),Z911,Z911⟩,⟨(R Z1734 u38 38),Z5954,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2479 u64 64),Z7006,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3319,(R (R Z7802 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,Z7846,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z4686 u62 62) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1817 u103 103),Z6038,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2581,Z7050,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3620,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5275 u62 62) u106 106) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z6338 u80 80),Z2030,Z2030⟩,⟨(R u53 Z2722 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3826,Z440,Z440⟩,⟨(R Z1282 u91 91),(R (R (R Z5497 u62 62) u91 91) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2228,Z6646,Z2228,Z2228⟩,⟨Z2898,(R Z7441 u80 80),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z5781 u62 62) u106 106) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,(R Z6902 u80 80),Z2401,Z2401⟩,⟨(R Z3050 u91 91),Z7675,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u68 Z1008 68),(R (R Z4723 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,(R (R Z7106 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u102 Z264 102),Z3707,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1160,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1160,Z1160⟩,⟨Z2073,(R (R Z6400 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2743 117),(R (R Z7291 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3860,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1334,(R (R Z5557 u62 62) u126 126),Z1334,Z1334⟩,⟨Z2253,Z6694,Z2253,Z2253⟩,⟨(R u57 Z2926 57),(R Z7472 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4418,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1570 15),(R (R Z5812 u62 62) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2417 15),(R Z6933 u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3098,(R Z7733 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5113 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1952 102),Z6206,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2668,Z7179,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3735,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1186,(R (R Z5395 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2138,Z6484,Z2138,Z2138⟩,⟨(R u117 Z2786 117),Z7365,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4181 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1366,(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),Z1366,Z1366⟩,⟨(R Z2289 u106 106),Z6756,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2942 121),Z7493,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z877,(R Z4578 u106 106),Z877,Z877⟩,⟨(R u1 Z1663 1),(R (R Z5850 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2455,(R (R Z6970 u64 64) u128 128),Z2455,Z2455⟩,⟨(R Z3233 u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3581,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1094,(R (R Z5185 u62 62) u126 126),Z1094,Z1094⟩,⟨(R u102 Z1972 102),Z6270,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2697,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z387,Z3784,Z387,Z387⟩,⟨(R u96 Z1222 96),(R (R Z5417 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,(R Z6550 u94 94),Z2196,Z2196⟩,⟨(R u117 Z2843 117),(R Z7411 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4291,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1438 96),(R (R (R Z5750 u62 62) u103 103) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2325,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2325,Z2325⟩,⟨(R u57 Z3000 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z916,(R (R Z4642 u62 62) u126 126),Z916,Z916⟩,⟨Z1741,(R Z5970 u80 80),Z1741,Z1741⟩,⟨Z2491,Z7013,Z2491,Z2491⟩,⟨Z3337,(R (R Z7814 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R (R Z7851 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4696,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6078,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z7071 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3641,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,Z5292,Z1134,Z1134⟩,⟨Z2047,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2047,Z2047⟩,⟨(R u53 Z2728 53),Z7275,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3830,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1300,(R Z5507 u91 91),Z1300,Z1300⟩,⟨Z2235,Z6658,Z2235,Z2235⟩,⟨(R Z2907 u128 128),(R (R Z7450 u80 80) u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4378 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1505,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1505,Z1505⟩,⟨(R u15 Z2405 15),(R Z6907 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3072,Z7682,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4729 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6146,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z281,Z3716,Z281,Z281⟩,⟨Z1164,Z5333,Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z6416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2748 117),(R Z7301 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3866,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1338,(R (R Z5570 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2259,Z6702,Z2259,Z2259⟩,⟨(R u121 Z2930 121),(R Z7476 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z811,(R Z4542 u103 103),Z811,Z811⟩,⟨(R u96 Z1581 96),Z5822,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2421 15),(R Z6937 u80 80),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3102,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z5157,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1959 102),Z6218,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2677,Z7186,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3741,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z5402,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z6491 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u53 Z2808 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4189,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1397,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1397,Z1397⟩,⟨Z2293,(R (R Z6778 u64 64) u128 128),Z2293,Z2293⟩,⟨Z2946,(R (R Z7521 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z890,(R (R (R Z4583 u62 62) u106 106) u126 126),Z890,Z890⟩,⟨(R u65 Z1694 65),(R (R Z5860 u62 62) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6989,Z2461,Z2461⟩,⟨Z3256,(R (R Z7786 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3586,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5194,Z1101,Z1101⟩,⟨(R u102 Z1976 102),(R (R Z6292 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2705,Z7222,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z398 1),Z3791,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1231,Z1231⟩,⟨Z2210,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2210,Z2210⟩,⟨Z2859,(R Z7418 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4307 u62 62) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1450,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1450,Z1450⟩,⟨Z2342,Z6864,Z2342,Z2342⟩,⟨(R u57 Z3010 57),(R (R Z7622 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z932,Z4652,Z932,Z932⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R (R Z2506 u80 80) u128 128),Z7024,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35209 ok35209)

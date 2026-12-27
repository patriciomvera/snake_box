import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s29612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 12080578612) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 963882476215369804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 6789077437138304417806) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 11678031918) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 17046683744) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132620) (lf 1080990361923141728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 1153049058022850582) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 927837189676056622) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577667287) (lf 1022413882503069718) (lf 16577667287) (lf 16577667287)) (node (lf 17249067255) (lf 7231979464182001549372) (lf 17249067255) (lf 17249067255))) (node (node (lf 2080563215) (lf 117656670634070) (lf 2080563215) (lf 2080563215)) (node (lf 103916332548268) (lf 98962758172724) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280644) (lf 972878682836893752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863))) (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 12482936890) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 9371981929517390020684) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 7969840194643703595022) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 13825531982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 774706002963824670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714383) (lf 1022398488668962828) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 7010591500505180471332) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645284720644) (lf 98962757812231) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 66524279136309) (lf 1080958476085887020) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 1022425977399590938) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 1153042463503122492) (lf 3547567) (lf 3547567))) (node (node (lf 6509813785) (lf 95668115193886) (lf 6509813785) (lf 6509813785)) (node (lf 34638576148527) (lf 1080977167783411766) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 1022424880303865918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 13691191372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 1144027563506466894) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 6936804515414115024916) (lf 1974385) (lf 1974385))) (node (node (lf 81604190059559036492267526) (lf 983047) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1080961228892078224) (lf 837756398552432670) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118928) (lf 1022398488803180558) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 1153024870511509552) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 131950321729590) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 1135002771931168814) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832722075) (lf 1022413883576811558) (lf 14832722075) (lf 14832722075)) (node (lf 3260687) (lf 1153040265150922822) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 11543167020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650795946142) (lf 131948912345142) (lf 139650795946142) (lf 139650795946142)) (node (lf 132506789404841) (lf 972891875365814352) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 16107044948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 139646433427540) (lf 51132727140365) (lf 51132727140365)) (node (lf 9445818464107210014896) (lf 1153006177068728342) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 139277) (lf 810742499852582956) (lf 139277) (lf 139277)) (node (lf 31339638464533) (lf 963857188119035934) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1022399588717477908) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050138345532) (lf 8117414170323392626744) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14564139161) (lf 113256409186311) (lf 14564139161) (lf 14564139161)) (node (lf 855786745484361882) (lf 918833285667848244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2089119) (lf 1022435874480783408) (lf 2089119) (lf 2089119)) (lf 3244315)) (node (node (lf 88859811120682653817520134) (lf 11677728814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 1135009369000935482) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 1153003977374351372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 13690830902) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 112158239785036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033271307) (lf 12080701492) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155279) (lf 16912449636) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523139599) (lf 139646433427552) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023651) (lf 7969840201240773361690) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1035923580733145134) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 837764095133827116) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1022424877619511318) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067199) (lf 1153025970828460092) (lf 17249067199) (lf 17249067199))) (node (node (lf 34636696870935) (lf 8053850119) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150149804) (lf 9371981916323250487348) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731273252903) (lf 140749837197368) (lf 57731273252903) (lf 57731273252903)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 126456320278586) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 1135020364117213262) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 1153025967741452302) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 14362001415) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 9371729702649489375262) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434573) (lf 1022408384273760268) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 7969849213937586257956) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 1135006071070359604) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825639465) (lf 9371756733043346669614) (lf 3825639465) (lf 3825639465)) (node (lf 103972048137830297584074776) (lf 1044959918455324698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 7969930293024530235454) (lf 3227913) (lf 3227913))) (node (node (lf 794649) (lf 112160789856286) (lf 794649) (lf 794649)) (node (lf 69823216705583) (lf 8053751862) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 1044959920871243838) (lf 57731273498665) (lf 57731273498665)) (lf 3277113))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 117661569302606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 117655797940308) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 8117396136133673811988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96217938911371) (lf 16912449543) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959873587) (lf 918821191845249054) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022408384407977998) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 8117450194722365145136) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 1080959575597514798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1022424878693253158) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 1153040265822011472) (lf 3227925) (lf 3227925))) (node (node (lf 99517413531813) (lf 11543412780) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228325425) (lf 7600977394952135344186) (lf 4228325425) (lf 4228325425)) (node (lf 128108541313192) (lf 1044959922079203408) (lf 128108541313192) (lf 128108541313192)) (lf 3260741))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 14362083414) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1144031961552781398) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818463007429755056) (lf 6936804516513626652694) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 663569) (lf 94566926155820) (lf 663569) (lf 663569)) (node (lf 101716973740197) (lf 1134993975838244894) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 1022413882368851988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104127525053) (lf 8117423177522647384120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008776339) (lf 6443139077) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107771) (lf 927840484922605620) (lf 8389107771) (lf 8389107771)) (node (lf 139652339712158) (lf 140752723509296) (lf 139652339712158) (lf 139652339712158)) (lf 3244321)) (node (node (lf 1035920284480454790) (lf 11677925422) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 963872582892437562) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 7231952416195958210572) (lf 1941675) (lf 1941675)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 786486) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 112156897706060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 7010510423617259749390) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403029131) (lf 12482723845) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 138553901154406) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448519) (lf 1144040757645852772) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1153035864151556122) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1144009971924451374) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 927836086876094508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1022438071759241238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291885296) (lf 1153030368875036732) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 105014032031887) (lf 8926462052) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 102260219002934) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 1022424880169648188) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1035941170838765646) (lf 14027399365) (lf 14027399365)) (node (lf 17114734831) (lf 1153035863346249742) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 1089636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 9371756724247253647390) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 1022421578413490188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 1153025969352065062) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 113258623778870) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94300641405253634983526424) (lf 1144009971319881774) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564376728) (lf 1022418281489170468) (lf 14564376728) (lf 14564376728)) (node (lf 3178765) (lf 1153042463637340222) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 10603986974) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 1080981565829988406) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642341) (lf 1022438074846249028) (lf 66528037642341) (lf 66528037642341)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 131955220676686) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 139646433230932) (lf 1663171) (lf 1663171)) (node (lf 141303419347153) (lf 7674701299961603538964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600842263877932630150) (lf 17046683655) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 927828392710619166) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1022421578547707918) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466033208) (lf 8117540266714912718896) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 466969) (lf 1080966174076698682) (lf 466969) (lf 466969)) (node (lf 103916399648923) (lf 98962489393204) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 1022438072832983078) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162391) (lf 1153042465382170712) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 131952938975276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499769) (lf 927843783457488954) (lf 499769) (lf 499769)) (node (lf 893027) (lf 140751984681048) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 14362280022) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 8855473100950141190230) (lf 130306960662733) (lf 130306960662733)) (node (lf 958515) (lf 8560117995003019984918) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 94566926450732) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 1144001175227236382) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 1022425976996937748) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060608667254972) (lf 8117450199120411656248) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12550660251) (lf 6711574535) (lf 12550660251) (lf 12550660251)) (node (lf 4094074925) (lf 963869282075836468) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 846777893270290488) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195173)) (node (node (lf 3288670247) (lf 112162266251316) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 1144016568390025274) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 1153030365653811212) (lf 1859787) (lf 1859787)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 16912449590) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 1144026463994642508) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 6936804512115580141582) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 13691297868) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 1135033558257041510) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 7010555471708161441828) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 927840488210939956) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1135001672419541036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1022408385213284378) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249042672) (lf 8117540273311982485564) (lf 17249042672) (lf 17249042672))) (node (node (lf 10671546511) (lf 1135039056419192944) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 112156629106742) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 1022438074309378108) (lf 135805189808295) (lf 135805189808295)) (lf 3473717))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 13690994764) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 9298194954321929224270) (lf 15638077641) (lf 15638077641)) (node (lf 16040911055) (lf 1153003977911222292) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 15436144742) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 1134993975837900830) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 1022435872064864268) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 1153022671488221232) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 6442893319) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 927837186387722286) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810643) (lf 1022435873675477028) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 1153040265016705092) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 10604183582) (lf 12013854883) (lf 12013854883)) (node (lf 105015844126878) (lf 131948912312374) (lf 105015844126878) (lf 105015844126878)) (node (lf 108807456308923179341512744) (lf 1022435875957178438) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408193))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 14362001492) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 1144040757645852756) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 1153042460818767892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140973581) (lf 86867055984645) (lf 1140973581) (lf 1140973581)) (node (lf 837768498751226002) (lf 1035914782559600670) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51132995624981) (lf 1022435872199081998) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 7010609525898806263864) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 112159112331340) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221098) (lf 7600896326860307644468) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2089175) (lf 1022420481317765168) (lf 2089175) (lf 2089175)) (lf 3293463)) (node (node (lf 30239724199971) (lf 11677384750) (lf 30239724199971) (lf 30239724199971)) (node (lf 1597507) (lf 9371873833230728282170) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 140753059471464) (lf 909355) (lf 909355)) (lf 3375437))) (node (node (node (lf 1384601) (lf 10603446279) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 15435874400) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 1144031961552978006) (lf 130306960629901) (lf 130306960629901)) (node (lf 811091) (lf 1153035863883120662) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 810743599364210734) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 783720899605282860) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 1044959918052671508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529086) (lf 8117540271112959230008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 138547391594580) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 1144013269855010868) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 1022425979412856888) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 3825541157) (lf 12080382004) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 927853679867445324) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 1153042460281896972) (lf 7584194661) (lf 7584194661)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 138550545711156) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 112156629172300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 7010438366023221690382) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 11678048302) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 15435874404) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1135033558256894048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 7969786158045244817434) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 95666437783598) (lf 5570256915) (lf 5570256915)) (node (lf 9002839869819446395028) (lf 94563637575724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384919) (lf 1022418280549646358) (lf 14564384919) (lf 14564384919)) (node (lf 141304358953151) (lf 7674701321951836094524) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4228112407) (lf 117655797940231) (lf 4228112407) (lf 4228112407)) (node (lf 1135011022429913260) (lf 98964100350004) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 990893079735795768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375405))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 117660227125306) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 9372026965513663807564) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 8117414147233648443406) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 1089620) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 774706003769131038) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1022399588180606988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 7231952429390097743908) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655849) (lf 1135001672419639340) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769369) (lf 1022431474957811738) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 1153049060572987452) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 98966650126366) (lf 253969) (lf 253969)) (node (lf 34638576148511) (lf 1135020364117164086) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 1022431477373730878) (lf 1908841) (lf 1908841)) (lf 3473719))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 138552156323916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 117654187327572) (lf 13893214411) (lf 13893214411)) (node (lf 62129454063665) (lf 7010591491709087449108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370651179753903570950) (lf 1106040) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 9371783745845017919518) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1022399588314824718) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986667575) (lf 7969849220534656024624) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 8926462006) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 1144009971320127534) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728667) (lf 1022418281623388198) (lf 1728667) (lf 1728667)) (node (lf 3326223) (lf 1153042464174211142) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414891845003001860) (lf 102266124582956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228358201) (lf 1135033558256894006) (lf 4228358201) (lf 4228358201)) (node (lf 131957033582792) (lf 1022435876628267088) (lf 131957033582792) (lf 131957033582792)) (lf 3178821))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 983124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 117654455844950) (lf 51132458639373) (lf 51132458639373)) (node (lf 8892402629997261095088) (lf 6789194535126662774806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473613) (lf 94566925910060) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 963857189729648670) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 1022401787740766228) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 1153024871048380472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 113258624122958) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7896125296833490157620) (lf 1548349) (lf 1548349)) (node (lf 17114521807) (lf 1022438073504071728) (lf 17114521807) (lf 17114521807)) (lf 3277083)) (node (node (lf 88859811120685952419553286) (lf 11677761582) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 1144016568389894202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 6789140486433576091660) (lf 1958125) (lf 1958125)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 13825065014) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1135019264605585484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 7969687072256372719630) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812062219) (lf 1089590) (lf 1812062219) (lf 1812062219)) (node (lf 131404458762415) (lf 17046683748) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 1144052852273938528) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 1153024869035114522) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1080959577006932014) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 9371783753541599313964) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430036119) (lf 1022425977131155478) (lf 14430036119) (lf 14430036119)) (node (lf 17114783935) (lf 7969876248729490063420) (lf 17114783935) (lf 17114783935))) (node (node (lf 87421577519247) (lf 126452763508836) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 1144013269855305780) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 140752723574840) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 131953878499386) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 963883576398102606) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 1153029266276384782) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270329483268) (lf 14362402902) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 810734797969588254) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 1022413881831981068) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852433461) (lf 8560262117887677497380) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966248267908) (lf 1144013270325116980) (lf 98966248267908) (lf 98966248267908)) (node (lf 8120639541) (lf 837765192095285294) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297449857048) (lf 140752723329050) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 8117504245614475083838) (lf 3260681) (lf 3260681))) (node (node (lf 794641) (lf 113260301500446) (lf 794641) (lf 794641)) (node (lf 69823216672815) (lf 138546787287094) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642343) (lf 1022425980218163268) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 13825212494) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 1144031961552699476) (lf 13893198019) (lf 13893198019)) (node (lf 141303419363537) (lf 1153022669609173012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113811198828687) (lf 16912539772) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691405347) (lf 927828390294700062) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 1022413881966198798) (lf 5704933395) (lf 5704933395)) (node (lf 66527500640313) (lf 1153029268558086192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 204821) (lf 102263507550266) (lf 204821) (lf 204821)) (node (lf 94905178124557991190806554) (lf 1135002771931267118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767885) (lf 1022425978204897318) (lf 53332555767885) (lf 53332555767885)) (node (lf 3277077) (lf 1153042464845299792) (lf 3277077) (lf 3277077))) (node (node (lf 6641602578041397330052) (lf 117659287601196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516153) (lf 7896125300132025040954) (lf 516153) (lf 516153)) (node (lf 1080992019110232232) (lf 140752723771472) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3293509))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 14362116182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 1035945568885309526) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 7010591492808599076886) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 94567060373548) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 1144001175227203614) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 1022418280415428628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153060609204256988) (lf 8560145035292481929272) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10671579283) (lf 8926265428) (lf 10671579283) (lf 10671579283)) (node (lf 33539064504365) (lf 7896134304032744914996) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321753) (lf 140749300523056) (lf 6510321753) (lf 6510321753)) (lf 3277089)) (node (node (lf 1035923583015338118) (lf 139649654702126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 102261293056058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 8117414146134136815628) (lf 1958115) (lf 1958115)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 15637815465) (lf 819254) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 1035940071327137868) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 1153012773601722382) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 12483338298) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 139653412798566) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 138546787582052) (lf 114912858267791) (lf 114912858267791)) (node (lf 1728691) (lf 1153042461221421082) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 98964972421172) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 963864884029325356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 7969930291925018607676) (lf 17249059068) (lf 17249059068))) (node (node (lf 10671579279) (lf 138547391594596) (lf 10671579279) (lf 10671579279)) (node (lf 8523341883) (lf 102261024309302) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 1022425979681292348) (lf 135805324288167) (lf 135805324288167)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 113263388508236) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1080977167783559246) (lf 14564270277) (lf 14564270277)) (node (lf 16175194319) (lf 1153040261392826382) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 819207) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849709) (lf 86867056181278) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 1022424876948422668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7010591507102250238000) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 8926167094) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 837765194645454894) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 1022420480512458788) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 10604019742) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 117655797940278) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227529) (lf 1044959921273897028) (lf 62129454227529) (lf 62129454227529)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 13825409102) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 138546787418196) (lf 1663115) (lf 1663115)) (node (lf 141303419347121) (lf 7969849205141493235732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7600842271574581174406) (lf 17046757502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 9371873817837565493278) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076883) (lf 1022424877082640398) (lf 51133264076883) (lf 51133264076883)) (node (lf 1024123) (lf 1153040263674527792) (lf 1024123) (lf 1024123))) (node (node (lf 729113) (lf 102263507845178) (lf 729113) (lf 729113)) (node (lf 103916399583387) (lf 1035926877187260468) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 1044959919260631078) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 1153049062720471132) (lf 3211543) (lf 3211543))) (node (node (lf 810742502202318980) (lf 11543707692) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 499761) (lf 7896134307331279798330) (lf 499761) (lf 499761)) (node (lf 1007725) (lf 140752723837016) (lf 1007725) (lf 1007725)) (lf 3227975))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1035945570093285462) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7969840199041750106134) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 11879456909) (lf 11879456909)) (node (lf 134702859493557) (lf 1035914783767707678) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 1022431474555158548) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139544861982818492) (lf 1153029269094957112) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12550627475) (lf 131950321729620) (lf 12550627475) (lf 12550627475)) (node (lf 8389107765) (lf 98962758074420) (lf 8389107765) (lf 8389107765)) (node (lf 827491) (lf 855785090914435128) (lf 827491) (lf 827491)) (lf 3227941)) (node (node (lf 3825541159) (lf 113261777895476) (lf 3825541159) (lf 3825541159)) (node (lf 109964384813188) (lf 1144016568390189114) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859755) (lf 1153035863212032012) (lf 1859755) (lf 1859755)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 17046683702) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1035940071327170636) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 7010591488410552565774) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 13691314252) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 16912449656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893198023) (lf 1144040757646000230) (lf 13893198023) (lf 13893198023)) (node (lf 8121131109) (lf 7231916400593078714404) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801155093) (lf 98964972666932) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1144008871808499756) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022413882771505178) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 8560262131081817030716) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 138547391594616) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 1135019264605519926) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 1044959920737026108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869))) (node (node (node (lf 565253) (lf 3506545) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 13691027532) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 9371981930616901648462) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 1153006176934510612) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 16107217008) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 1144001175226859550) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579145) (lf 1022438071088152588) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800663) (lf 7231970450385677025328) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 9060483126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 7896134300734210031662) (lf 12416516248) (lf 12416516248)) (node (lf 1810635) (lf 1022438072698765348) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 1153042464039993412) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 138546787385398) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751456828358694338600) (lf 1022438074980466758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440961))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 786516) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688525) (lf 1135039055815114836) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789224625) (lf 1153049057888632852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 139279) (lf 86870345056286) (lf 139279) (lf 139279)) (node (lf 1482805) (lf 1080950779504394270) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1022438071222370318) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347548) (lf 7231970454783723536440) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877015) (lf 1080976069681348684) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221082) (lf 837768492375031860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1761439) (lf 1022421580829409328) (lf 1761439) (lf 1761439)) (lf 3326231)) (node (node (lf 56628540203047) (lf 113261375242286) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 963872580610719802) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051)) (lf 3457357))) (node (node (node (lf 1646745) (lf 10604306462) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 16107044960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 126450683117664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 8117540252421261557782) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 95666437537838) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 9371729710346070769708) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 140752723279892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832141374) (lf 8560262128882793775160) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2080595991) (lf 139646903238740) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021045) (lf 963869282746941492) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1022431476971077688) (lf 1859747) (lf 1859747)) (lf 3211559)) (node (node (lf 7046766629) (lf 12080414772) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 927853680135880780) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533805) (lf 1153049057351761932) (lf 8389533805) (lf 8389533805)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 139650057355316) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 112156897607756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 1153003977508569102) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812045835) (lf 12080685108) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 16107044964) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 1144040757645852768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 1153018271965249562) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 95666572001326) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 94564442882092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022420479572934678) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067247) (lf 7969849227131725791292) (lf 17249067247) (lf 17249067247))) (node (node (lf 4228112399) (lf 1135024762163740679) (lf 4228112399) (lf 4228112399)) (node (lf 138551150198964) (lf 1144013269855109172) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 1022438074040942648) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391789))) (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 12483035194) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 963883575726997582) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 1153024868229808142) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 1106004) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 9371720695450234617886) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 8117396144929766834212) (lf 8389566517) (lf 8389566517))) (node (node (lf 83572884127876) (lf 1080962875541815348) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655833) (lf 1144008871808598060) (lf 3825655833) (lf 3825655833)) (node (lf 103971162662587912732344344) (lf 1022435873004388378) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 7674728344649111994430) (lf 3178761) (lf 3178761))) (node (node (lf 6509813777) (lf 10603642910) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705591) (lf 117653516222518) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243941) (lf 972881979761164350) (lf 62129454243941) (lf 62129454243941)) (lf 3522871))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 139651667968076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 117654455763028) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 7231952420594004721684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 16912449541) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 7600977379558972555294) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 1022401787338113038) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783975) (lf 8117423173124600873008) (lf 17114783975) (lf 17114783975))) (node (node (lf 204823) (lf 138547391594550) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665770) (lf 963865984212058158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 1022420480646676518) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 1153049061244076102) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044227608580) (lf 112161729380396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228358193) (lf 1135039055815114806) (lf 4228358193) (lf 4228358193)) (node (lf 131957033582760) (lf 972891876976427088) (lf 131957033582760) (lf 131957033582760)) (lf 3195205))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 16912449620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 1080981565830070358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9445818464107209818288) (lf 7969786155846221561878) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957261) (lf 837764097616855084) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9298122870339612098590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1022407285298987028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304224653501) (lf 7674701319752812838968) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10404224882845061103626) (lf 1135020364117164039) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124085) (lf 918833286473154612) (lf 4094124085) (lf 4094124085)) (node (lf 17114521759) (lf 1044959919931719728) (lf 17114521759) (lf 17114521759)) (lf 3178785)) (node (node (lf 783718705347707014) (lf 126455514972206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 963872581281824826) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 7231916387398939181068) (lf 1941731) (lf 1941731)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 688182) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 963882476886474828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517101) (lf 1153006176531857422) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033287691) (lf 442375) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 131956831289446) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920481182758551622) (lf 126451891093604) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023603) (lf 7969849208440028119066) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 95666438078510) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 918828887621337132) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 1022431474689376278) (lf 16577650839) (lf 16577650839)) (node (lf 1153061708850118846) (lf 1153029269363392572) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 105014032031895) (lf 126452897726564) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 140749837393976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 12483231802) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 963883578008715342) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 8117459183229922230286) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743115) (lf 1089632) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 7896017198347805163550) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1022418279878557708) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549813) (lf 1153018272770555942) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 102263507337270) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 95663954509870) (lf 8120639529) (lf 8120639529)) (node (lf 14564376776) (lf 1022408385884373028) (lf 14564376776) (lf 14564376776)) (node (lf 3293449) (lf 8117540274411494113342) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471254298640) (lf 10603888670) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 69823216672799) (lf 139646433132598) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243913) (lf 1022431477776384068) (lf 62129454243913) (lf 62129454243913)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 103915728511147) (lf 13825245262) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 6711672916) (lf 1695947) (lf 1695947)) (node (lf 141303419363505) (lf 7010609506107596963860) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6420178585566483398790) (lf 17046683653) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959840787) (lf 927828391100006430) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 1022418280012775438) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 1153030368069730352) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 963872583764852794) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 1144009971320258606) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725987057749) (lf 1022431475763118118) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293461) (lf 1153049061915164752) (lf 3293461) (lf 3293461))) (node (node (lf 774711505958748292) (lf 11543511084) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 516145) (lf 918836585008037946) (lf 516145) (lf 516145)) (node (lf 131957033337000) (lf 1022438076188426328) (lf 131957033337000) (lf 131957033337000)) (lf 3342661))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1080981565830103126) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 7674674279463350894614) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 94566926286892) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 1035914782559731742) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400518164) (lf 1022420479438716948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153060609204256956) (lf 1153025970560024632) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 102815008776331) (lf 6443139079) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 927840485727911988) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 846777891659677752) (lf 6510321745) (lf 6510321745)) (lf 3326241)) (node (node (lf 1384489) (lf 12080037940) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1135009369001033786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 1153024868095590412) (lf 1958091) (lf 1958091)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 16107044918) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 1080976068271931468) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 7969786151448175050766) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 12482723847) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 16107110512) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 139646433427556) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 1153049058291286042) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 94564443127852) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 140752723296278) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304291885296) (lf 8117504244514963456060) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12819095707) (lf 139646903238756) (lf 12819095707) (lf 12819095707)) (node (lf 4228309039) (lf 1135009369000722486) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 1022431477239513148) (lf 128108608413863) (lf 128108608413863)) (lf 3391797))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 13690896460) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 113257751511118) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 1153042460416114702) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 1106020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 86867861487646) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461298454544) (lf 1022425976460066828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 7231952435987167510576) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 117656670355510) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614568) (lf 9371783754641110941742) (lf 12416614568) (lf 12416614568)) (node (lf 119311374549144) (lf 1022424878559035428) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244301) (lf 8117540277710028996676) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 126454441230366) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 1135024762163740726) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738633) (lf 140752723673156) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 204817) (lf 3539321) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 138552290541646) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 139646433263700) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 1153035863748902932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574514024582) (lf 86870344515614) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 963857187447930910) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1022425976594284558) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 1153042462697816112) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 1144013269854765108) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913244364) (lf 140752723427366) (lf 16913244364) (lf 16913244364)) (lf 3227927)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 927843784262795322) (lf 466993) (lf 466993)) (node (lf 892971) (lf 1044959922884509788) (lf 892971) (lf 892971)) (lf 3260743))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 61026184060967) (lf 139652339056726) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 9371981935014948159574) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1153024868766679062) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1144008872278605868) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9372026940224896368670) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1022435872601735188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 8117459206319666413624) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 8926462036) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 1035926877187506228) (lf 8389107757) (lf 8389107757)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875)) (lf 3260709)) (node (node (lf 7046766631) (lf 12080283700) (lf 7046766631) (lf 7046766631)) (node (lf 112163408068740) (lf 9372080998813587701818) (lf 112163408068740) (lf 112163408068740)) (node (lf 1663147) (lf 8117540246923703418892) (lf 1663147) (lf 1663147)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 3020251147) (lf 112162668904506) (lf 3020251147) (lf 3020251147)) (node (lf 5436416069) (lf 112158239916108) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 8117396132835138928654) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 13825064965) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 17046683768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893197967) (lf 124807724097604) (lf 13893197967) (lf 13893197967)) (node (lf 8121131093) (lf 1153018272636338212) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836929063844724740) (lf 963869285229969460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 963864884700430380) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 1022420479841370138) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 1153040264479834172) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 139646903238776) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 113255335444534) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 140752723607612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 126457528238156) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 9298239990318203011150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718383) (lf 6789140490831622602772) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603766799) (lf 16107233392) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080961229026328720) (lf 837756397747126302) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360118984) (lf 1044959917515800588) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523800631) (lf 7969840213335401267248) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191877664902) (lf 8926298166) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 8486430111093989425198) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810587) (lf 1044959919126413348) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 1153049061109858372) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 139648580960286) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044446) (lf 139646433230902) (lf 139650796044446) (lf 139650796044446)) (node (lf 108807751488355205487591464) (lf 1044959921408114758) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473729))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 819284) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 1144046255204073556) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303419117745) (lf 6789095455934860443670) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473615) (lf 1144001175697211422) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 86869472346142) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1044959917650018318) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020088513050675347516) (lf 7674692312553558081592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393365) (lf 112159112495180) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844155546) (lf 837768493180338228) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2089167) (lf 1022424879364341808) (lf 2089167) (lf 2089167)) (lf 3162395)) (node (node (lf 88858040197222780681601030) (lf 11677630510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 102261024522298) (lf 13356277955) (lf 13356277955)) (node (lf 1007659) (lf 1152999579327774732) (lf 1007659) (lf 1007659)) (lf 3490125))) (node (node (node (lf 1646761) (lf 11543814188) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 983136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 131948912345184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1153040261929697302) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 810742496564248620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384979) (lf 1022401787874983958) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884832075838) (lf 1153040264211398712) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2080595983) (lf 117654187327495) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021037) (lf 963869284357554228) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328477483045) (lf 972878681226281016) (lf 64328477483045) (lf 64328477483045)) (lf 3227943)) (node (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 927853681478058060) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 1153002877996924942) (lf 7584194637) (lf 7584194637)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 12482723894) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 1035940071327039564) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 6789095451536813932558) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885787659) (lf 12080021511) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 983140) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 138546787582048) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7010591495007622332442) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 95666437914670) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1135001672419295276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 1022421579084578838) (lf 14430134423) (lf 14430134423)) (node (lf 141304358887615) (lf 8117423179721670639676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 17044242358287) (lf 8926462048) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 1144013269855141940) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 12483067962) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 113256140800078) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 7969849201842958352398) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 14362001413) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 783713203023888414) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 1022407284762116108) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564565) (lf 1153022670682914852) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 98964972961844) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639543) (lf 1144008871808794668) (lf 8120639543) (lf 8120639543)) (node (lf 103972048106303450790821912) (lf 1022438072027676698) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 1153030369009254462) (lf 3211529) (lf 3211529))) (node (node (lf 794655) (lf 102265185058846) (lf 794655) (lf 794655)) (node (lf 34638576082975) (lf 6443139126) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755045) (lf 1022435875420307518) (lf 66527500755045) (lf 66527500755045)) (lf 3178809))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 13825114190) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 1035945568885194836) (lf 1679563) (lf 1679563)) (node (lf 13577312605488510992432) (lf 7969822183543728963604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96217938927759) (lf 16912523388) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959857203) (lf 918821191039942686) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022407284896333838) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1153025970023153712) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 139646903238710) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 963865985822670894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120960373571738) (lf 1022421580158320678) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195157) (lf 8117540284307098763344) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 113261241024556) (lf 99517413499043) (lf 99517413499043)) (node (lf 516157) (lf 139646433427510) (lf 516157) (lf 516157)) (node (lf 1080992019110232232) (lf 1022438075651555408) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227973))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 17046683732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1135024762163822678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9445818464106941382832) (lf 1153018271696814102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 401425) (lf 918828890909671468) (lf 401425) (lf 401425)) (node (lf 93091568025198314593337364) (lf 1080950779504492574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1022408384810631188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224522429) (lf 7969849224932702535736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1270031589404983306) (lf 117656670355540) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4094124077) (lf 9371864822732938641460) (lf 4094124077) (lf 4094124077)) (node (lf 17114456223) (lf 140749300326448) (lf 17114456223) (lf 17114456223)) (lf 3211553)) (node (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 963872581550260282) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 14362001462) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 963882478497087564) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177933) (lf 1153011674090078222) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 1105974) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 15436021862) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 1135033558256894052) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 1153030366593335322) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1144009971790233646) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 918828888426643500) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1022435872735952918) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304359002353) (lf 8117459208518689669180) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10671579287) (lf 131950321729636) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 927843783054671926) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1022421581634715708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260721))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 138550948364346) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 113256409333838) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 1153030365788028942) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552835723) (lf 1106016) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 810734802398773278) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192781) (lf 1022420478901846028) (lf 62128917192781) (lf 62128917192781)) (node (lf 16913440948) (lf 1153022670817132582) (lf 16913440948) (lf 16913440948))) (node (node (lf 47832447049751) (lf 112159112134710) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 1135002771930923054) (lf 8120639513) (lf 8120639513)) (node (lf 119311374549144) (lf 1022413883442593828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326217) (lf 1153040264614051902) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 117658348077086) (lf 2617548835) (lf 2617548835)) (node (lf 69823216607263) (lf 117654187327542) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500754985) (lf 1022435875822960708) (lf 66527500754985) (lf 66527500754985)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 126457662455886) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 126450683084884) (lf 13893197963) (lf 13893197963)) (node (lf 132507191877809) (lf 1153024868632461332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600770206283894702214) (lf 17046741118) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 927828391368441886) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 1022420479036063758) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164280) (lf 1153035865627951152) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 102263507681338) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 1144009971320422446) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057741) (lf 1022435873809694758) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326229) (lf 8560280160873489334360) (lf 3326229) (lf 3326229))) (node (node (lf 810740302977712260) (lf 11543543852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4094107697) (lf 918836586618650682) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 1044959922616074328) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 131955757547606) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 117655798054998) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 7969822184643240591382) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 1080958477495304236) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 86869472477214) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022424877485293588) (lf 1761367) (lf 1761367)) (node (lf 1153060609204125884) (lf 7969876246530466807864) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10671579275) (lf 8926298196) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860077) (lf 9371873829932193398836) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 1022420481854636088) (lf 6510288977) (lf 6510288977)) (lf 3178789)) (node (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 1144016568389992506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958059) (lf 1153029266142167052) (lf 1958059) (lf 1958059)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 983094) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1135019264605683788) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 1153018271159943182) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 12483354682) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 138554572243056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448463) (lf 9372026979807314968678) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 918833288956182580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 94566053740588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 1022407285701640218) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059056) (lf 1153035866433257532) (lf 17249059056) (lf 17249059056))) (node (node (lf 105014031999119) (lf 126452763656294) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 1144016568389681206) (lf 4228309023) (lf 4228309023)) (node (lf 131407143297191) (lf 1022435875286089788) (lf 131407143297191) (lf 131407143297191)) (lf 3424565))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 33538124898317) (lf 117661435084876) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564335817) (lf 1144027563506270286) (lf 14564335817) (lf 14564335817)) (node (lf 17114718439) (lf 1153049057485979662) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 15435874311) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 86869472100382) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 1022431474018287628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147447) (lf 7969822198936891752496) (lf 8121147447) (lf 8121147447))) (node (node (lf 711652314142883974) (lf 8926265398) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416614552) (lf 918829987938271278) (lf 12416614552) (lf 12416614552)) (node (lf 14564262040) (lf 1022431475628900388) (lf 14564262040) (lf 14564262040)) (node (lf 3260685) (lf 8560262135479863541828) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 131951999451166) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 6711672886) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738601) (lf 1022431477910601798) (lf 66527500738601) (lf 66527500738601)) (lf 3375425))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 139651802185806) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 1135033558256894036) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419314385) (lf 8560262109091584475156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 837756401035460638) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 86867861733406) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1022431474152505358) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 1153049059767681072) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 1144016568860000314) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 7527109350565335220276) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761487) (lf 1022418282294476848) (lf 1761487) (lf 1761487)) (lf 3277079)) (node (node (lf 30239724216359) (lf 139649520484396) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441185969646010416) (lf 927843785873408058) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909411) (lf 140752723869788) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 1646737) (lf 10604290078) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 819296) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 9372026971011221946454) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 1153030366324899862) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1144008872412823596) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1134993975838441502) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 1022438071625023508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 1153035866164822072) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 837756402512576650) (lf 8053751815) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 98964100251700) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 3288670245) (lf 117659824472116) (lf 3288670245) (lf 3288670245)) (node (lf 112163609419908) (lf 927853679062138956) (lf 112163609419908) (lf 112163609419908)) (node (lf 1071986468854513834) (lf 8560262104693537964044) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 113262180548666) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1035940072535146572) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 1153022669206519822) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 13825064967) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 1022395190134030348) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 6936804524210208047140) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981044251920580612) (lf 98964972798004) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772813353) (lf 963864886311043116) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865689) (lf 1022424877887946778) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 8560280145480326545468) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 94568603549726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 113256140750902) (lf 8523341855) (lf 8523341855)) (node (lf 8781695141208057757862) (lf 140750105829436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 131955086458956) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9372026966613175435342) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1153018271562596372) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863667727) (lf 1089656) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026295952) (lf 7896044219945569435678) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 941365585509941392) (lf 140752723214348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 8117414165925346115632) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 126452763508790) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 9298086850338686091310) (lf 1531963) (lf 1531963)) (node (lf 14832787611) (lf 140752723410980) (lf 14832787611) (lf 14832787611)) (node (lf 3244303) (lf 1153035867104346182) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196232862) (lf 126450683117622) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108807751488355205353373736) (lf 140752723689542) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 15435874388) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 138546787582036) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014928) (lf 7010456384819777716246) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957263) (lf 783720902088310828) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 1134993975838146590) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 140752723230734) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020088513050675216444) (lf 7969840217733447778360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 14563877013) (lf 14563877013)) (node (lf 846779546229620890) (lf 9371783757939645825076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1695903) (lf 1022431476434206768) (lf 1695903) (lf 1695903)) (lf 3195163)) (node (node (lf 88859811084653856798556166) (lf 117659421818926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 102262635135034) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 1153002877862707212) (lf 614443) (lf 614443)) (lf 3457359))) (node (node (node (lf 7379454317793767374980) (lf 11543830572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 16912449632) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 138546787418208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 1153042460952985622) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 810742497369554988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384967) (lf 1022408384944848918) (lf 14564384967) (lf 14564384967)) (node (lf 14093884496544902529086) (lf 1153042463234687032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112411) (lf 117654455762951) (lf 4228112411) (lf 4228112411)) (node (lf 139100905971885) (lf 9371909858729212428340) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 1022435875017654328) (lf 57731139018789) (lf 57731139018789)) (lf 3260711)) (node (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 9371873843126332932172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 5682272792713718054926) (lf 7584194605) (lf 7584194605)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p29612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c01181cea14b26ec0d38a7ea14718cc25c8664902f0e947eb87b30f82205a84ec5750c4e1b0484e50a18d4240ae10f8869875221a242ed02b10b9427e2d18660a13b076c2c648698c561eae36988688e471c8c3d5509b8d42180436ec6d30db91e1e41c8786a1330e641ce88faa12f087c81a46df8da61b7a7b6c21f1ed9093612685f69f9f18bc33048698dba3f3c43447df90721f7a84ac39d072623f2849c8670e420f5a7fec6d31ffa1b72848c2c705c9205e43a8ffa8f330b9440b88390f31423e10d83672069423601e80410566088c1325077854a41da845c2c5063a0c42844c5ef0cc93e2e7c5867e8f1321ac3c4508783de354a835d06b00c14216141828906c1420e030906b01554206318870ca0ff00f402086610bde099283ec62f0b3941ee7c287b6a0f3152c7bf5077843209ea83ac839102d1ca6423872900c11db63f381ad0f6a1db225ac4b520af415c030505980c241640df5073902a213c430507182b201fa142c28503cd41be3fc875190ae1d4241fc85f107e19fa831c1ad20c61d52836c7fb0e8f21643a3506ba0be1c9a834c0fb02653f160ad81368e673f143995067862621bc3d0c84f0f41210642788410cfd1e5642f87948ffb211c3fe473b90ae1cea832c1ad0ffa418e4238768a0c30e4c1cc8b94a0bf2164399505d8e6621643a9505b80c2070482cc7710e4d14ae295872b80c21cac3ff50578e52211c3f15055809a0a823b9c8470ee5414e078807e9ebf3d7c1eb505182c201fa827c2b30c6a0a72826c1f7037d412e81285470bee13442678229044a00c2824c60906ea1b827fcc63d1ff1411e36286370e19411636b83a510191fce42787f2a08703dc03f50418f821eca81fc7a3103f20e440f4fd78dae0e947eb503d854a09f281dc6d705920e8c1a2486990d21eac37cc6d50df219dc1a2503990d621a437b50379f0a216a81ac6d7071a3f5a819c07d058140c6376868706b140be7f585f6a05b17fc7ed502b90be201a7e6c5751f9940a61cf9016a04f1ae431186f6a04b17c434785468b170ff42c5502384220cf27f8c62b0df93d6e7ac835f1eb60b547f850218c1a1c5a3aec8570eb9407e39580609eb317d411882331eb140762ca85c88e471c8c3c1501b8c3a1bda415c82b0bc14066308844d089d405e36986bb0df5402e80583588e3b1c7442e501589521922809c22d0bed404634683608dfb1b5437e500f846605d41af500d8c521bf2805c6870de5402642e885f0f71401e3198fb6901b1af437d471f8e3e2032802c10d027d400e30e90018d7a1bda298c17106bd14b628a84f6857b14b403d853085770af403a82ba9fff18ac36a86bd07561be2227c6330bed112e227844b00613ff67ec8ffb8daa1ae431186f88b1f15d42c74ff987661c327fbc5770af6079a413c723104e17827fac5e110b621ac4134ff38c22126c13182b303cd3fc616b84531fe1027e04f81731fe311440184449889211140184fef86fa18541314fed8556191a40ec81d10dd3fae2bc857b00613fa635d86f68fb720e43ed4fe782d205b40184fe58c8e217442f88329fc73d744184fe18c2e3eda7efc61d1fbb1b5437c4fdb855619227eccfcf10d11bfe36a82190dfd2076427881c9f9b0ff42c746ff873a0a9437f8fcd04f53f5e16483449fab087c164834a9fa7132427a46f78daa1bda7e8c86910d61f627e7c86b10b51e3641c878c9f9b1e3441c88709f9701440f2863b1f2d1cae417872a9f930f7420543078082080c0d881ce85fb0bf434383069f8f0144102828503c902c601e825701613f1642c87668217042c08486949f870b3c1ac44fd89fa140434a4fc1807e057403f4fab8b2a10bc7d54fbf8aee165c2fb4fbd8362073224dc2050406098a1efc49b07be10227dccfb91f76103c206849107ba11ea7ddc429085611ea7dcc49b1ead3ede11385f69f5701447d54fb580a2081c03f4123820e048a7d9c5450bed3ec6083815d02453ebe11186171f5b111c2fb4fab83d200bc2064fa9885612442614fa784ae0b027d0c03d1f413e962bb86c50d293e8e12e8f989f43041c17a81229f3f3e640598f9d8c2e098a7cdc34f02ed3e6601e80b08ee321643b84f9580a23e527cbc20300a206c40f44f9583d2006c03f4f93801e0014000806107fe1c943e7c8570f9d3e4636a86bd075a1bfa7c7c43900fd1b8e2e886e31f1b216c39187ab107a0d142ed867e8ba317442ea867f068a3e2e420884f0f5d3e2608281289f0f132428a84f49f0b21ac3d54f838daa0b2435e834b1ee61be2260cf750ae112f625e807709813dae2b986a90c0a3daa7c0c2cf06093dfe28a85709efb17a43794f7b8eaa211c39f4f79888e151a7bbc613088e1bcc3dfc6850a8d1c8639087be9eeb3d744024f6f8a7a0d7a414c6a50c120ddc36e47ad8daa3dbc391885b10521eb438e886d0df61bf433585cf0db920a61a3867110513dce4368f7190be1eb27b7c6d50f5621a41a386770df53db616383449ed706f42c24f69894e15c2414c3490baa1b7219bc6d50c56086437c85e110da217c4144335866e01e419a4f678d32181c36e4f658a361ad47b1c69f06561b427b0c2a50c560e741eb86f91ebf1edc7aec86b10d13d6e2a3869306bd3d662a384cf09a200c27abc3df08213d5622083fd0919171603980790581170e2e1807d0b89) (ReplayFast.packedGroup 6 0x1ee28b7c1fb203d40461d9822d20223fe28b6c6990dbd45ae3019144a2d31cdc3a54347858e0d941a35167845a0d828b1d01f22c5459635886faa2c71ffc29351618c2a0df4376515f8c0e1b828aec10d0271456e18e82c50625456630a86ec8c7306ec2c144078c721b24203859aa2af10ec2e65155837a1aa42c143ad875a20328a9c2c5108145461d78ff0a29f0db441e514d8d5a1bb28a5c22304cd4526111829ca28f088c2fb514587d216128a1c3270da145060d38a7aa27f112c2fb513d8c0e44ee36d8fd90df544e60578266a26f1b2434a51358c121b6a7c8c6291f2144ce0ab8136a263076c13d512f8d82076c84e903fa07e0c42896c2cf06b53d563168f54a257205436840bf817e18b413e51298e521cfa893c07d00f214da3fbc7f709ed14b6264852ca09b1a64826512585920d1a817c17502e60d5c8175123854a0f5a890c0730989447e0398536a23b0dec379511b86ce086c1a451198c7e17da88bc8150f5d445626484e4a227089c1ac5111859e1a52887c22d0781415e21282010967415c259510d90da1c7436d510b8c021a8436d510981320352883c2271f8544160498f98a2070e7c80651018c120dd436e50ff9ee61bea403c807100a1c747ae90fd8db643ee2e786f6a1f3168c1fc859aa1ef3f6436e50f58fe22192879c3dd08113ee62a7904d094e3ee443250f18dba40dc1a347ef8c06145435384c90a960fa427284650fb61fba3fbc7f70e5d43be3e887c507d943b610481e4a1d7057419950e985d6049a873c6a3209943961f587b500c11f963f28848a1c70c6c17f50e1812e033286fc71d10954376106833aa1b7043486cc159026d435e0b08536a1ab08542e350d38d36169c36750d18e4e1e040ee50cf82ba049a866c22d06b1432e04b80d4a193169c7cfc6031f3d431e09a90c58ea21c6a85ec6130dd5420e04b80cea0d313943f88818a09b153c824c6070db53fce30985530dd5210e25388429fab03c40694fb98e3e15c27bfc54d1efd3e9e34e851d0d993e7e1f485809f07146c3664f6d8426172a7b0c0ef01a53d5610c882a90d7145c366485f806a420a42cc20d06711b8e36986e290af013485e484f80a23fca2e9c03d1f3d17462e985d0909b1b547b0458b8d7e162a37fc62b0dfd211e0298fb8908b0e947c148438c4a3d5241ec6d71ed920e60239068850b0144142483780724132417c6d3209120b60ac833290370e847ea480d8daa2032409c0f31f4d0d2636b83488b0315cc2c0411d806e04720e0c0390381070e01c81c2837f00e40df43ed80760fb21f5c03b07d50fbe01d83ee814f00d405340a9806a02a2055c035015504d602381348267011c0994131808e04c2060c0450181031602280c48187011406141df8092077a0f0c04903c1077602481dc824300dc09041c5807207120f1c04903c5047e01b811e8803012c20044038096100a1ffc04b07fd101602584048df71b5437d458d8aea16323c2c85f0f091fae42f87ea901f217c409472d90d61cb23f2c86b10351e76435879c802b20bc00a47c9905e1f223bfc82f0efd1dd641787748e6f20bc39b478f905e1e3a3a0c82f0e811f5641787e48fa720bc3ea47c7908e1f1a3bec8470ef91d5642387548e93211c3a447c1908e1f4a3d2c7c10f491e6e3e0879a8fef203c3fb47f1901e1fc23eec80f0fb920ae41c882a904b20e441b4815909e21323cbc84f0f2d1fb642787ec8f9b213c40a47b58f6a1f32411c7b5104920063da88008fcf1ed43f347d78f6a1f5a401c80310451e4640187908f03200c3c0477790061dda3e2c8590f891d7e42c875e8ef3215c3bc467f908a19fa397c8430cfd1cb641e867e8bc320b42f040618e5e0182393c72d00c11c9639380608e371c9403040158e360052861c3e90c061a9c23380a304d206ec2c247b38f661f04860c8751fb9403636a900c868b1b5c1a2434b8dae0d2a1a3c6d7068d1b6e36986da8dc31b4c3704f678da63d9a2c1c5730b0516162b98584a15f01348574fc5809e3f1283ec57720f9428e30790a2a09f088c8274fcb84063f2a058c0f301613f260298fc89fdf089c7f75005809e40127f4c6291fd10f7e02983de9f7b080c7de4fb1807e3ec27d5c2091f55048e01f81229f4305747d050bf81223e8a0f2c05103c9079e02881e683d301440f441eb80a207aa206c0530819104602984108817014c205440980a61022207c053081d3d5e0298f56839b01040e64f778aa63dda05bc03d016d02ce01e80b287c715e41f14129807e04a2092c03f0249034602680d081ab013406a45a18aee16827c4c03f1f1104e602781388277013c09d413f809e04fa09ec04f0279034e02680d2819b013406640cf809a033a05ac03d016902e601e80b8824f00fc0934137809e04da095c03f0255167e2bb859e8b3b15dc2ce459b8aee166a0e5c0410395074e02081d2839f01040e741d1808207421f8c04307e10fd602183f487e7010c1f943f780860fda414c6d3105142c602690b0a14f0104853508d8c2242327fbc0511fed42f60668099013617da85dc061023a1d1c39343e1881a15e41f08694a1731a5408b90b4a16f3c5c2b78f1ca16b17cc2f880a11fd542ce77183d51d8142c6078848f215f026c06750ad809a014414d50ab8c0a06f412150a98af617cc0e782649d6338a41398eb0a14f)) (q (ReplayFast.packedGroup 6 0x5ae0b7816a9c1f08340e7416b82d63faa6fecd8b07aa35a24c4c2b30cc1260e08380911fd525de35c83930c463f744368f71068e058c2a3497181ee130a395c61d0d623f72287c42f0a1d06e602381b91c09166639585248b2f056c8fb450f84124072284c3dd07e506e60258e2f0a1606e21efc7c90ffd06e60248e13009638bc7d58e3707be38cc0dc807b00fa10a409d8e2b020a37f427089770d960cec70f41b987be38cc0258e2f0092384c7d58e37037204ec0ac8e1f0d9625dc4c18515131106e60dc802d020a37f428483f31c5613844bb89710d9615fc70f82f71c1d14260248e132452387c365897709c20fcc71543df809638bc0ad842d0a6506e60248e13009638bc66f81b902b61414216813b005a043c2cc840c837338cc0258e2f19be0f7c0dc85970a12143c34a41b98092384c94581b91c52468470f4e2987aa0f2c70b8fc71c514a2e10282071c2e0f5470f51ef8ece1d1c08e497d840e07a22cbce3312fa25b428b89888b2b04140ab813a87bf0124709804b1c5e337c2b78e31085612448f7850b07be103c016802f0b2a165c09d807900e607947d484bf0c1e198413f928a839706c40e5529181e63e62947c2d504620d62876c5a121da166a946c61704d1160634d8580a517195432785f6a2570e644068327225621ba944c6bd1fb940e681c8848a50b0dcc8e549df8c02169c8714669a50a19a42ad89dea5071d043b152598c1a0dec8a64669a5062684334856113d549461e886d093b743dc37b46698d7619a437b886f102a278435d925924a227a2334d283134215844f586290abe276a333c3cb0da1162e33485e30ccd15d62ba858a8a871a4c29c85431eb20d82943c71d241516b60fd85aca50b2684941c1a713c14a060ac813ca4ff150c7ad527d8b621b3293dc61324f3154c37952778e1e1bb293acfdd0bb20d12939c797102a210417384d70da149c6367926f902a20d2936c2ab0485424619590909fdb17fc7f643438bb60d0c41f526b8d96139240cd1931fb9119e23387dd103149a610781d2a4cf10d41fb5265858a1cb2931c43507e149861c9821b23a9497e1fe8fe910e21f7c246525d864e0e34847907ba0f60f5a92dc2ab07ad49664f4869b13c5495e30e85fd095e191292ac3930df5494e10d8344a4a3146c368832713b1493e30e924d8d621bda925c2150675492622883f0a1c721c44379075102a160c36781bb21c5491e91e8870a48b0b3c7c082ff02ba0492407c80f1065470e8e1886ea48716c42c192410d9d16062d88580a483203c4254639a0ea18e291fc369213548f64128646a47705c41e052398d4a0db436e52379fc61bda91ac3690dc148ce2a686a30db5484613c81dc82230b840df410f8222043c34a4743811e03b47cc80b323be0334242c4430c7e484223ec7d70e8511e624285e708f911ae23c846b0bed1db6074876d096148c616a823106bd48be20a83db023e1d3c1f5522d8b12077a915c0e90ed21f8c0d684b102f2121c8ef522982b2081c19c52278ea21de409881dd02f209b40665225806a039438d52238e4a48863a3811ea43f10ec2e451578c1e455a5cbc7d70eb51c9e39387918f220ac22d9c39d071e0e545cb45ad809200e40d785ad03be1de43b7871b0b66070290ec0790a69486e0398534a43311cc262521781ea130a90ac13100220772909c1f510bd484630b91468e9f1ed43a7505b81fa47822d6c0390b5a169482d4fc5821a3f127f2c5fb1fc9483e20d8728a41b03dc261807d057d482e2fd86a506e61b72904c5e70bea098a903c6150d5a1bca902c46908ea17da901c1f90072011c0a3901ea2af08548ab5201829e03ec2798134a3ff111c240411382261a528fec0fb023d47ee0da81ce80bf080c0f2405d80ba016402f81bf0eee1d3439c91f9823a002c05351f78a0a04ea8fac4ef0a5d47ce0838124a3e303f408f51ef8922142c20451ed812202ca8f5c7770e9947a604180c30152417c39e51e7823a45dc09940c5810603128f2c0ff02ce04cc3aa8760a3c713fc20451e1810a029c0b3875d0e61477e04780ed019d1be67ae8f850df147763dc87b71ee23d7437c51db8dae475c8ecc82b0f6221c437c51d78ce619ec8eacfdd23a73dcc1a251d18416073a7f2cfe50db5473e10681cca39b0b1418e82e4a3971a8c2a686dea39306040a291b101fe1cfc3aa813283c306bc0f085870b9112d6211856f01d212d28e3c3bb01960ef28e2c4e50fd6212a8e1c8150d9d4706584837517d946fe34d86b10d9e214442490751eba16048dec5cf1fb946ee7c5883ca3731cb442451b785921b8a8b8d17107ad46d607f8130a3670574178833ca363022c06151af89c227d28d6c62b043e1eaa8d5c4231b9146a60ae8304a34f15e423f842907e546966dc8d4f0b12373a401c7770e4d16fe39388030b7d468e03d807d0675466e03a919aa343056419d519f8c121a8c36e519d822e00c28cdc0730675466610f827ca32f01ec19d51958d723fec8699193902a21ba8c8c1af037d463e12a81cca31b33e41718d3ca3170d941b889c2a3130a2407782b8a30f010c01e847ea30b0dcc36f5181859e443e1af910f06b54586113918122c1460e0af812aa3031a1c1af517f88823d528bec2d706bd45ee26484e6a2f304748bbc7470ea545d607680b8a2e718ac7ee51718f0a) (ReplayFast.packedGroup 6 0x278c16d865d05ea1c3c18d85f10af208d41f292f308aa469c1f9841308664bbc97592ed25a2052c45988b70ade147465b8d4d1182484a45bc577234a353c65c88b724254bce2bc83f4a5e3364c39252efa5d64bb49688037029604843a587470b5e22ce07080e9196d16be2bb92ef150e22cc54185af203d4bbe9778a8f118216a480f52ef8b4e16dc45b8724a5db311c53e52eb9b364b7c53e8a7715020f1c8df51f9a5ce33cc6d68cb71a9a052c21080e1009207d439487250e6a46be3a391f89b271d1c0904a3d947a169c51d4ce182ba0cea636c47707e9301e344868f0a22364c6788cf919c233bc67a8ce509e615fc6038c6f0b5631b26c9c68f0d061a242888691060a46bc6cd8d931a0a36446cb84f309c231166228c48a35f2a346d98dcf231a46ba972c6150d0625dc97286eca5d3157438b52e7806e00ec67752e58e2e2a346cd83c70e1236a2971c2f513c54b86108833aa5bf37242b78dcea5bb023c06852db893607a2953c643254d4b6696c8d6503e2354a96cc1ff03ea350296bca8d25ab3594969c3d31b354aa621692a8a5a333d42b78cf2a59f0584216853698e72a346ec4c7180ea01cc19e4c6b80f601f419e4c078aee31ac63985b118e12a362bb8a8c980b302460385a718094b36099906f0a494a4e0838128951b4a4c9608a8ca5930384042817b014e383e39981ac990310c495549e58aee08542e4807b0679278e2bd8e0e92ef25dc4f189e5188f15dc5b249e5988e27944f1897706fe185464092c91b0e4b2e19589f8a59308448d9833d19f201ec0b08dcf255636cc961c4e114b532062f9857b04ca383c7d54c4793ca278c4bb837f04ae0cd46234c7d98fa31ec2d88c8098fb169c2d58c7c9c5f3e143c94c478aee3eac5b2ca770b4e29e24f2c9e312ee0df41bf85eb0be215dc30a85c3188e172403d8439086a0cf471786e70cca095c23f92c313ca2d92961cdcb1b6a117c65f52a19af635dc22f8cac9c5f15dc2e185a30d061bac3878e2e988f15dc2e186830c2a311c375870f2541311e2bb8c46a54325dc2d189e306fa0dfc717c57714f229dc4fc8a81144a1acc34d83930656470c7fd4c478b861b9c95049e38aee278c6238437259638ba95fc49308154a7e4fe85a713f5487e0a28132a153058419e4e2f93c6311c21b897706fe15ec30a8537230601e40b081cf1c5e1b9c6ec92c31b1633ec69f929f05c227ea717c37f0af6278c623843712ee14dc03c81cf02c2460c2bc83f30d06185437590a91c5e38cc6bb8ceb1b0a138c52e50a999f236cc94a921f1ba938be2bc83f30be242a42418257258a0cac95f8e2e9a17012c0238d0aa58b0f546ae52bfa43e0f54674521f89c627d2854d0a90be6131432e8265016602448124c4793c625dc1bf857b188e01ec03e843908620cf40e791dd02561b9c90f92c50d964afa623c9e312ee15dc2bc83f3188e14746d792c92597170c32b92a10b914b2628e837f0af6373c96192c9039e4b2c32e8dd2a597373c69c857f0bd617cc30a866104ca1b9c6e684e3116a4a5c67a52c986fe17ac30a8079056a04ac3308cf50dce138c6e64c4786fe278c4bb8c4725964b2496286cb06fe17ac30a92c3056a19843738335257d4b1696286e71bb14b264f1857725914b2e4f189770aee4b1c6e792c98b86195c95052c78aee297c2d38a5c988f15e41f985770af6073c2e48c471b5e34e46e7857f14b9311e2bb85c90a36311c37391dd067a056495c8c451bb1311e28d85770b924b1436592bf188a0cf40ac92b8988b15dc62385a718894b162b58dd4a57f15ac6c2521fa43e373a95cc6890d1e15dc2bc8511256b1244205521f9b5e34e46bf8cf51b9a15fc17084e316e547766ec8dd30d96362a4f2c32b1b15278e4bb8615256a278c4f285770b864b0c6ec49e58bd615dc32f8665056a487a4f1d2b512ee0df41bf83630bd615dc30a86e725724afc961870f0cc60acc15189e3152627f451489e5072618ac195821f23ba0f5a961d2c31519278e2d386b313f62a2c51389e30c460e4c7ee8f7310792a362bb8a8d0b4e2a12961c577258316ac2d88a82a57f37542b68dc8a57b069c4db52bb8aee15ec0f452b98aee170c32c843b0b92085495c8d850ada35ea95cd2b907aa357a95cc56d1c5d4ade3848716a56b4a8c37392b3a56615bc2b68dcca567371c2b58dc2a56315ec10781cea55f36d42708dd2a55b125c8ef52ab8af20fca854c06b00ea03d407b90a8a1ab15dc86a8f6d1bf94aa62bb857909fe1032953c2730e4d4a9682f80a6a5332214444807e92ef25dc3738a7d0c2a2a1c94c8577253e4a842e4843b08724a8e6e9856f1b954a8615a82151bf94a7e2f585790cbe19846ec82531a7e15fc6da929d88da4a6e21883f0a53315dc2e192931bb1486e15a82150cc125de1be837f0d061854375921b0e1e17c43478577153a28045168977151d4a5e2f8868f0a8e260e01f8982a4371a0c30a86eb243629f294acd3d19f20b846c3521b8e2e486c949c57725172a1c54a85a5151d486e2bb85c31baa069c2b5856d1372373c6e485670aca10dc90d84c2a433057409551f78aee298452f85a514b940762bb89ff13fa16944fd4fc7886203d423784c49f57361c1ea8d649c6734c42bf8d769c5f36141ea8d629c5729e42d28a7a9c5303d490c4e1f81ea12fa0b7c7790e35))) (q (q (ReplayFast.packedGroup 6 0x22c99d5375810a00d4074814502f6011c38d875d02cd4ab60cc92aca6e710ac2498408a6e30b6c19a536f88de02ca9b6d01f0ed606b245bc0f5116d4dae24b80f1019d09ae0c3816684c309842f4826aa4432e5c20145cb9ef604c20f3c59103ce18d42e545278a4e48843fd5369804a3e621efc3df0a4947be8f781aca6cf058419d5365885e10329b1c47701654d861ee842907e14d7e23784bea6bb0214054535b882e0ffa831c14502f6418c099531b842a01fa8cac143263646529acc08301b2030a9abc48709614d5604780ed01654d4e8ef83b125b94d460828596a69f10dc29a520f88c60fac00780a88ba702442e942f7820e4c8a16cc04b241d06d60da82d88217042c09242e985ee0ba434a4fc5831e3f128d7d05f235d478e21b849123c54d363f187e10e92417c08e934b801602a29a4c04b07b643929a3c2150b910bae09382eb05f21a52867c2f1219d4d160a591f0812b0bc47d84093812602542fb5343886e4d060ad85030a5d4cfe21a83f2a67b09e406041cb8406072a99dc48b01854ce60c391b0a44700dc9115337806e053c2119222a66b289c4fd836d151110061ed8589080143860c890e0893303b47cc448f891e12642fb483d86ca0e3c41e53338d321b72998c39304361be2997c6bd07320c747af8fdca40f0dfc903428385060a342fb532d89c648ba8aec18f22b94cae2798132849303f4170811c848309042ea8248a65300e40a48047084e45ba993c14501fe05ec8318130a64b03f40a784df20db047c8368524a647057c09253218ad211342a3531f83de06bc0e1531d893e420a98dd177023d4c6626184bf0c1e120a98bc429093e43ca7c7c0f71f1d4c5601d841f203d4c4e04580c0a62326f44d383a913414c3e35681cea61b4c0c1e58d8ea617098c13480f301654c262798d12a60f0f341e38d58a60b0384055530387a20f1c6ba52ff812e3faa715ce2b14ed472606d91c8a5fb34942b78d22a5af17cc96b52fb977a0e345f752f98ade35fa909d2131a6235bc1718ceaa5df036c66b52eb9eba1bea96bc26923a2099a961c2df029a04728fcc143232b03ec0984c1f8b4a307a843d1951b6610746e448039006421c69e4c0785c646424bbc6590b8516be0a9814b19e907164bb85af038a4b9212ac0ed011e03320e2c69112ee16bc60382550be607141af857925de0fcc97592f90d221a0c17f8d6f1b0e38cc8fc8365144d301e0e292ef25d616bc30a868312ee1bb42f9869104d2099c8e8830125f24b5497d41c592ee17cc30a81c5180e09a41058266980f18542f98977038a01e403a80670af21a0c37992ef07e64bac98086ed0bd602448f689831fd611cc0868537180e082c33192d6980f17cc2bb857904c60ad438b8c07081a158c20541c58c2a1a0c4bb86f30b5e071403192c30aa647b2961c0650042185434189770be61a442bd8269039e24860928300838b185434189770b5e17cc348857b2586071403980f325fd071630a89770b5e4b0c2bc86830de64bbc1f992eb0be64c0403f92fd04aa47b44c18473038a24848ca83d11b0d4bf630a89770b5e4b0c34192eb0be61bb4348857b04d2073c180815f25f94c06020803d04d14bbe97585af0c2a1a0c4bb86f30be61a442bd806900ee01ec03e841325de4b0c0e292ff84d2073c8f98300a5fb4bec1e88d9b151a4bb432e9196a5f7361c6bf8a8d25da19742b78d7a838b1a44341825513060bfc49081c507a2361c69882e323f12486348868305fe366c6b7921323f107163488683046a09548f6898305fe339423b847325ce33e46758cf319de07e416e857f02a203a449081c4a58717cc348857b0d06099c131898325854bbe34885f312ee0d7c97585af0c2a1a0c37692ef25f235bc6c38a8d0e1e0acc1e383bb1ae94be634885f312ee0d7c97586150d061bb497c8a8d0e1e0acc1e583d10776363a97cc3d11b354bde07092f5810a029a977c9770b5e4b92975c5af0c2a1a0c4bb86ed0aee170c32c92e5a5ca35bc1e98d56a5cb0f441ea8d58a3a315ec8e852d582be14da961c301039d4a7e0ab81050249484e9098ced05ba3392909c2df05c234ca8cbcd950ade365a2d7c5af118315dc10a91970b9122de23980b28b5f22dc30a868312ee1bb437992e50bd61a4446085af0cc6084412a91a8a3f315dc94f8a00a3530cd48d4833a900707ec0fa8d2c838b200c0e251a7807600e469a5195884a10846d65059835e41622d7c5f30cba11cc13189e305ea0b6c07a80b3011e47b497681a90356069c2d78ced1ab23474667803703fe03f4022811d0e8a1d2c39d9195203d16be07a91ed07a633a468d814b006e4bb407a80b3011e03f408e87450e961d1c39d81ab07a6069c2d78ccb232b46c420984871c3d230630a89770d061bb497288c10cba4b52460c9771b3622dc30a86830dda17cc972870f0bd615dc2bd82350cc6084412a884f1a7a354c0f78049035e00e46e480e9063615dc46092df02c20cf495482db1b7a06fc20b877103521c92460ca7d14f229dc54083c7232922de30a868312ee1bb42f992e50aee15ec11a826904ce08344f182f50cba0acc16d81e7116e0cec0a08161118233e46d98dcf25be4b0a460d1f925da03a4212856f1b5e353c65c804903ea117c42f48b78af618544bb85f304d208342bb86830dda4b9413382b303ce) (ReplayFast.packedGroup 6 0x44941eb87af055e1e5c3d0881521220b9c08d8e4886870d94163832b07221a7435b817b06261e7c3d28f710f2a215481a82e70da2135c1a154338d6e0d94163832b0dae1eec3dc92731ee2176c81a52738d3a49ca724c6b7279216b48454e47a866391c72454518bce17d4134544f85564972a26c041007a0982a25c69d07d24fbc9208580a85315cc36b82c9285151260ea859ca88f115c324544586ce2752a21c029005a05daa20c443090150fe1f494249f5b183c7d651538d6e454aa1ec6c920f9509e03c80730571027ea1381c7013e40baa1dc2112873466c15c54378c1620aaa1ac211057150ce72484df09c63bba723ce4509ba391a770cedf09be3b82a18c15d23e550be11382cf06f20d7a883c379220d405630f90148b1b076c2c64c998b6232628b3c3b322cd50b616b8129066a3902921c5f9248550ae04980b29d673b641e98eb2a8531adc8dc93eea84f4c2c0488268a84b17e42d885812847203c323542181e602e22f1c5e30bda11eaa0fc1bb248950763108646a8370ec49fd5419940a0dc44eb541780c21f9c2584bc78d6a145c3684b5596aa2e2c18e8bc6a82b057c093453380fa14caa09c4a508f1504610982c09d6f0f2c75b4ef18b563242724cef91c9213847784eb7879a3adaa07c26726aa0a5a5aac32b064e2d52a06c26726aa4522a05c0f705812aee34983510a8d1f963f2839b072e2cc23f2caa9072a2aea2c6c6b30c3616ac2c687e50d9d50262ff8244a80f3fb493793c8903f0cec181458f903e163aa02c6b10d763122a01c22d07620d8205bc091016d50067f68827106118e62d8869b0bf2491c39582a310e218e41314921859e24840838f81239e0c02490c2cf248a073403c820d12414ffe30886648f470c4413d878d0f454ff69fe8393071a2eb29fecbe307322e429fdc22d1f854fe615392468273041409c53f7a50204f40ab8300a7231a849c8926f27dd4e462d89390a7eb1af47ae8f851fba176481a53f3888e183c8174ba98d621af45d453f18c021a842c153ef8b624f229f6c44d205d4fae35886990f721edc38e8f5d237a1b729c8c62127214f2635b93c8a7d3111c7f053e7808201bc01f806d06760bf29f2d1a905fd4f8e2fc85b120ea20942c0845d0c8940ee36e903720754f8692386b1079e4f729efc611044e098a9eec5b127b7470c39552478c3a17e439585b1248d38be1b281bd24a638bc84853d98c3a0dc4155932ea7af0dc41528219215542761b4821f213640dc81a503f83b640fc2d3909ca7ab0da436e885b1f0a0e4c35e90350bb243da9e9c2230c2217da938c6dd1fb20eb2803c611089a401a586c6030c0a2c3291cd2710c8d40c630a8227206143de87b8fdca29f48e481b914ea4a70b1c1b59252a7970c8435b86ce83c307bc0f0510d8bf644329e3c5fb27950f7e20f83de8a4f053c2935349882a4d22175c15d05d544ae358912a896b054c25a43e180a60f823d9c6bd0f654ece1b293c6a72f109c9d951158d4644529c8c5fb272d0a7e0c3829ea6630d9c998506381fe418a9bac6b1272149fe07f9374a4bf041489945dd8c52497a1a1c5dd068514e629c927ea3af175c8eb53cf85924f3a124c14d04914e562399394a677037c99d4401884210020f3c20903cd4cae0a4932a980f07bc60352c9828a4b2290dc61124354c3618d930ca7a3052c08f51e981b247a2916c1f5245904460fc8110a1a71acc86953b9892e4ee27bec37b1ef94d4e0769352a63b0854854519183de46422c0c5f90b014b5e2f292d6a31f064c98e45758c4a15d28b0c37d22c1031606c80c49073082c8c7481b828620e2142c2050509204e36b881a8a1308444094499811e12620dcc045037110a62148508a5bb03b496e50f388664aaa7ebc42921e53f2e0d88fca9f9310a47e44fbd80823ef2065c63f01960a823d9c3a50f663f5a9e7c21b074a0d129e6c365054e4f1a944c373054e424c905510da21a4a229e5d0f725114f2619386cea1231a7c848506d829e41b29e3c38f20f620f28a5c2b322954f1682088670dbd45361bf914ca787173c2ea91d4a78310ec29b50518422414217cc15d02560be408553bf81ea02e29cfc365273d20863e28820a77b10ac248840ea77710d42e453b983323f522c9c2090b2617229dbc0f1092e4ed60c99082a76708040aac1550e514ec63088662a75f00ec3e3872900120faa001c0f327250006000800302cd4eb607a847323d94eae0be93129f1f084c7c7536f81ea4dba8f1c3dd23c54ea601781cc80bf06c402f53a7892e4e9607884bea74718cc22193a18c1e17da9cfc2c7107a38bc173539d82e600c21efc3df07d542063639080a73718f41db870ca7330dcc195909b21be434a92ec36724b9112e16882d30895215e14180ef10ad44562a8911488cb11042325397854e191a2e5c42b08150a7e99c80ff0b950a5e14f85ef052d09f6310827c9efb3f0c3568f7ca72b11d4048902501254e369c6847a8b0b218c83a8584a72702447cc53918d32276a9c7ca5b0aa228e29c6c6171f3211e29c5c62f0b354e267ae8fe8a70f059c3ae8744a32b03ec8ca51fd828647f29c2d01f0ffe14a208ad05f26b9044e08a8112a707020c06c80a8a70309442fb537f87b64d6a9bed20501654dee01d841d203d4de60bd91e49c1f03840428e0f01514dde216807ea677)) (q (ReplayFast.packedGroup 6 0xe7455a93eb165952ae80983c0a7d705c4a014317a9b228441cc94290e2653643f8869d062e4fac1bc89cca7d71a743f894d928521c4c18b8d9d1e124fac1e089cd2992533a9f5c1710ab650bc15e94ab16390c5e50883270d6229fc9f594bf062e0f5c3148a7b0546428c52554e1a87a29e293cc6130d5a0dec93c47f18fe22892a6fc6291fb91fc622394d90d621a741c98a11059213ac2a99207290e19fc263854702c641147b987f089d70e4c34e8a7f06d213aaa6ec517225519fe36a867ea9b74f0c9ea54d9a8522a02a4ec4c929394bae9758848a93b527498cc6d71ee24c62115d0250456151aa6bcb7b298a2f92a6acc6722022c72a69c61d0bf643daa68ca25298a27e2a67c6b114fe29ec53b861d0bf64f8487b54cd8b62160426e86cca30b1ac434e85470a921bec436871d14fe46144fc54cb94fe442c53b54c98c6a3ebaa61d4c3073e2b02553c39f154d531e1b8884ca2e30dc49eb82a522e153161c986b10daa0cac16383650bb649cc8ebc7af23ad19fe2ed867f108241048ebc86f24e9176e2ed91d6954f0e7455354c387260e4457550138c6a404aa60cf1d1e1a138472754bf8c120dd487b53d38c6a4f4aa5ec4330a6d4c9e71280db264d52ee1b48367164552e631490f6a85350a4a5bc559296b0af4965833529131a7453484c90a2e36046be9488a96718f480954b196ba52145c954af8dae4b2c19a869d0992145c35a8bc71afa212c8dc883f058e2d420bac17502e63faaa4ec84b178d50a6a4e855928521c642b08e7ca9232fb45f284c9292139f615e8a690a2e39f44d85429a852154c30986ad0de60dec51254ad8ac22b02a55c5171e3952a628b8a68a94f18f47d754a5975e513c58e5429a94a156434e9429099229a2a52d49d14f5528e5ae915317253fce93988609d871ab47f94e2f9dce50ec7614c6396f6318c7178b1ca93b527ca4e8559057a05e453485171cfb2844193812f1dfa4a0473e54918db21a745f285172922524aa50c37313f152763878a7f293a1564a50546da8da0d82a50c9f914d20dcc1958bc710961c7484d8a76a9371a744fc8a690656132435a8bc72936212aa4fc561136152762ac86310d3a22b44578a69293e2894a4e88612202273488393f3285d527628b869d102a5272a4fc55914d2132434e946f142152768a18a1086a70d4c2fb53c5843e4f1481a549b9ee21b5c1b282c707224c66a35883e86930e441a4422b899e134411585f6a30f01c4021803d00d64c648c354418c1e12e4a204b3797320c9c5878b3729330dd489151c58d3a47148a154978972110c23f549588620fdaa49cbed17261b7c86f9142a92352445dd83691725524634e914310961c74a488369237215cc63f549197da442c5f5548f85560a9c57c548d8e12067aa2bc0fb0286515a862d0c5026551fe1bd947ea22f445c3f85429942250a453b548b88d6099aa44ca11290a27e288bd1172285521e1b389cca90b52148a14677865619da3ccd3c108761e62a42d265109143361d990cca4cb1adc93251b98dae0b2435b91b92285369636b838d05921adc8a18da52371451e30a81c5228d5076153941ca9073c04782948188660fda834c2a7290119d62a5851d0d3a503c2d8906920ea19d442886cca79b0cac9e654818c42192233bc3710ced51fe1d993faa0d31a741f49069281d450e35b9142a8fb31ac86b4e6b830239aa98ac38d09d713ac98a86de8f4b13243d2547b864e286aa3cc861102a2f1aa3bc38d262949ae7cf83e924d551d60ea907ca36f0da41c691b6a2470e5489154738c6a0f02a38c373140924863418920814b0864052546f86d21b4c1c682c90d8617447c686dca8db089c1c4546b8bb619ec1a2546986c20d741678388a8cf15fc1f65465884a4db2a31c4250e5151861e09106a8bf08b41d8835ca06f0b3ca01478fa06e440228fc2ef07090ac6158878f0ead13ae1b486a309d6147c2ea933289d70da435183270d6e0b2481a851f0f5e4ccc40a85d109a61b42052c6a30dbe219c39088610fda218c3c382a507ae0914196832f1c1e0294275422fa3620544117545d863a0b9a9bcc6cd09aa160298ac3690d46147a8f7c05100a616823bfc1dd0efe1d5a8ccc2a70c4251540be919889d706b48f7876b09ce4c54275451f90b63e1443088150f420c9c35b82c90fe240d45e386d10626088428f9378a36f1adc8db545b8ebe059292dc6b7058a49ca05fc39b017d0c5e880900924b50b2e2a88a1c82df0c4c18b82cb009205bc0ef545981fa0472a2bd179026147be07e814b23dd496e1ba925a845f1094894422b845e08ac0184f8b8dae0b2484786c31f1551561c7821f0691514e847911727911fc61c691248e5f13943f8872e9b071a743cb881524e60b9c36884df1b0521ae34e886a978f1a745e354338c7e11342fb540f87d216027a3c025024937d67a3845f1be921ae35a886aa81b01ec3ccc0790b9919de2ff81bd0b62490c2c186770f31501e2fc85b10c894e7e2548644901f187c2d885f907d212a42c0880f0c8942461b28a049f97088ca07940d1f96098a83dc61b0b56501a08dc32b06ca50cc1c683d701ce1adc163869d107a4e7c3d7811b0f2e1e8440a81ad21220c4c9e486d126521daa724c21f054e41ec1a2459d8c6e1b142ce47a58a2e139a157d3cd06ca0b1c34e838d2866) (ReplayFast.packedGroup 6 0x289450889cd1502513c5cf8a7a926f0af42aa8a7f14d24e3c49b4bbb94fe27344d8938f0c120e7c89d4bb9a6621e0a5dbca3907d229da5cfc60d0e1e1baa490c6d525960cd434e82bd29ae132428b94af12412e6619586b1298d2d4610d8ab58c162ad25a4c69d17762ebca3c904895ff3adc773493b9b0224866be94b087ef0c5c5e68bed0aa25242169c3170d3a0b4c1fb857307d246e42728bbb0fda218482443f798fe46dc5db42d3982e46dc5cc417385da1a52052c3f7014a1a745088a8129ba29a2052c93b07ee029457f89210d5a0b3c266855b05a6443c3648173248a06ec5a489cc964b0864152913095ff2d4415e8aff16a2029449d83f70d3a1ab43778b9f160a2c74a6e8b24973f0b3c5408b6d28361ac450889e1064e21325b6c53d221d2d465a883f725960cd46b88d6d14222a044fc839924b635ca5a8c4cd014a24ec1fb82d30d92156c4e686ad059e443c0b9941f16930c5c34e8a1114722a0453c83990c163fec4389075228a29da1fbc9cd014a24ec1fb892116920af4a3f86ad059e28444f08a69064e0a941ca85171c5e0ed49fb89b1025e39bca1d8e649693133436382d287ef27342ac82bd07ee2bfe19a92cb29523b7a1fbc0a51276156415e831705b651fc57f82a516660fdc15d8b4914d12cce18b8a3885a70b3c35682d30d2924ee59b83170aaa24ec3898f21165b4e3c53f493b862e02944e685550ab20af449d82cf066a4b2c770942c9277156415e83170aaa029434e90cd127629a428b8a7f0aa23c62590c32728f124ee49d8c16924327e41b889cc85a715ec2f9892106bd029651289cd014a0e4c37a948704361a7418b85db05a62c843058ab5057a52a478283bd165a0b242af8b9e965b0e4c358869d0cfe475c264881522862eba590cb99181a134e2648f8a85a7086c05294c5290e0e4c18b869d1642182c55a82d30aae2db2169c4d3014a1bd435694870d3a0c5c59086b105a6205e2ad83bc85a713341c98d8f102e1b2434a8b2d05860b4c28993230cfe520c26d8e4c902f0e4c10d860b156a155c5cf881718612cb67828d8f0d2a0b0c33f84d509ae3c04726936116474a7c2884b2184362e643d994530c4618a45fc4b0f9d7a0f5476f4b09808200fc1824af99ee6446a55ac6290882476a269c0a509a61bd43898ab5062e2f345f685511db12ad605284d30dea1c4c1c98f09062e1a741de8ab5161e2c8c582860727a92ad637a8713062e1a7455a860b0ab60af478e851718ce4f545d74ab5982e2e6405fc60927a902960528a81161202fc55a8b93072e52b255ac391071a158455a40bf944a2ccc59680bf15f22c1459083270592392205fcb2d16660aec05f944f055615645d782bd1693145c75e40bf977202fc5a44b2d8c622cb2599c63d165a156415e8b330a2e3c743848f04966752946324b2d8d3a0c5c59683f70ab20b6c15e94af18c52cb65878b99289e514c92e8c150b460a8c306870f0cc12c26a438a2487ef18c438783f695ff0af45a285171e3a1c3c15d8b49291e3af2052c4d31cb2029457f855925f52bfe34e8aff17da2f942a8851729252bfe15e8317071a2eec5d785511dfd029672c84d3201e2bfc052871307763c2257fc69d16122fb45998b930aa241241938939a0125262052c4d30d3a2cb449c85510c0e4124052914f10ce4b2c57f8b510e42448a49ccb23177602fe152925c814b0b6c10f869d0aa2181c824886310b61e347c2903528aa0d1449c8b050cfa0a9405280bf0aba2e7a596c69d16964084596500f9cb21a748078bef19162ef4810c55128ee4122807c4d30d3a403c5f685512926145c2ac8be4a01f403c1db900f0ab21c2473e500f8d3a156415e8f050a2e319c5d7947729a93bfe28b85551e313ba6a3e8ee29db31554790413982ae04e272cc3170d3a2f3460b8b0f2202216c7c2908f1731304e1ce917297f3304c2d1840717f12e0619a92cb1dfd2cdea7289cc9577496c43046ef8dde4084379493ba202219c3908b3687ef18341fb86ed1e1a1ab41f48b8088cf180c1f4860d0c6a0acc8a38223087e482413381bb0146119c8a243f7a4ce0fdc218865e926f145c7a847f19cb23d442708f3a89a752ec8e043178d3a50a418b833525961fc430984470aa6134ca6c893706c628447bb86f10de60e640b892930e2e1a0c80983c11dd2390c26f912a926f536435886d50fe2134c2a984470c260c5c965833528523b641be8abb29c6459443788750e420f5c4fc8d83058a2c1449b82ab177124de5a8893712762c14a638b2d0c6a404c115902f1ae93b662a984470c263ddc37886f31ade05c438b86872026538c1e08ed89ae721bc40644d38fe2154c18b92cb066a50a434e94d90daa1ac4807839922561bec28b886f29ae156c1de8d731dd2134c42082c92945403e18b8b51298a2e4a3f8c3170fe22e16a508a7e8fe3536435887f1062e0cd496594290e2636246c58d8d1dc62e141cc838927d218647ee886f24b627e25c2d4d9088e1fc418b8335259650a43898b85175e13342ad8ab5073e3bb41a791848fe30c5ca6887f0970b13bc28b82bd1df91fc6a1483170d3a2e145f78bbd19160d9498a43178fe249e43f894d928521a7418b836329ca0b3ca718447139a185ca178171299e0b3c80793e7221e05cc45789cd1fd652ac88354e586ea29faa71c399073e)))) (q (q (q (ReplayFast.packedGroup 6 0x14748a149898c2218d44c44fcb830e47927c8c63309453c06a1e8a909dff12b43244ee1895e17f432449378c5224da76cc557019d3ade2bb863b1f5d3ace40385708a7f212c424871d1eba14fa73ec4a50ae139ee319913e9cdf052496643198092011c18c4e598dae18ac10f882a9c9b0b8c2764e498d3e4f2a6c1c69b24f935f640a91d697f712b42578bfa9ae718548a6463f8c7e45220e0c1af038131a628d85708eef109c39445d9864e0c4a063c439209e031c25f434b869635f41b18a65098f1adc34c8c6886970d2c34d8e49098e0dfc4e744c79afa0d2c34f869b16e50ac635b83a5059219fc8eb88150f42205c19393f522864f2418983110f6e146c0fa810107ae069c90f80e705610d2e1b183a505921adc8eb88150f421e5c40b86f5067e393416d832127960b9c1728d83066a1b44189831103ea06bc28d834b1c921c5c77683bd02f2206c3ac81c18f021ddc0ef90d303810d2e1b18e4d06420e9416486b723ae1e5c40a86d11b06146c17382db0cfe131c19f83811cb217646b986e70695396616483a523ae1e8418981430f663f74110886d1ee244940d391e49ae718341b18e4d05b60cd46b94e4d9c9235f4726837f139139366be89f49c930d8c717d3cf208221d4822434b86c61ecc3148d7d0d6e0d2c2268a469b070d8c35b83a5059219fc8eb88150f421e5c6be832127960b9c368831301f6109c278906c9b0314740524d7d8d3a0d8c1d286b70592029428e91d7102a450a6b9c3a50dea0cfc19393f51dda21241dd93c90c6a0acc84f4c7f867e0e0259fc62b167d31a616483a529b53196111829a98c74d5414d4b3f8c522cfa619c62f0b3d24ee314893a8e5f15cc1f4872e9863184c2a986f09857089c15c4c15832a3dda606c545205d2fe631f9146964315dc5904bbd8d3a53325ddc6110cc12ede21c8e1e975f18749e34b938c6e1b14a244b818f2e0b925aec60f16b92dee31782d296bb010c01e9497230d1e9634e87a496a317ec36d4b4984223f025a2c61d0c5230ca599c04f009a067a590c4cd226d0d2e1d282c90a8e058c1a586fa8fcb1f9439547f583b61ebc3d08310891b110432290f90919163e2c787f49577477c9db84808277056409d4aa7887212fa4f0c61d221924ee36b821b126f1104a1b49218d3a43221a5cf73069521ae2bb85c31bb121a622385530a8d205e1d4862b043e47523f2c5b10ae61ac436a869d10e221bc83a881526f22102381cf851021193630882648a7f46f436d44678c22099a1fbc5a722a90d0e1b7821b0c1221a218bc3a922e50b4e35a851709921fcc40a84f521f221aa157c36f233d046e3418fbd05fd02961698335259624dc16992cb055e0d0c08d80a5062e0fdc5088a3914ee512c53d43f786fa071430a83f708ce458491d903088cf18540e2837d07ee0cd42ad837d038a185411383c12016089c1e0835d0a8217dc3268eb3154e1f921fbd007044e18d415983f727be099c9a9830705350d0e157871305a60c5c2aa8b2d17010abe16994b68237046c2338be50a2e13241698b5d06560af434e83351275046e23382bd05a6046c49094af18d1046e23382bd05a60cd496594af175e2dec1578b452936046a157c0a5062e30341698b7b071a0d9429f81c50c2a08d411194331856205c63284bd055e12a41a187031dc9205e169870f1dda526c381c3b715c114fe36b869d18ce14fc275946b157514fe34e87af208220544338bc718ce13ae2a8904888cf156416994d115010b4e05282d30d5a18540e2920706fe1bb42339107285e05c429f854122221c0ca55871688cf119c16980a5240e152418b8a1114d2132428b8bb72389119e51282d30d5a02941bf86150dda156438b92070a920c5c34e8b211472284454082c909d627842338a7689d70c9c35b862b1fba21bc3d0881506224f240ea81db0b4653821fbc2b31f950b4e05283170d3a0b4c1bc942f02e2155459683f7057a40145348b330a2e3c6473d83d11cfa2d24389812f293d0fdea178171220e0e2c2ac8a810d6228e489e90a485a70c5c2aa8b2d05a61c4c40b82bd07ee3d4428b8baf09d631a240bc2d3163a0c5c34e8557102e2f345f68b9317de2f5430386b7073252e240bc3170aaa0b4c3898b2d1642205c79842d385a615641fb42d38ab20c5c5968a690992145c1694b2187264bea58ecb0514491eb61c987ac960b0da453f44d39e3a3c8c3658ee2814b2c145908b1d09a64b2c19a80a506c6284454089f907321adc36a82c51b1249cc6b94b21963a134c9658335014a0e241b186e70aae156c5088a8113f2292c4d886b70daa0b147c88d8310dd2c762ac8b0589a652d249bc2bd2911134e052831709a60dec58286f50e2624dc2698317014a0dec2ad869d160a1ac45dd4b05814a134c1bd8c15139a1a7453f8a1114d22c8488044d3814a0e1c3568c3116a2289435880a506c61a741c984d3160a2c7416484c90cfd134e05283630726176c34e84d296a32d44052838717f21b9c51282bd0d3a2ef45828b1d0992145c6e891b8977b2ef4193908f0f5e20545e3856118d12ef62b08bbc986302941c386ad0ab62d4260bc6c70d292d46052838706c61a745a88e7d0dce28944e68bf90726176c269ca1109a629a25a8cc150dea530c0528363062e155c51289cd14722d445254c158ab22a025fcc0a5070e) (ReplayFast.packedGroup 6 0x2bdc54a861d10b63d7437b86bd0dfa156c57b839f156d321e3568a9a986b187437e4af795ee321c8eb8c34990f069c64347f7899214543fb4c87953a2bdc8dc855d15a12bde5318a9d15ee188c3008a950ab229f4538885d895a48cc42e8f7e8fef1b5c164812f0d861fda57bc6ad23722bdc0d38c86a3cf1c647fc51d78aba2a728eac5a515c946e62b08a9c9513145476946238c462a1a49cc939220125fe31a8fac8c47297454491b90d62029431185fb2466216c7ae901a8c472a248dc80a50c4648cc2e791cb0d62147434b86f710de205492849618d620f2c37d46238d2e46e43588a89014a147443088150da23e9c100854d0fda4704432871f10b63d7431191d50c5e161c34086f70ae20b4c0a8862901d210942dc882300c225842ab897ea3ab1ac429f8bc0a38b05c4a1751c39fd20b4c43751b9a37202928dec5fb246546e68dc8a8a813f0d5c04f4623814a46f431151c1806e00ec27651bd814a46e62b081a71365324630790128c47324434b8a890a9a14743598a8b0c461bdc437886d102a1c7436883d10dbd14fe2a69005073214fa648c51d0d2e32448958bbea36f140c15e4a898d5a2a2262fc5f90b62317a8c3d3891091461635891c3249d317e3239425106a137440a8d8298a7316c62f85b118a545ae40a914da7922eaa8a2c327175527764ee93911419324e2d585a519251fbe25384410fdd2ef63588bbca22710e498d507986561a7c36750598a363d8a7bbc4a720f13be635d901a9deb12b42fd857110ba1b6a776cf5d18253b7e331858b0c1a1c4a13fc205036e09fc0f24e4d83de416270ec7550efa48526b8c08301812b4e12b800290ab3b4c71f84e11d95214e1cb8ab08f370f3477647958c1e1c4c33044d9940a1e5426c83630d3a44f4518837d0f3647343f5c9d7037a2a2a3cdc79b10aa0ac23caca050e2613641b18335064e02946c68d8924b621848e58a9e89b313643898335064e3b8c3ca8373153d1e5626c94711719136650284d90d3a0cd419380a50a3a152c8028851109641d43f58a8b0f2a214a55dc1db1525214e0d38edf137a156c15e479587d2393487c44d9866a28140528a45200a214c38f851d064e44f430985530de61bc43438717157613641b88ad3088e2d7226cc84b0f2a2124162869d1ae20b9c26c914c95a73ddc51888d313ae45148894abb8c263be415e8f77088e155c2ad84ff157615c477a8e1d034e2b4a8aac443097211ea8a6cd6d24c93ee628d8fb897032e044305119845a44628a4d3f120e6442a8a2d3f302e251ca835d06b25ed318e31a82230566318c133513f86ce275a89ec1030442299a81ac36920691e3e3c7908ea26f477c13251318d32450c42590359ee21c7481a85d50db90fde30283f682371a4408d51258842519a88fc3692889445e1ce93f8a21f1aeca6f50f98d4e45aa275c6a309d5438e30794969f3f1a9c7cf50c98c0a45524efc6a113bd42f634d90e2a13f183c33050978296488a824c60308c91fd616487f5212d40c621b84be95a7122c56950218a9627c2299c1610a660ce280ac6ad217913e6025804709f10c4e189910a88cb0fa4232500f8e460d127e5c073097d3c062d3892124823e9a189c5a70625374603b911e88cb129c23245e18e3e17826d2c8251899313e2d88d8324de313630f84ad0c892b9630d8644907f183431a81c5240e0acc111837f29151cb60458fca8627437c7d342218d3a1adc16486d70e5a0c4c05290050442212c1b4855914e6132441f857315110c4e189822101490c4e189872d0e1e183419383630dda1ab419a80a50a3a3bf42ac82bc8e5b040c0528221098e029480288530e3e08841b383630a3a040c84889d70d5a481c93d8549148a1cb47b48a56901f03ec8f3472d814a08841b3810313ae147434e833f089a2fe41dd8557057a313453a43138d3a1adc16486d70626203c05287190a3a4014110884906d215842ac82bd1ba21cb426481a715c92dd610f8344901f0c4c08180a5098e08821d2c10315310c4e1d280a5200a0884428836306ca0d9c412831318622dd46b989c7138a274440789ce989b13246d24b7593fe27c44f985fd07a64052189c103014a08841b283670626147434e87090ac2156415e8da5034e13244d7479d8c3e12b4a0343138e2e0c4a1d2c55d014a08841d28103098f0da454f43a582060294802884b1ee2423c110836525d21574189c9d71ae62812110c2c90d6e0e34193900510921e74189884b1ee2147434e83a5034e445c1a28145044247921d2c69d29390d2e159829a820741144378815056221b47b8908f1392040c34d869d14b9040e437881502060ac680280a4820721bc40a8103098e18548a687a1074a0b2435b83270622075437a871714b64f242d19143064e146c52e8a5921a650f452f410390de20548a182c90d6e0e943d0832706262dcc33f84f110da3dc489281032792109c0bd8e6f06960cd4771831103aa08d437a82b10e2d2dce1b289f48563450c28d93c90b4619045b982b1287a0d944fb4b73864e2dcc8698b751e02313a5b9cb73189a3c061b282b0898f3c041b484c6a017168ca1e4f019e021a6c5444f0190de20548a193c90b461e841d282c90d6e0c9c18881d506261b5c544857327de434c4208f0109e229ca780cf01152d089611281e4a0130d9450150058d3a)) (q (ReplayFast.packedGroup 6 0x19a41d985610ab243348b38ff923ce0af417985452026194c57f81a70a362b52475c6810d5a0b2c32091e715ee188c2d885f90d2e25844758b4092c32bdc34086ad059619048f3890593ba188a475d41d22d620d2165c2cb11d51e5635a8f828967187c25946678c5e43b2276c57315790c4e308914a85a71acc2a6831285972bdc0528d8112c2188c300923305a61a5c43088150d9a1adc1658a1a88cb13b47cf42d395ee188c2d882cb05a625843ca8c230b4e325c62e85a30dfe31dc2038905187d0b4e3ca862312c2180457b85a705960b4c6108c590aa232146c092330cce218c63a87db08ca155c61d409f813e441a169c2d311d70b2c53342d38d0218bc2d1859b08521e54169862312c21ab42a888eb0d5a1c4a550d1f921be4012521cecb0afe3a723cacaf70c460b2c2d38a9305962bdc31185b10d02168c3ca859b0c5e2a623cacaf70c4616c41658a990d5a168c317868120fa111c3078fbf04fe1e524b0c2cb0d5a2a7a482c5510c46180457b910b10c61f6c23280a485a71ab452182d315ee2b6c51a42d38596291451a8af70c461a0431b8559221621841698a368b030fa4358861d0b621604a1f881120ea3d744288fdd07921b3a475c45507d2485237fc5170ccf0fa427590f52229186630086b10c3a16c4301910b2136317c1e293e08c071874358886310c2216c41288151eba191c36783c90e5513b683984ea896716c49cf42cb95ee12cc31186190c5218049ba860315422bdc25986230d62186431486f710da1c748858549059613b434281711ef1186630184ed0cce18643018af709da1a5c895851b0abe156c61246678abe309a30cc62315ee12cc48286191722180e57b84b30c46180435886970c061bec052923310c2205433346038c462bdc259886d0e3a180491980a489672bdc34b860315be180c57b82cb0d62188c35686830d021bfc59788eb178618ec6c084cb178a183c4b08bb50966470c4378ba30df6110c809906092c3156c27648eb8c062bdc35886230d2e169c813886f102a23aa37fc60315ee1ac431186ad0d2e304c43788150dfe2f0c2d388eb9b021b3237fcaf70d62304c43788150d5a188c88b8bc50c060b2c37a86970d061a043178d810d9a168c475460395ee1ac435686030df60e645d546038596180c57b86f50c461ab434186810dfe168c2d38c570c5e23ae83e879504fe3eb237fc86f102a2bdc35686972299180e57b86ad0d2e314c62d9145230912ce5e18b7b17690b2e16588eb09da2bdc35886d50c461ab4343868109664fac0b8942f0abe2cfc37b88710c0625845cd86b1167e1bdc43890750ae63e7ca0789210b461bfc597496182e250bc58346ff8daa1bfc10c81d5126e30e483e8c3c8c0715cc6058b41161a2c648bf8c288967258416588eb0d5a2eac35684ed0abe2bdc16580a51b022b1c57b86970d620e4c37d886f102a1b4419786231f4e16dc2d385b50b46132c439871f059623ac35682db0ae206ac5cd886f0fda21c43ed90750c060fa423291b9096630e24b0c6ad059623ac5ca42cb91d62bdc31189050c32258488582cb1441258647586190c462bdc48284ed0d62216c7ae86f70abe18a45c7461995ee13b435886870d024fac2af896110c2216c7ae90270dee304c30c8629167a2ce42ad82d3167525860b8942f15ee188c34b910b22022b6c58149058d620da44b048eb95ee2f843118bf7020613b434b868714424fac0b88f55285e23ac482832712713d560b88f5510b63d746434f55a136442c1b1854927ce3d6a5f0cbf715ee040c27686b10c461ab434b86870d022f841cc832722ca4f744378c5b102a4f2486985a318ae41f40ea93eb02e22d04a1786ff16312fde57b869715bf36048954adb8a9a029256ccbf7209a309a563c54b14852af63028f5495730e7c1cc89a4930b0ebc1d589a492c3426c42d8f5d24a913b657b84ed014a25824b2c1031431258652d84ed834e2582265c6b1249e464c6c144b3a382259439284b30e8e0fa493584ed099604724b2c985080e2592550c369144125868ec8af70d62188c35686970d062584193839922564f74406851d15b621bc4368adf157a205438e90d3209a440456c8ac7154218bc9f449619572188c300896110da1c7491d4961a48a205457b86b10d2e2582333c6b10a3a199a922c6230c02476457b86b10d2e1a0c430886f209a48cc88086f7158e2af4550861927d12ae63568ab8a3b32bdc31186ad02064764436871d247e2ae28eccaf702061ab455c8af70d62040c37b85cf23b248ee91989aca3b32bdc34b8861102a1ac44b0cab30a3a258436851d7873a1bf2643c39910192bde643862323ae2bdc300869723b249c450b51d993721a1c64391d70c462bdc84d885b23b24fac5168f5d208a285a8eccc870c46475c57b909b10b63d748ec4af7990e0dd491d8c8714fa475c311860115ee1a0c4e98a63285e401c919817114a6216c4dc8f5d220549067ec86fca477321c1b48a2ca42b155479d51f98c0248ca8bdc51522f547664f48fff142d3fc61ce8ff0a3af2a7453e81a70ac226e28dcc54b099246e20f0c78103c145e68fc80fb22f146e628a84e48b1f1b54314844123b113ee2c784fa95ef2bdc5314bb38b4a2bca57bc6ad1536188c54a85f915ee48cc53e4af795ee2a5430e885b1eba1bdc35e86bb1766) (ReplayFast.packedGroup 6 0x7ac1038d43063a1a442f9916b06be0d8c5498a8b140a189c1bc837b13ae2a7c83b903b0f1545ae2bb857b04da07ac103916b1a86351c1a783d11a8945ae2bb8abaa2cf34141868d44840f468c9558206a29b286c89e8a30a297452c21384251b85452e8d58dcea28b15e494e51159b9216246a645858c021a842c2910aa1eb10842138daea1e334d498f8d489a7315dc549497d8aee15ec4be4c9b8aee15e42068557081530e65338a9f0a9a2a02613c57f1a7213846724b43996632e42708ca0840f081c554c5771871081e1038161067601f429b4207840e309a15bc16d2805081e46082111aca4b4c46082071aa608446b2820d1a7a36cc6e785eb0be615dc15b8fe719f2138458d8aa90476326c5a142b7918237640e28712839317942f993010bd601fc15b93b10392098a85ac98306bd309e4608c270e263762613c8c11b9e3764348857b0d0607140e691a90dce37542b58c26a13b376463bcc7715313f9e178921898b337646da857f1a7d05b60b4816d1fd52aa662c81db1759244659883971551243e2f986910af615e44878b3112220e3459a8fe706c11c0e864870324a5422e21d906aa0fb17ac2f286610cca37f4839c215171541ae1098afea0c315ec62e50539a6e329c22f8d34a09332cc2308daca07b0cac9d9503b8e3a426a807ccaf1b22117c6ca4ff5a55e33ea7e6ccbd1a264b246944fbf839a0bbc1334faf8d664e6267eccfd030233127cec43b15fd3e0e1028ff69eab01bc03582b89e7301dc03a8afe9e17355c698823b1959333e66683d1199d3c066a185891af1072602085f30bca099c0e480f500fd3bc623783f09ddb15dc2bc8505081939a6849909a9c3317cc2f2826505660ad47fb4da585c234e261dc61b0c3e30ea64dccbd192f126414d4c899a7e35a411d8cbe990b15dc03b80750b8d31e630d86a11fc931de2bb8c770b62169464d4c778aee3bc464a4c758c8635a25c4c6910d060c0c2bb8dd91a7e362c67d82e11711317e08290b484a715ec1298c5d8416073262dccb31a3e03840a5906a98af002c9e84c53890e034a628c10d25fd30fe6e884370985309e6138a7c987b069c4de4b8b88722bfa5c4cb8b170e169c5c44c39953a2a2c2d38a92985317a42f78660984f02946284c23886e414a610c0a514f9302e304933297ef3d442b78f4a97c351b41ad4bc3814a25aa5dac37725312eae2b6856b1e912e9e7768848974736043684b9d8ab214d25cdc629249918de30090270b4a369443846038c6e1b148f743c38d3217ec30e86b10c062e6c1e183c524712e6e30186990bf61874358872b27b621c41e7923c8c0717ec34c860326650bce1798f38972b086481e4b918d7a0e648454b8f8d663c025bdc6e70e312d061e983cd1e112cfe53e8d8115ad2cf60299376967718543794b398a964122397c6a70a961cba597c39324a52c6641e872327ad2c5631587aa96230dec9fd4b0d8d763f72584c6710db9277635f89dc8cff132435d867e8feb1b043fa4b07879e09ea581c38f1d8d1b8e2ff94008cf717fc807926c8cf315cc3008ff5213519b633c866d0ce619ec3714aff8aee172257bc4eb20e643e256fc6a127a91eae3d58adf0ce2474a56fcfdd0cd61eaa56dc36f279d2b662fd86dc95970b1c93a4abd841e073216ac2d504620d82559ce7503023892550ce19030239a24eec6251f992586094929322f924e60b89160920b0e5494448d9812200c204fc379013d207e1b383448d5b3604644851518f1188e2638a308a470b2c020803f0605139e165806f008200fc036881e85f30b2c17f82f90609027e16582cf1612027a179c6e71e150b2e3118af705e60b2c29182db0d2e029428b84c90d6a15348fc886115421fb43f9881509ce14b4368814d034e45e2291c5230d5a4292165c2cb11b123ae11383791f39236657b8a0f11d6236417948eb8d5a29ca46cc62315420292165c5590595158e0248e4c85e7158c17985231565158e0d38a5a85e70bcc291c561059512ce1b4913085e72bdc4758a5b0966188c300869705e6427429142f385e62882291c2c90d6e0da41c6878f206a0c9c89890f10f3e1ee41eb83110a42148c18c856301ce07c446c87268ac70e4435b82c912c112ce31188eb0c020bcc1658af70d2e16c4259856313ba313449c45638596158455e84b311d62bdc31185b10c020b2c34b890506de426c4318861104a205462687951596158c56a4abd95be241655e82cb120a18f43418ad91f5e2b6c5884ad9957a12cc4758af70c4616c4300869715b248fc4318825189a4fbc5ce4ad990a2212c412871d189a2b6256fc4b311d62bdc31185b10c020b2c34b821b06de426c81d886310c2209440a8c4d0f2a2e742b18ba4896712cc1798bdd120a23ac311860105961a5c3418561294e2b5c58a821b06de40ec5d344b385e62f744758af70c46300c2598abd184e187c9f18863247d12ce60188eb15ee188c300910b10c620942598abd184d2416475890515ed2b6e4758af70c46180416586970ab2296c2d88c4d106a20543ca8a58957b157416549dd8b6220d440a87950ab22f6a4b0c17b0bb124e62ae8bd091d71ab453242f38d5a299452d8af711d60b2c34b868305e628341938939114a228c4e48a610c22089c1bc86311f5a027e04f942e85e7283457b82cb0d5a1a1c3418681064e))) (q (q (ReplayFast.packedGroup 6 0x1a0c18d80a10f4e076c69a830305c227f2050c151121e028432c81f3009215ec0c69061107208d465980350e4a1c6c82f877903ba0034053418d809234d48d381af21a1028632c857d007e07cc02485f10be615ec18683091a123684027810524be3fac0bc8197031a02846698d1f107205445499313234e44a232cc577082636d432c8db3210e106c07b865d1f5236aa549c0db01c2334c65981970512023c06b80cc8b6b169c6d9457d86361e9c2da830d1a1233bc69a82e1035e1a443418303029a4b9c0f98049121e0c9c6da8a930e3639343bc823503be15f46d985891b562a94215842d1b5a36bc2b78b82954b15dc2bc850b08192a4e2bb841313d619646d949eb882643d420d89959dda36aa3d3c6910d06094c18091d08b6b33bc0a692e703e607540248d35035e0b840ee877b0ef21dc43d390f10662243c495871b0b6a36ca495c57712ee36d2487c0e7121e3572488c08f2521243e1e880db01c236446698cb311ef023c0584659842619642e348f5a5c6278c67782db11bb052c08e4853a0c208d4053461b83e60c340ee449b8542310414e435987322caa16ecd871a7a0b746cd420781b6039c665416da6064c346b7411b84122e2a065c17b02fa330a064c0c90196131c6208b008197126c1c585eb0be605b41ac89110542186c08d8a1b040e1a441cb80cb11ba2ac41b0831d18a2340c1878d428c3717ac2f9804d00a20a821acc49b14360d6408d80c9040e0e345af8bf506e60c741c28d6e86b305b424d838b121e05e408d80c91436081c2f986910bca15dc1ac82b7132a01c40218041007a24ac1c4831d211a09947198f6d1b0d05b650d83950935046e50d849b072a046c24d838b121e244208dc0c909360e2c2f585f30aee046c7cb829920c20acc3888c5e8237286c24d838b0236441c1c68a308237081c348868306060bfc064849b071617ac2f9811b00a2310414e8abb06c20e1a08dc2070d221a0c18182ff0192126c1c585eb0be60a64150804d0c35032e1cb838d158503260648a1b0936032c18483c91aaa31046b440cb8192081c6c540c9838a286c24d838b040e1a442bb89eb023605b4291837b14522fc45858397072a2b0c59a88530196094c06440cb8be615dc47a8c410afa032c6c38f011f9238ca47ac5eb0be62d3414e485393d6071408d816d06f6286c1938bf282db07140b68a1b09360e54554416d93d6286c24d82070d2205b45938b5f056e214a0b6c57b038a07444f58b290be61a4424d838b06c2286c1038397132a2a4c47b8aa511ea05b24cac995056e2bc2594ca1b040e2fc45498b0a8237286c24d838b040e17cc348857b06b22fc45858395166a046c0e88a9316bd046e2f585f30d221a0c08d82ff20c20a624f5c49b0f170e3450d461b957642141c3457d8cb2186a24dca1b13d6126c2be878b16522f645c68c5e8f172f645948c410936094c3c5820716aa362c5c48d55064e00fc1868c77169d2d565ec8b291882126c129878b040e1a44341906b00e2362c6aa832716aa0c345a7830318ef345415b925e98bf15dc2e1909c988315dc2bd820503d10ade15b80510bd617cc1d89055056d2f662be8712971b0acc1c34b4d89323c2a594c2070afa1c4c6fe42b78d220ada593c523125503262f985eb215a1a3c34885770af615e47cb82fb05360a641de80c9032e06448ce4b018e2617ac2f2866121392bee61e8a80957700fc2bd8579012e041c0184aa995f62d34103857b03a22a4c59449eb8f1627aa2bec57d0c470c9c54e457d893615f41bd82070bd617946ba862316022aa455d8d870cc2197c1298c811c662fc489e8c949577188c554837b098e0eec10385eb0be217cc55d8ccd0536196c8358d7b085e128c6bc848b17b244f46204abb851237f2554c37b0776071410385eb0be615ec5548d87157a131c32c8aba9603081c5808c771b0d2c062bb85c28c470dec0e28b0b227a2c9a2bec1c5040e15ec0e8857d1a62188c5024abb992e3c2a3f5c197022d188e0e287ea8c373214a08457d863a2812263c5770af608240f4449b8f16081c2638d6f1b1e126c34181c5040e1a445aa903b05fd126e1038d6f09360c74103857d0d2217cc1af8d6f0c3617ac2f885e5125640ba2bec6910be60d7c6b7861b0aee1a0c29182ff060205b47cb8aba8937188c24d8d05040e35bc30d85770af60ef40bc818d032e34749728ccf01160a1406d8d4501821cfc3b9857d170e2e345af91d10d4234cc3c791908afb1a442bd86830a460bfc180883918bd126e31182071ade17cc34885e50aee15ec341830d1a8a07a47cb820909360bfc6998d9b16022e1c5c68b5f0afa1e3a311c207063a35ba30dc04f00a2459a263c4c70c360714a0c461ba8e22a7a263c8d30d2234e43c585f30c360d7c26386d90c45131e34885f30f1634e430d835f0d06081c17f84c717ea071481dd06125c9186e30d903b098f44fc0e284c6a077081c34885230be640ec59a835902da0f0281dc2070d22148c3418301020e3fac04b857705fe3e5c2f585f3053641840e28a9e8c37081c34885230d060c040838feb012e260c2bb82ff1f2e06ec2f585f306ea27ac54589d70536180418982a3153231dc30d942327e12aee92f91668f1715dc2bd826d03d61e2c1dd8abb1a8d1e2e2bb8abb0f152a4e18e81bd1a611e2e2bb857b04da) (ReplayFast.packedGroup 6 0x1d2c3a8901f0826421c20b8dab081a13bc09a830d098e3522008c05d1b5a004c6bb814d023200dc34885770d06013c05e82870f521d2c07480e319a601143928771031634d418182e10492047468f80f9002206fc0e1829b196608ec6ae89fd0afa0cc449585b4853715ec2bc803d11b1062e02e8dad01d200dc05e80131aee05340718cd3008a1c9482f82870e96013c08c85eb0be617942bd857900821e9c6ae818b05b6047407c800b01fa00c468f80911966029c11a8abd1f7a36cc3318d490536190c13989e68317004c08c87a71aba01146bb814d006e15ec18392b103a235246d98235254d038e02e8dad01d20a1c3a580bd009e004c6bb814d006e15ec0c58d5d07c234d40208c511a3e03f408e82db05be0c1c95881d11b2235246d9823504ba1964659905f01c50f86143874b0316357402e8dad01d202f402780131aee053401b82e10492047468f800700223144392803d0ee232cc11d81be8317013c0098d77029a04643d38d3505c2092408e8d1f01f2062c628428780ba36b43ba84b501d703ac06f83e11aba334c6a48205840a0a1c7fb44b5806e01746d680bd002635dc0a6901f009235240098d77096a0c1c69a82e1110d12d608c86910aee1a0c7cb8302817b104c2118417132a36ba02ec01302321a44341805d06061e9c6ae83d51aed01760098d77258a017468f80fd002635dc0a680bd023a1d2c3ba81190f4e34d43e88cd3011612d23e8c5770af60f2c6da8da10cba0a1414482bb1a9208d48c844b580ba347c07e80131aee053405e811d0e8a1cec06d93ab02fa09b406184871b6a1974906418da72a3e62071c08501c6029a05ec05d1a3e004c6bb80bd029a046401b86890d1e1a442bb857b0af21a0c17082df1a6a364402087a7039e4ac485381d1060e09746ae807d1b6608d46a48cb301c6012497a87350e520b644f58dab257e42e2050c23f137d017602e80db122101760098d77029a00dc2bb857b07a20f2c1ea8db51b2236846ae865d04a62b4c1428d351966352417081af014209b415d823500ba158a05ec57703da08040fe8db31aba196c21c85c68027004c82f80bd096a357407388dd029606343b88747079a0f4c6d08d91069e1f449c990bf046a071469a838505b620dc008811c8fa3063425a8d5d07a636441e68da1069e039c0a580130e8e417c2f985e519661f4405391af00160b6c47a82650701237607a80f111b912d60c680130e8e15ec25a8cb3007a024441c8ad31a6a3644171814b023a03e407d8feb009e34220c5c06d031604da25ac0e1017a0634009905f096a029c0418911a76e334a3f5c28921c112d605e8235042203dc160865d1b69063668f80fd00261d1c0a59371023902f60098771023200dc34786910af615e44be8d4900920f840c68d5d03e2052c1e68da1122209b41398cd3009a12d405e803d01da023c01887eb019902f625a897d1a9206346ae81f1009202f401b8cb30fa2316a25ac18d1aba25f46a480370092004c3b883e103e2052c6d683cd1b4224441398cd304da2ac40c890e1219601dc0398487096a14dc6d749119b5a2ac405e87290e7e17c42f2872707a608d43e88db51b2232cc24c8cd32756347c05b834f08f61b9c1c3490f88c202aa46eccb319a61f44429c083014d1f462bd82350476473c69a418d831a334c3e88cb30106004c3b8897d1a920f8402480bd1b5a417c01b814b10a634d49c181ef0e521da439f890f030a23746d0490f8186129c0d648dd82f2243c0be8d0921b6347a3e8c18d19a60844009877112fa35241f08049017a00dc2bd883901e634d40f787d104ae2b4c15c8d1f04da022c0a5817d0e521cfc06047d18af620e469a821112fa352400987710e8e046434886831b220c141718c07046a4a440488d1f01fa04740a1882d1a11101607e88dc831b004c3b8897d1a920f843a3804d080a34d40a5818d007a023c7f580f911ee36443bdc2e30239063601b897d1a92004c3b883e1080a34d40f780bd0092052c82f8cb3031a08d462d9305209214f46d8418d9a6a07bc0778211057246241368da1031a0c3c5548d08880b0134108801320be15ec02089e3039a20e416d8235196646bc97a81431a3e314468443e19b5a15ec07580df01ca35746698cb311ee20e44888d911a6a08d460340bd88262b0a009c97d006e35240248b011a12050c5498b0b0e4a004c0748dac8027004c6a48b011a12050c549803700922c2c39280fb07c209b406b87530fa210dc21584391b5e36ac6d9932b09e616240bc80bd080a314c66940139a922c046848143152600dc0248b0b0e4a03a46d68b01161634246a4877b0fa20f8421b842b087236bc6d58db309e648b42c4801308050f866a48b011a12050c549803700921d4c585872501f61a2434885770d062ca46d792b907c236ac9008b2726552ca66a48b011a12050c549803700921d4c585872502c247d407d8143103604d4593c30f1b42243c0738d5c961715dc2bc8413158641cc6d9841b256a36aa561c57715852c065808aa91ab92c060738d4903e2352402480370aee052c392841313d64d1c6d94af18a0604f2561d347210d2ac62bb86410c86170c6d94aa982b24b82552c0e903592a4e0f881f51aba24ac6d9490f8302334c077828921c205ec68f4659809207d4392457d99de31046a486910aee)) (q (ReplayFast.packedGroup 6 0x452c2bc8dbd00961ff465e80350e4a0184394905f0fce1da40d6817925560fd403b845501524e0c258808119ba121c06747fd802202f43f1c57918d909d600880bd0af21f8c13a87fd18da32f246ec0fd24451ff600880bd0fc609d48a2857907ea11dc65c8cb7195a1b2c2b78a7c8fc717cc2f285770af607b43f181ff040207ec0fa8d571a62350c0e6825325b51f8e0f685770af6361c0f981e91aa509d613a892b002202f48a2914b0ffa373c6e48d8701c200d4008857925560fd4214807700fa11546de804b02aa217c3f18fab046a12dc32082c0909f33cc8f98d228ffb4bb413ac92b002202f48a2914b25be09d496887fd1afe213c2148db8909f080407080350022012c16c8735006a1c943a3857b0af24aac1fa807d08aa02a442f800b046a04740e68da48ffb004405e914525be24ac2b78d7b040216f629e8011017a451407092fd0b7a10a46db45bd810a00d42bc82d90e6a1dc4054427581c200d44958011017a45142bc92ab07ea10a403d845523e64bf404280a90e6a09d416c8db90ade36da13ac27504024be221ec3d5195902f60088c8101790f160df8a408537329c9718cac817b00442bc85e5017a17c424083f484eb08040fd8d7b25c634da05ec0110d2215ec34183c504ea03a407388f51b8e370c6af808f107202c469b8d95017a33cc18284df05c627d213ac011078a4acc2bb827522962aec9798455255610a4034843d1b9e37546e48dbd19f2137c52f829b106e0ff414384b11a521f8c3a493448537137c836932501f20a6c694443d80221a3c55d842925564bcc22a83c504ea17c421e85bd0a8d1db652c8a5f07fa291a2dec069256615dc143829b1a1603e42de8db91b6e33c426f8a5f14ba16a499b45bd80ee4e4c2d7914b151a311c2f585f30bca15dc2bd86410cc620e456982b311ba213c48880610fce208c25b91150b7910f6008868f157610a42d783c504ea452c95986891b9a33dc6dd803700961db469382870a2210f4561476d80222aec2148dbb078a371c97984550b5e2ac413a914b25662b3c3fe84ef0eda336c0cc813c8edb05f43b647fd80220f14959827522962aec2d792f308aa371c2148dbb0ffa004c6e647fd8ff21ff439d922b1552336a561c57714da2b0c5354acf9a2210f48314ac38b52169c9c24abb956247cc81241c3809e070a558c01100f64aaa13ac27500212aa60be933a9527019c57f4a3d83de35024f5c0e701c232aa4f3c04b0092352a4cac43d1b7524ae0a981511afd24460f68ff7100523d607492ee8edb122c3b648dd806e00e467248d9833a033241bcdcf261236f2407c65d0e311f46507810314451ea607f8e6e817b17c434780bd0a8d1dc622a83f48e4f08547e0465985f64ac22dac26f14f915f632f8c728997225c4618103111d12d60a1880e88af15dc22b41558832055222bc65b1ed910f66e684f31a2110466ec8c751b950f867bd881a878b15e42188ef0850f013c086829a84eb15e499f423d83d2354202ec6890d1e013c0298510802308f453e801119de01746d6856f1b5e4a7c68482bd050e156c4dc405d847a29f46da8275019215dc1e28daf0ad636c45478a87204e21b438e910b00ba2a6a1e2c23d002233bc1e7855b0a06342414389b8866310dc96a423d878a36ac11e855b057a36bc6c0801119de4a7c68484f314b10b7e2398554847b0f146d5801119de0cc411e92d5264601dc15e80251db108f61e28dab0662004467782750d121a3c11e849701e215a40678511004a44ca11ecdaf078a36ac198804d002233bc2f585e505be08f46d9843d0cc61b2c0778b491aed08f66da83c51b560cc4026801119de2aec13a8713204a09d411e80c8878b326c954842f085636bc6d98dad0ade311a198ccd301b609d4064801119de17ac2f883f90662121c2ab84a3027234240c08145078a347c29e8db1079e36bc2b58b3e879f057c9a743c581fe022c99c829f0e7a040ca2d433187f209d40088cef0ad20cc46d683c524be34221e2c275019236d4344868f0aee04b40c085110a2626cc4da85a7099636cc32b89b6866309d42b484ef0916292c0088cef0ada36c494f853d1a12472468f42df8aee170c5468db284eb09d46da4287802233bc0bd81811a3e02f466942758ab215dc0088cef0ac204e468487091b42060c4da85590ac215743848da1002233bc09c8d09030626bc2bb8579082236ac13a801119de04e468484f307fa36bc567815f0a6a169c21d8db284eb2bcc57183fd15a109be2bb8c7c847b36d42bd81c5157a34d42d1857712ee1b9c6ae8d910472273c1e783c5237d070e0828fea837f15dc51e418b9e8e3e6202ec1c50dce36440088cef0be61a4446189d306ce017451690b5196504d61a0830f140d03ae32b85c281c711cc9df40bd809a2aea02ec23f047a34d48308d5c802714946c08528802300440098d77023207f40fc8d5d0f4e34d2008c05d1b5a004c6bb814d0022342407d80e3196604d408e874b017a1dd40754135802635dc2bd82db05c20b7c69a8d9104ba0742071c0111a1203ec023805d1b5a004c6bb814d023200dc64e85eb0bca15ec07280bd023a0b6c17082df1a6a1e9c18392b103a235746a48db3210e198c11a81c5061a190c42f8bc10e4e2f1422b827504de19e205ec0fb008e36b40098d77029a00dc2bb85790e8a) (ReplayFast.packedGroup 6 0x7a23fec06b002e15742b080ce8fd701ac00b81930aba033a3bfc97b128e26743bf84d88fcf251c4bd899d0442255a3bfc99d128e139c89e82cf12ad1dee2b988270f0642aa3bac2230c2a4c023b8c051009a17d42f682a08edf0f6c03087d723ea0ffa0b4c16905ae500a088c11123d609223b4c0df26f51b2e8c182cb0215081e6108a5a8347068c51182070aae287a0d1ca2d0a2e28c416589ef0d2e289c2b981a31441081e1038a2c8b5b093c88242078b5a145c51882cb13de1a5c3588b9b10de205410386d08b5b16b451645bd8d7a281a2d6cd811441145e51285610683069c4d342898a9a3bd2103c321140d068e36a84c90a2e52145034135838a1552068c4e123290166344868f0a2210ac95c405580b2004407080db040e01544598c9f08ae081465e8ca90ed232d41ed858901a2328c9db8ca501fe05ec09a81a308062e5c90f41a38ed232d427784f3079e32e209ac05501c2034465180591166036c64f8207040a32a422b8cbd0ed232d42c493b7194a05ec09a801107b6013406b86910aee1a0c65081a309e632e421b90510f4e32b41818ca705c20c345a941a3a442206a068c0e100aa081c4598457197a036c64f820519521da465a8589026a013462880d0826b00442bb80410346262a068c05501c2081c06d8c9f040a32a44598457197a1da465a85890be61a442bb8ca5026a32bc1af8a29068203420d1c57f194d04d602a80e1040e036c64f8205195222cc22b8cbd0ed232d42c480110aee094c653857f026a065c0d18aec826b32942bb8cb102fe066457640d199620a249dc4055840e03a406b85bd11ea23dc026808f040a36546a68055026a03442d683c71b4504d62bd88391a6e260c6798c07046a000a068c0e90b7a343410388f5040a353447b8d9501ae17cc3488d2306be034409a8da281a3023c365405581d216f42bd8207107234dc47a82051a9a06bc026803d011e3fac07c88f700aa035c2f986910ede1dd43a5877b1a1a1dc46d1828921c20334068856706be471a3bdcd95007a070c3bd8cf28ee3015402b80d7061e489a365c28911b116f61038c4101b616f43b885bb19aa0044103845719ba15ec41c8cc70afe33242c486cb042215ec41c86910d06337c32e850923511b2e66c8cdd0aee33343658c8c8ee3036c2de85bb19aa0044103845719ba15ec41c8cc70afe00f406b8577086e4d0c6618c41199216244c69051199a0c345df45bb892216ea3b4c4930b7516f69db808f0be21a3c45b85468b7715dc2bc85ca8b5b065c14480cc88af10e422b458587b60ffa21ec77f0261081e07380e9040e27ac6af808f087a22dc6b1443d81ce004421e84e319d227ac103804d13061524812443d81ce081c4f580e91abe10f40d581a315ae1524026803d011e3fac2f8868f0b0a356c0c885468b0b0f2c9838d570b0a3f9c6744585825a1a3c3488119232a045c1c68169144110f69568d00877307b40ff820103f60ee46ab40eb8aee03aa214c43d19550fd682f874718ae02a216cc5770af607b40f492d884eb4aa46de426f81c24d148b4935c817b056c0bc8af080b7105c80f4011802243cc0088579267e09d4137805b1b9e07d44be8d4e80b709bc13a842904de0b640fa83f504ea004405e91450b0a35342b7805a8b0b25f413a43b98be617942bd8d2f1f7e278a02dc3b900b6015c0f6857b19ce4b64654880319fe278c0e682db046a46bc96487671a3206b40c08183199216b46a343b980b6015c0f6857b12fa339c654880313c6073416d823525b246bc3b381ad12fa200c1298d45078e351c0bc81ed0be61a442bb857b050a20b486d880305de0d7c68c83b902fa0a2466442d987ea09bc02d805703da09d400880bd228a17cc2f2857b25be33e416c89e3039a0b6c17782351b36161465e8267235e1d9c0d683c71b5246846898fcd030233742d6c0ef0fd5161613a826f08530b642bd883912fa4b621fac26f04ea4b8c16cc97d100509be13a8011017a45148a5857904de370c16c8c6d02ba32e48f98d2524fe4a7c68742d984de10a46dc82751562004405e91451b8603a46e7914b0af216bc67a803705b21c9439a874707ea115423b8ac319710a6e0bc90d884df09bc00887690af20fd400880bd228a15bc0a984770b7a32da08ac1150e4909be00885790ee2004405e91450ffa02f40089145229609d43b4842915762ac40a9831b0b0a16ec14d826f0e4a018482f87e726ba16b467894311a4116b68a28acf25c60574955884f23e601dc03e84b70916345c66286410c86346c1608205057e08d468c826d0b592b3e2438cf319c612dc2458643198233a43f1c0ef276909be558815306360a6c03087e71002208c13745bb8fc600422c2c0bd002245148a582750ed210a455d8ab102a615e401b872500c2417c3a387e71002208c5618c6d04df054c00891450a9215dc65b8cb5096e122c3208643193e32ac07782110582081415f801304de08d40e28ca904da0ff42d685bb0b0a320a561c275002202a4005811d05b631ac9554abb9562054c18d8011228a010c2bc92ab07ea01a423b88b305361c94030905f0fce12c46db8cb726ba348c05493831f26335c2798c511a190a6e01b8039006a0a6c6504ab192fa279a3fec0d711ea22cc0479362885310a40084769802210a400880bd228a372407492df02a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb049988eb9125a1dd414e44db89b623b400c86010ae6136c2c0801705621a6435886d511c6088419388e50eea23841b982c51fe61b7226dc581002e006415886d90dea01b4021806f211a1c442cd85cd0c2e256c26d83e9067625041938ef28b9b42342cd80170032088c158803d0082099498082a306c6136c84d88670e42194c4a0459b8446005c00c82b10d321ac401e80410c3a17ec2cd826526020a8c1b18ad921ee218c41286470b620e6449e459b8b02005c00c82b10d32185c30c8581002e00644ac84eb10b63d74801893c8b030ac400c801711d242344b983c30b6225ba26dc59b11d90ac600b801912ea1a8c15888f12202219c39088610f2e0dd430486d500da01bc4a1833b0d7a4f541cc8953297e1dd42eb892705c20b1417383d710820a8c26d8580856300644ba86a3007a0104111908d152a17ec15884eb0dba25741b1928c8563423454a801710b63d748018942803300642e687e500320ac42e6872f1006239c17985cc8e5f173400c82b10e5e1fc444980170206531449947f1802e00f4020891f11c2245c111908d0c2e0994401892505461fac48a472f8b9a0ac400b93e706f60dfc39788e48b9b0ac400c8017007a01044cd895f11e6088c846928d0c2e09944cc82a30b9a24a41bc899312aa1fae1c992468b9b005c15888f3211a00f4111801912be185c020826513321874151928d06c64cbc4a242b1802e0ac44cd8979046a1fac4aa94c50b9a24a23f5c2b10fd61dd449447eb8562266c4bc823500da01bc16d8371067a0e24195869d002e1b5401f80431ada3b6c720894509c2136ca4242b1803222c43f2806f00da0ac416d833d037a01043f5832b06e23a7a3f5c03f0082010c1958ea71d4638f43738ea509c6228a158c2b10fcb2574179c613007a010c17942b180da01ac03780710562139e9f392988563005c158891706f62524081892e8563139c3f287eb002e1a6c358803d0086244c14e839927ba249487189190c523f74437881505611fae1bd88928fcf3d745cd47e592360dec4a544e786c608d400b8103043631fc499801709ce040c01e804305860e4c3f2834512824104871887506732e6c49842f3888e154c241412f8206244a00cc8c7116222fc19c83e900de01b419d801700d60064179812f046a0b041938581807a01040218ea31bd208ec75a42f38d4e16044a0412f8442512c4a8880311dd006619c83e900de01b419d804300e2423400c88e3064e14dc6c08eee80330ce400c8775025d00661f4806f00da0cec01e8041008601c43f38913064e3a8c6f4823b047e308429b8d8105e600623f3c041008606f414e8ea28673005c036803d0082010c0378ba912ea25bc499869b0206252c3ba891b06720c841cc93dd12e642344748371037a378c7518e9f1d4e118c3738ea48033152c01f804300321fc432e8ed085cb0c8416282e48f5f011c863477f97363f648264775859e139a3a6cf691eea2e6a397c10311c5194e1cc832707ad17361c393e68b3742344c7435d8bf61b82170c29d124e0c744a1429d864e0cac48941c186d240220a7c1a71159006e2fd885c802f006c00b87e6803b0cac7234019807a010c00c40178036005c00e40198a9637d479a40178032005c2b08176803b006c0a7801d12d601b40388537038215644b341c1926625d428d81c0803b007453e812f91260884445401d80da00740388537025e157414e84ef08120d74110893105c224fc362939b034e2352170c51d05c10d7628e81c112590b861fe8f40838301b403781c0853b0a744a68565034e235a14ec2210ab224d20e0c33b064e3bf2097c9530aba04bc2ac8980825f258c4a1806b00e21454097908f11e2423454a84c3095a3d22097c51512861b0c26487af0fe613dc097856111b5053e00d814f0382254c4a1898705c2261c14e863d0e320d742ab898086bb2644353857305921b5c26486c30a2a1cbc7c5895d11e2110c8a342e192c60a74036806b00e214dc261829d152a12b41c68709007e010c7928f2909c2394214ed08d0e1e23c44cd86a30f1e250a0f7c3fd1fa5070600d814f038242343878bc31b020a742a682e111c620bc432871f03de24bc1ae89310aae24d437f893c86bb069c7bb88d50aca24d20f7c60f03dd0b862a6822111ca401486f882e83df153401e804311c620bc432871f088e39f423f41c18036053c0e08951044225020e0c01b029e029403780710b9a006c0a7806d00e214dc28e803f008607042d88e571e6e138c0f78f4e853b2514110895483df00f46fb80411d5600fc72b806d00de1c6419d86e71df64f9c3ba8f1b05c208fc47041c1927a08844a7414f8e12252c136893312ea01b401f804100de1adc19382c9071a0cec7508e431d0e0a744bc836922621a6481a814f0f1e1e7c42591f106221d340f781c0853b25d403780710e1e25cc4b785cd0b623baa00dc77f076608b400d86d906ba166c3fe822d0766166c31e806f0fd60a8414e92bb0ca61514a5947fd8db21c621aec3b3045a213c808401b8efe18f41d9822d00360d7480888b3104e1ff414e48b3845a213ea34908d0e31209e035806f0e1e0df4160401b845a1dfc1d9859b0e02231c00d880386fa1dd22cdc63d00da01ac0378071208e3e543f582a0803718f4035801b00de01c438782c10b9a0a7414c918f0b36) (ReplayFast.packedGroup 6 0x5c88b88b0802f091c00b8fff1285005e01f8991002e01ac037801d057e091c02088710f0e00cc4a98fef11e24f5c493837b27cd00ce00e8a95048e0a9c01f8991002e01ac03782bf0082010c2fc8871104a5074521886d1ee21e1c2b9821f107a396449383c927ce23c41b186e50066091201ec8bb003b007412380bf054a04bc45f86b1182621d4390803d12524f9c1b18653128900f6458812f00da01ac0378071007a0d8c273403d848e0e74315801d117e1ac460988710f1a2e542b98605066e02343068219054a09ec43a87210f0e04bc11a80171eaa01b4035806f00e2194c122824301b6139c020804300de01c40198ecb1486116476b80a903c21ce2019c43f007a010c37384831132116c22c8032825f007411a80171eaa091c152839d043218ac05f86d500820dc45cc812f0d72266c3068991132e181458c81bd0aee18bc3bd89531d2e3a6421f834d0bed04be123801d182621c43c393d71161007612380bf003a0abc306812f05c24c04113889285c3007412393e711c223c43588c1310de20547b18d8111d104be43e801d289a4f9c170812f124d0b861518247003a4f9c17093b2855f23cc4cd944d0c220a8c98093e7044e24a481e8954803b007401fc0bf118d00761b1806d00e2119443e837d055e1b9c29b82f300de01b419e803f0086254c48a801d12950abe1be8363048e0abc15182f312a62454358832b073a3d7c8b942f3848e18ac10f87b3110a0b1c40b86b112850abe30682470c5600f4020826520fe085c2d184d507521be440884d7123e0bcc157891a89af091c1638581102d13561238953129e2454358869b06562e9c367446586c6091c315837f06f6239410f87b311c50f2600b806b00de0dfc15f944c817f005c440888b08ca02fc15383c888cb1a8c350896e87930f2405f85fb0c3a00f40218fff075621c44f088250a92504c32443c988ca0e741e44465817e005c47f890309d6216c7ae900311f50f2644c88a3017e18743518551221a222a1bbc3a909b50d0e2a784af1e9502fe45d80bf048f005c44040bf879221f405f8247123e20a442d8f5d1ffe24f2123c06d00d601bc0388bb5043218ac1bb86d500da01ac0378071213619e44319075048e11647b59298848f426c42d8f5d1ffe218c3c383770432181c12381bd122502fe1e4801708ca0d0c05f88de86870f241bb84650c0e18ac1a188ed129e08641b7853e86870f241bb84650c0e1a841a188e506d240aa1a1c6a10686224a232c017110222c41ce82cf0a460c6c165803f00823e041b184651cd20a9447443c9807e01041e482cb09aa0de47c044d587920ddc303801709aa135c47e894f0c560e7435090f70d7a24b226bc3770c0e005c84a84db120e2b7c47d44d586c64f9a1e4c3770c0e0f2426a84d70b360da48d6459b8c22166c1b19301044e0dcc48a459b89ae135431583c906ee181c87b85818d621af44a144d587920ddc303801711f21a94483837321363ff442d89091eba3e142bb84d51fba18a44808acb200e23f226ac0170d6224321e4c01721310dde232801706ee16042cd83c909aa23fc48b88e7073a2564300801711fe18ac01e8041229e2524113826506e60a8c997892e89ab23a426a8017073a240a26ac4d50c0222c226ac91b007a010435285cd09aa21b438e86db0dba15241b1945116b9173635889748b3716041bb895b124a23bc30b898f0c0217342cd86b11529173600b890b075625022cdc6a5002e242c315914f21ee25441b18227260116061bb846511d24f9c1b183790b0217542e78601129e1ecc49e4581802e240c4b790a11295136e10f8b1486ef119426d83768a7f0ea43d540bf920e23f447d86a1017d136e4b786a1002e240c1ba82a5073a0d0c734894b06360b3c2914377802e0ddc47c891f0c560dd41ce924121350dde00b86a506ee136c4839101037a21843cb91cd11f5136e315882910b63d748eb44d78d321a9449344d5802e00f402191731fba23fc31490e31201119644586bd0d46081c29f88be87ef076c5c843c98c1e18444734339a0360ac67ec8b50855f3e7c48b42a987320aac7af9002853b0e64847904110ea20320b7c61d0c8d00ce01e804100863a6c6f28ec9047e1b9c75d40198c3a3fb200bc01700320ac434c84db006605bc499810312961dd448d882906ee06f419082c5170105be019801909b6005c15886990d6205bc14e892d04360abc431886110b641d440a8f5d067224bc15489410c3a16c45de872b0d9e0f247f24339a0ea15cc36a86ff08ca248449b89350b4624fc2038930855300f402190e306710a760b7803309b60064158822d0eea244c41481bd10c62bdc83a892f07ee432449f85b10aee18ec7d6894082df136c00c806d00d601bc038816f176a1dd415880170206224a0b7c2b1064e0ac40198019002e426c43088150daa1ac426d857302de1a6436c90d30da22f1c14e884105860aa429186af12462c8448e42a980da01bc19d429d80da00fc021806f09ae135419d8e4482df20a41bb8321058a3fca019c01700320ac426d86992202219c3908861102a1e841ba86090d6209b4019829d127a0c9c1cc93c92286194c7fe842702a607fc15485b902de208c0238060853b01bc036833b002e006415884db0d32440442d8f5d046a1b6437a806b0c82187415590030e22)) (q (ReplayFast.packedGroup 6 0xbb41d18a1503760e841b782c31382086c1b3867a87470e8c54e8a87074215cc53e855914c6158453886a70fee26e228bc21b06ce423c39186d487470bb41d082210d6e06ec53083270d922972176c2ed07421a1c30686ed0e1e0e8c50d913d15390e8e17686870c1a1bcc2a48517142e28442a98a090746069c3a6880d934a1eee2af8a0a8a2f0bb4343860d0de6154c17686870c1a1bb438783a1227a145c3e681bb14822a1c87c8a628a2f0e84437904487430b3c1d0851714610e861678a07145a0e845158327144a1adc1b782c3101a21bc3d08815062207543dd851b1446289c34d90d32792402c51447bba2861a6c51343a1859e289451683a1143a288433a8a2687430b3c5038a2d064e0e84517836f0d0e184c2a992070de6270c1b182ab07ae1eec40a8647144d18de19382a887430b3c51282cf06de281c1d08a31101a21b438e886f102a1e8443888250d7a1a4434682c31126153c50e88db144e1804350909b2202270c31b86690c562384471862f1f5a085ca3a886f0f4221c43c68b070621238e51481db07a20c42470ca2b11bf15b483446378d2253242428eb71456287c31b8a2891b7168c51686992791224e8858a2687430b3c28b436f859e0e84503836f07320e9e2b08a3087430dbc2b083a08747285c508851d14190e861c6839314350e461c883a7074627621c8c9a1074226921b7c36f07220e344d2436f859e269c1cb8a06868b0dbc10d860916120d12224c4491fc105ce16581728f530134449414981fe108c3d48d810291128e2f885eb094523669d4926291af11bc9b780292535235607a843126bd1776165911c8387177432181c289ef05140a984f6919f1794375420980a2082403f48c79e1a525478b48bf895e129c52848bb94f628e42548a4a916708fc2bfc57f139d01be0378bcd095a2f22458ce851d22190c74a424596f22c6c1228be2915b38c406c8df29147080493f489980fa48722dfc57f084216fa433cabd05fd218e358907885a30b440e6481d899a305a30cc54f0c311ff634e8ba286430c8435b86d08f07187410d82ab07260d9c998862123b620c4a23461987321af41b482c90c324f0c42d92348df31aac163867e8dc301ec89046d3841e085418146cd8bfa12bc57245818c163f6a158c2b11df114a60428164844b088c112425181ea0944049c09326f90f7e2b5815307bd05260a4852920de01c221ec0e90da21b342c0905684d703fc135400d806e052c073871a801707c470e873f0182002c006843c8cdb082c17f44938856124c9d24621843618741558bb9281112263388ad884f718bc30685f6845f10e426240df8cda087c36985fb0c420a9c370886310b6219c3c6882510563e14390827d04f641a4a0e94550df20f5c06f848903ea08ba2bac03500720aac12043aba6621e0c36a41c38aea20747f4418987561ff2083c0ff0312059205fc107017d005e00b81c29127005c61142b7802e0ada445c0171679221600b8e7a9103005c606422b802e08aa43ec01727e521de00b93ec8897005c225485d802e4142427c0171f1d05ae00b816a8a87005c2a14539802e14e2420c017217120f600b8f58904f005c8254823802e3d6a224c0170891205e00b8fea9023005c7da4031802e00c203fc01700fd1ff60ed87fc900718c4a3947fd93ba207488747f58c521aec37b8f751eed1fc698786ec8fcb005c21b904280b7012c02d43f581c20fd20aac04b02a91e6e61380108ac700e42b145d98d6e1762118c61118c5027604e82308ed301143b4477b8c022b7a3bac54d158d19e634d8678801f050c007473981fa4b0a2c2c4150b091cbe1ba8c0a808710b4021471181b64eaa06cc0d91ae11bfe165911085ff0b2c17f430585960c12180c2cb06011abe16586ae8df30e9c8cc46e58596277a36ec2cb21791b06360903e8db7038490746778d3e19da36ac5ff24d91b2e34f91528d931a6c92146b98d364f8233cc6b127b9191e34d93ee8c330e649fa404180764d22007c0fb0239001622f93af0e6a02a4002800f00811816165830680b703a402d45d788be0ea22eac3cb1dc505d600b81752049173e45781a710f5173673f81811c69170636491ee8b37060473c459789c603ec0a1922e8b03054c0a886d08a7f46f47ec8ef88463005c118939c822306bc08844a1894212742fb430385960c0a291d065002513ae2758d8114fa145457144eb95ae2b5428d8adc89cf0b2c7c4410f82b204dc09e850d021d034e2e08fce813342c406980cf098612fc04c86352741136e00b9112822b00d408a44d782f604ca26ac37306ea26fa1ffc7410fa6030c00783fe891b0f6c20a83ee88cb0574874445b883a00ec07481510e4910fe01a80d90e35103619581208793057ca5e43a981c24d721b5c15f0d950cde2fc86b50a36313a179c6b50a36360a170c61f104a1f7c254848c855f20543d086b70642392418885a31725091e54f854f150109161b5833f18aa06f412287931f0a4ff4929424598aa1aa48e68bac83c30f543cd414f883e0faa097c097017f064c0bb408d807245ba038c149026501be25784a917a901b613082670366073a035c017009e41c2021c5050b2e00b420640418076117c20e90e4802f005c4678561029e21da01fc5f508fd00f66c08ed280670e343fa401d9eba30d200bc03d048e) (ReplayFast.packedGroup 6 0x3ae4177825d0395135e3b287670ea2417c9a5813288f314f4277898b116211e44a6814501fe04cc3a9905f12124bda23cc94d028a1e0c07f8133095e25421a8c0ff09ad0a26373897a834326b44dd89b113561a8c14440d581aa257c2ad88cf002215dc3208d691bae21ac0ff80550b6a242c48a81a10a9a153c02084ff1b7d035628180d4868713347bc4113888a11e206ac95f0ab6263c06a811306a2057c8f993c111da0d0a1a8c11301aa263c4af815f1ba247cc7f38933278252041a8411381aa1b940af91f31ef1035606a898f12be156c3208dd129021e644ab8941128a145c27191ed11da26b206ac95f0ab6263c4748dd1099a155c7bc84472106140406a843b0b36260206ac8e90b8e0354357811291d3190480a879928fa25044748206931f19044c6c557187d053673c8e5501f605324c5c50311d926064c0894092bf19042ac871681cb26e44de89a702062692002c0e50009243e072890e8f07038483144658bfa1e0a05fc097017d0426084846489af051426b41918322257a24dc5eb0935236610788d884f715dc13d46e58d160daa359c6b30dc904560708114895330dc2548c18930f2884512854d145d26064dd89b112b715344d6490985563b3a1a8c8ed1211044e34a811306a124b62a3892d12b525ee32089798ab21c524a5c04b008a38b2474c56d11d223c2499c15f23060dfc0c54909916225244a08909129624ca467c683119d254682e83a8923b374461f891c86173b1c733830b1d7107860f089511d8d255e79e89571d9509ae045826a92df15b4552444588661114a404517928a145c4a449198996234a221c91912dd09568ef825526aa12642218bf892eb3f7c7f1816e85fb26e44d193cd134d0a7617e829d060125ce91b864885a30b440e9496f983e30724b5c387070a0974181496781c202a24b1c96302c20c024b1c30121ba0c12225c14b028a38e20a6c44b1dee39547a58f3f1e66053499648e7842242a2321ce6703063b1a2cdc8e71202190c2cd495f8526432a4adc95b089628d43ba8a3886a302441a8817692bb0d0c45d859a92b722ec7a54959937226b44d28221134d255e3218f32888b11e43098481088a0fca4aad11f13860dd45174953836e07922c4c5891dad25461e58eb8929f1a0c348868f1081032e0658cfc929b3a0473386431cf1162675685891d9923be47790b307a23ae21a1c9bb13520d0c4d848ed916205ec47688ff0c863a02492c127021224924a5c44b0ada383a4a4cde71bf6190c6f949479366249c4dc85b11e99251671f8e5b0c8639524a1c0ff23c125067a58ed50c863d4a49fced51c7e138c765493d84ae508249ac9351c1a0604730493794863b5a13ec2a704f924d60be817b1c09171e3208389070e1bfc16785770b8d24ce4748ece91ff23fc74245c788221b4c2e34931a8d20e1a062c27701890e0e16d83828017051c00540b5812202d201fc5e9007d24be2b69464921b513c4d2447b8bca17c423d44838bca17c424142d185a20c0226ac4d513aa0dc450142d185a20bf224dc5f30935045e348868f022d23ee47d890d09522b32005c30d001524b62199248849b096412649298c822dea1c8c391134d0db654d8a2d06da2802251d2a90945249e4d484af136124960918be10709248e2f285f304d124865fd8c2f17f612a4608491f8bca17cc133491da71a02ca48dc1c1145124662d885ab183522fe32089189177190445d88bf095a28ca48cd2c12515035630b84808137026c06a49178c3a30ea12fc25f27011a1e3438a7c9227244c77283c71db924566498c99191d23760a588dc887f073c8fd843e92270f2c1e88f02921b23ec5644909921205140a88e630c8639c2130c01104c232ac6ac8d65116634ba485c90b15de16ac576456784aa159c96e490b8b622eca484c14502a239b208bc117102d241e14182ba887f15ec34a40c5887e1cec0624903845a0ecc15049019c2e060473348ff82f6399a429c03725e1175e6f988531c61160e7428de70bae3b2a139c2730b0606140c18dfe91fb23f47a6841b1e7d23f621284171e8923ee25784ad158923e607080e901b6376a47ace611cf238145548e768b37166c71848f3809a03b403f420b8416084418148f18ada3b3a477c2a307a642ca476ce9102f639e2474c3d51ded15fe0be9358847708ec2bf48e79d02060471b48e58af61a440e6830291c70a4c02f48e181024a9246dc74708b5224e30791548013052c9a288dd0e9600243e483ea8fef206c8bb91fc8f9b10b4282853582b614d22c2c7090e25122e2f285f108fd11f6245933b08fa16123a7c0e50e361ca439d873526b2129c05447239d5e07c475c448d8e9e1232353c20128c51a1e54a84af095a2ff233dd18b13de0d9c4df45839cbe0604704427382fe05f40bd8e02801709cc00545739346069c4fc451789c6118c51a4187830e4652225c44b0a2e37e422e8dee8a2f117c2308f3a88973ccc6f984631e950eae70b848b1d990bb60fc81fd1d39001620e80048587156c537429d87420bb4161844b0756285414e89d08757112c16181bb07420eac1d082c30206112c0dd851713a50eae30e89c104360d9c1d5444b85860bb46b983a38dea1c5a161c2ed03760e8c4478a150586284c50b8a110d3616c42fc85830f9a20d43ce941d141627642258bf88587))) (q (q (ReplayFast.packedGroup 6 0x27d41c986bb0df621bc40a905914c50d261c986bb0df621c43ed855f06ca0d244f889fb167227ca1a4c6bb16ee146c12843478a9614743a643458e2e1bc2146c0b7051a30f21a0c6ad068a312a146c6ef05960a340d38340851b1a14990816305960a340d3857303460d941f043458a3614546304341957e2b8c56a94c515590a3635d851b0a2a13ac5ef8b77073e43fc1a3425187a20f1c97586d0816f02dc128828d104605c4852834115f60d14534882302e21aec30e85fb13620e7c87b86a114ed0d168a08ae686832e1459b9107150229ec1c58a770d7229f2146c251016e1c541468a7f163a3c8461c8a2507260d044368a690d76157c5a28fdc86831c7453d8a5b0d462b62146c251016e1c5458e89b115f60e7c1de8f0884a302dc38a811304a20a3441181710ad2124424a834127d20d141ba81a7133d0d16411817121490d0608993b70dc245741a08f511e86173473f84f3135d0d06852854f034e26a2146c0b70e2a09444aa80b70e2a0944089828d0abe12f42238617068a13441e983411da90d162c783d3099a0d06140920c851b02dc38a8251214a0da41a0425189363c82089cbab17ed02de05b81131046094453f8171139a2a0453489b1205221b438e872f14f909461288112838f401c2b44113816e289408980b7160a145a089c0b7144a30e41468113038e02dc1c987ad0e2629f4784913d033606749938e74851b02dc53f4113838e02dc0898be517de2fb4560902910da1c7484d8bea8227044c05b8a7f051a2a8c5758ae10726405c4368f710e3a0d12146c0b7038e044c53f8afb139a29a452d90291fb2467a089c611038e02dc2b4844d0c66113c9e98827042e058c0898a250c221134319882702c61eb457d411398ce2fb46458ae916961aec0898348838f02dc58e40c586d22f742a88bcc816f071c25485c7104602dc0b88569018a1c4c5fb40c58c660314268887707a6195476a40c58ca2220429d40b782e23c642b781530a8a15a47908f15051a121c25c8491092e197432b8357016e3c3c4a58e231d7e3c7c7838deb083207fc06245c78952071c4aa8516895312a43898baa8953171c41181710ad212e43ba84a88b8f071c38989550935171603d8fca8b7f15ac58743bf8ad615b478941c7838e0946411900702e215a20e3c1c70a2e071c3088235077e05e438984d117ee06540cd85bf0bea17b42238453261609447498e7f1bf206ac4a145bf97ee13440ca8611104e193c1e98ed48b6b07ec2df43bf838e16d426883bf299218d41598223062626249ff9019176d16d60e38569089a4f4c1df853b87a60f1c7968ec50ade197479544d1878e3cc2267c2f9093512a6532854f14690be62b5856d1e0a3c4c1e6865d1d79071e25481c70eea261c1b48a64838f1c4c17c85690b6a071a17cc4b927460be4a2041c7888e18447bc88270d261a2c26884cf0bde14ec0e38bab0062193c89c45b58e2606542c7459b873a19a22c7c56b078e3cba17cc5ef049e4ffa0e3c1c705f114ee0e089868a2f1c4c79044cd8ad63b4a254c713093715ac78e4479934e26e44cf839315f24592231c9b31372169c4da43e187c226e2146c64b0519113e308844e8897453454e44118be617942bb857b03d63e5c89b849a874b2a5451583a514290f864d189a7051e26f21dcc965153d0c5e008846308ba32da147c6b107260b1c6be8f62813303c404c428d8ca217da0c0ce5d0302381a144c43b086e198a13bc437274d093621d84370b1506d60088421082a36f20a6c38f16e9044e7b9831680df18a4305821b24a6163c820867321810036320800d00de044c0e282888227190438c84d682232a3443540d5995a32946508ca7022232a2037c5570ab2093427f85010a0606d406a800d054619041b5828f04ae0dfc1be81130e2e1114a3e806f029909360da850106d61b9c374800d0a06035427785530ab614f429d893d04ee08d41be824d051a23e41dc827311f639546f9905b1d210ee614583be84ef190415d890704da0a0413988fb07c101be320868704ee01bc3f58920855b42bc14141b58aae19044bc800d099a0a3c12b855b01aa13bc281850109fe0dac0da8555125a1f8c4ae41b584ae096411a8455088e47fc126853d036a0a361468f60851f003432082898b8a37448198536836b24d447c844b055a0a3c39881ad051206d213bc277095212b45ff42898bae02ac20b84ad1bbe37841ff8ddc85030a0414585f681ab190400684370aae25c2006c0d5051203540068479082210dc96a86411c52004401d857709de140c02a8dd91a2a33ec1dc8421008e051438d8e2b0ea2069c40d44d78aee190445f886a88f30034320843b21a909de25784a884e33ac413882771c250f8672a88ad07c239e2006c00d0c821e62177ca7d014a300a156c44b0e761d4447a8133103603fc71d41b59d1e4d746f8417382e606d2147c7650ece1d4482f828f2706135c702428f9bbe206c6f041a1851e254a006c641131a156c06a800d0342166c4a341a18dce1552006c5030a2e13bc28084ff08f206840bc894d008e0dac4a2814310361d5c3a88945006e23f417782ad0019068606a85170b36144c0d0459b8a7a262a0d0c5530aae068223cc51701aa11e44a44517925203521ffc81b07fe1d5a177cecf1dae03a4212871b011a07d41008e9d1d5a) (ReplayFast.packedGroup 6 0x8144f341f383e607c46ab423b84760982391c2110cba502a11dc3d304751bbe6ea856b1b9d08ee0088caf1a6608ec6cd46eba60e0f4c6c745c780aa004401d83e51562171c392885f0e8e2d0c6509345194909be0088d9719da347465784e104dd147e2f986910bca0d8428f89308b5313742718cf4826b00441f285f10bca15ec004883920c211fc09a4009a32e17cc348835f0d9a00442bb83050cf607142aa891b266a115402a92d125be4bf42d4879b00111ba62bd91ce8dcb066c94045c78b8e0042370c3d11b091b76491801107ca17c42f2847f201e34cc51d89f1037a2712367c04b008a3352366c011083a107c6e146b980220f947fa8c8913911abe8a089b689474d5425146ad841e0bfa355c6910af6071437388668d2f083c17f812287830f044c1468785be07140714673838a02e20fbc1f703e234b232dc19b06b518fe5b28a7c8783008403281248273183493b40ad8e160f0200bc017015a02bc31f865b0e2615842ac81388cb717ac2f28661154e199231fc55f0aae04e2250c287204910462f585e509410e4612b80e2819701a4549400b8be617ac14c853d01960e446ba8d071a8e356c0058cd083d715dc2bd841103d6125c31f449d828a0544681409b8c62183c24e91090135127624e8633092e215c33245e9892e12f229ac50d0b2906de2f481b68943140c29a448b89161c8a04dc5f70942026a168c2d115560c9c5574535851214d20c0c18102fa05ec7004229892e3f52013c027003e009411488848caf10ac31346518f7e1baa325c431097d189e2398e1e8b8f105420f8db8836f06dc2e3400d801a0af22f6c6b110321b422efc07b0b91176e0cd81e08baf03a49bd447d9d9e3b3470b8ecb08fa3a122e3c5c703c917362f490888b8f034c0f540f381e61124a15412b8c1a171a094c12b025201cc9b445c78c96024e07a8092898729f4052896912da130a093c07b024d16b61cc86bd20ce40021acc39306b105262b781488987108c2cc446b8856130a224c0f30b5a11aa036c61700d90b5e1c2838917c20b5434882d7089114be0b0852e806305c401841ef8d7e07ba190c51b064116ae2d586cc8b8b1a7c19043398d621a6419c42b78b560c9c1ca82b68b7f0e543138b248b1f1fb43d242458d760e4c887824510d9147e28f826484fb087c1c7827c89e30e342784359873a0d62163c4c9058d13c634c84f0858f1b5c16386ab237516365cd8fd922d915ce7dd840e89e30b24259946f206a13c43cf85d8856f44bc338858c855f0b141574169863a241206fc38f01bd00c615b8169076200c48094453863a531a018c2d50061114615b822d12fd00c622984510ee200c20e1c5df03850b862fe82e0848b13241224551845a30aa122c6ab0489151e31a82b327fd03762ea8f0880170374005453b82fa47a228ecf2f07963bf2245c1f303fa3ab2174c01107ca122a168c32b063a2ada0e9c2d105d2074a28bc69120c20c12254c4a91802147460744e986ce4bd20d9c1b318b9134685886550c9e215a267c60d0de112e625c929a845f03dc32d822e899b03f49c394588953146c28a8c08878f2d0476083c71d8d126e1359283267106160c28e8d02fa389a0c2c17f030a382a24ac5b10db9113e28a8a7087c30f84531444d8a3a0f8628d8a58877f1f4453843b98d761af450740878112021c41543af81ce036c70a439ba6220ebc33443578fea294a17cc6b10a3a3aca146c51d0d3a13a20e3ca2f07722a6a062c6b120721b3a037c1c700de1a0c2f286f3204a05d40b58569018a1c5458e8d9c818b004434183e5112640940b581750bca1bcc1468dd7214a03146ce428d8bca1a0c3798712838f01bc34185e50de61c4c05bcdd70ad6374a037c20700de0a3405b81c705f20d2616586ee85f330f41a28615034e4af42b9899f27b226920e3c06f051a071c17c81a709d50be60378823016e18342ee9293051a15a42a2863322322204334928f03a20be41ce839b13790be62278e531d520b8c2b9428d82e2208a037c0b700de0a32122c2c706ca4c62037c06f146201bc1a482450c2630546188345068244fc17c424580de0d2489f86ef06820b2c78c82450a9629121a4ca3116760d0430a83450de21a149038349182a424417cc2f91e310d261a0855f06920d942af8f1905f20efc0ca865d0b8a151c2df885924110d265bf8b8716de2d9c3f78b7880df0d5c0378349034649ea1a4c35700de1bbc34b82cb0abe1132037c39300de49ec3098c1505960d1433d844e80df0e4c37786970596157c1a483e106ca1254a628c0f163e01bc616449598022c4c0378c248693157c1c986bb06921bec2ed8871092a126c28a90211e31126e5b08afd12762da224ac3930d761bec4368f7110de205459782c720b219fc58b4357967618541a28357034511362268bd317962f9c5ed8be917363f4459c444d89521254226849b0a2a152c78c44a996b62d643fa8b5689371aec24a8515089a1fd41288bd6889b1aec5e7844d1791125635d8bdf17a211368c3905886af2cec34b920707260d5c60a844f06ca11344fb444f899e3c1a226c6bb16e6280428a825086af0e4c2af920706ae0f8422694c5181e31bc6168b391fa24032226cc49227a2e921f0cb6316fa2dc41a38b6a86af0e4c59d8697240e0d241ab85150cfe3c64163902086af)) (q (ReplayFast.packedGroup 6 0x2a344df8d9b1a7a08fc65e40058006002c40780030016035400686910d0e001418087a725ae1e62002c00b01aa000c34385bb001a00142d785550a7a11544be8d550f5a418411a85c703ea3762002c0f7022d000e00580d5001a00441f28577015e0714830851700060ba442c92130d2e27e450089fb13fa27c42d38b8f2542414c0fc80048007071428b90610be61a44001835f040e20644738008815f002c06a800d0af602bc41c87e2815f00441f290870d2215dc18280af2426221c4fc8a03140227ec4fe85a705a6015434b8cf91a7a1efc6c340af91ce02bc29e813481ab002c129800d00220f9406a87eb02220cc40e486e702450726129880f031700441f28123a3ba31645434111801a17ac2f2818b0016094c00685f30a7a048c2c281111261048e2f585e50cbe135c3c140d58a7a035208bc43710b9035606a86e7038a002c09183910b76094c00685f30d2215dc2bd811706060e041b0828503921a248db91272312253a0e4c0110aee47745478a6319f613848d241178016048c1c880d50dce071407b85eb0be61a44108887312fa50d41b082a107020b6c08b81610f51045e2d7820719f6069c69581f7197d035600581230722035429e85f30d220e24498820b10e6239206ac53d001a002c12981c90566244409183911c320ad411a85bb036a0814008803b039e1f940a0815b02c2015408b80d511c21c920e7c5af0aaa115402a85c710be03520e4c71918e5048e00685eb0bca048c0c5c6e70af9048e006800b02461f8c2f585f30bca2b4c0c5865f0b0a24c20c5c01111ee2b4c1298a8d0a1233e46e48d291a7a33746c38249008a07e446d41238016044612b87e2815f29f42bb89f914ee29e47d78a7e810315ec41c82b31f0608d481182db0ac5003600584570aee25dc84592a3040d002e005800d010202bc0e2811101c64b94971823a8223002c04080af0bca1a0c37685e50bd6198c95b8266815f17ac2f286e70dd50206006800b0102179434186ed0aee02bc08886ab04c2177c09140af801a002c04080af0bca1a0c37680eb038a15ec55e85f30d220d7c0e4818b0d55072633d86dc83170034088c15d249502be2f286830dda07142bb81290d5605749a38077031502063738884802f07cc6a081fd1a85002e00b800b0b0a099a00bc8850f35002e2f285eb001a02040888663015e17cc2c28fe7002e002c29e8930801702bc2c2800d0be61794005898304c9005e344868f0d060bec21f80791249002e04085f30d2217941b0838505f6099445b8017011e067c0f5800a822302bc006853d0be6161438989310222196404085eb0be61a442f282650782005c1b084c70532159c0cf800a822308548d940afa0fa02062bb85c304ed003600680af0bca07142f581110a3e198c04082d8822315dc2e18081047102be00686e720fa1b9c08840818d2215ec43381d0801b02bc040800d0bd61a442f2857b0f36072418087190512198c1b681d1039e247c1378898839302bc00680810bd617940b0827705120db437489e3041a07221b6c5e50bd6198c2f9826305b3038c11d42778e321e6a11cc5f30d2217941828263151a35946cd8d3d231a08e44df4081801a02bc2bb843b268e4b92006c53d015e1ae440b92a9036a004401d86890bd61a3c34885e50d0600341b6866308221b3c02a849d1a16045c420808104ee0b6422a872520be02a4214436d96f61e6a006c0af0a2615242f585f30d221794181838904ca00341448663094a189c1b6855d0e5e0322006c69106062a34006929513fd205e3cd85eb0bca0584389871905122e723cdc5eb0bca1bae3308c728d7302bc21d912715fd0db62f985e504ca09be2ab862684cf4c1c3758d5a815f0db405786910af6099c0e2826f0602074490989f5140227ec6c0879b1b9d09be057869104ce0714374882284cf0db435c80af0a7a17cc348835f0aaa11542f585e50e32198c343826712aa09ba1b6c0af06da147e0e2887725c90db635c80eb015e17cc34885770a7a0d7c103919711820c04958933506da484c4fa8a0305a627f216bc1a709d635841e68da6815f02bc35c86e70a7a0b5c34382070aee1614389851f0ac23eac0d3846285af081c2f585e50cc62a3496f41f7810a1332057c6b90a7a1b9c2aa820701d61b342d7805525a200441f280eb0be2179423f803b0bd617cc34885770af2161438982d712620d842ac82db015e09744b59365102e131c55880f903ee42ea35cc5eb0bca1ae4330886a8d7317ac2f285770b86199434385eb0bca15dc2e186650be62e2c10782650d7122162bb907d0b8507de0fb8a3d1a5d21ae00883e51fea47dc43548778d2215ec55e830513c921ce10886890d1e1a4434191a123122102433c6e9060100160088dc9000a32f242cd0610d221a0c42bc2112351214e97082fe8ac7374c69f8d5500aa054c2b1482b93760da44d348278bd617942be4823860a0cd240cc691060a484c4f789f513da088450047eb842246ca2d4c5a900211b863708d988fc70ba42aa47d18aee27ec4fe8a03203a31e44ff47bf83f2214a3d6c9230f3300446ce8dd9197e22cc69f478380220f943b8cc5915091cbe3978577204e2a0c53c8a6d152215c435d86a1100d1cbe43688730e3a1c7c2b894ca8d9f097407146978296054467542618d2201e434b42058d9e) (ReplayFast.packedGroup 6 0x308483640d781ae03a406784971d9d0a660a2814b1cce0a3e92f8e3e851305e40d94003916e038c71486270c22000a102c60d04090a1e1838c64850b137c2924283811603ec3b287670e761d443ae87472626206c0b2800f23fa1b0c163425789d214a2079c0ff061e04c200bc083008a038401a801726d902de0798257016d0a06026804f154107e607d84e3023d00f64d6803d13710176232861d0bfe0d9c10d805d0556446c36a83d70c9207e42128151022909fe34c86b129a509de24a872a829b3dc438e8489029909d6358916523263e9a137c6690c5617b2110c26f1426088452e426f84de08844f68703138109be4fa87031391032e2d980ca84bf0ee453a86b51539032e1ac825e8193032c06442678f1628c2132c2cb27c905d6308817484c3509c62e885284bf2cc41c68b34839f151c0e790b1209d096e1b483768207040c50e41db89e22692005ca8f142e298c5388a530c4a076c1fe84c90015009ea378a1a8007000c01340938006024a04dc00301350966001835284af000c22440f3800603ca095c0030255074e00181d284a7000c268424b800625fa0b9c00302e50926001942a847f000c12f423d80063eca11dc0031039043e001810e8473000c648409980060262105c00306d50816001901283fb000ca6441f78006529a0f9c003090907ae001943283a3000c7d641cf80064f4a0e4c00327d1071600186fe837f000c24741b780060a0a085c003021506d600182ea8367000c3a1418d800648120c5c00309f905d60018fb682db000c2fb416b80061a52081ca09020629020adc6b10d7a285a0a0ce1b1c220c3470141358c22441c401809e81971bec8a891650195032606486fa8253057417a902282471874920835c82373fe433440ef800603bc156411794ce136450d41119eba321c50a40eb8726281a06fc9a306e626ea06ac00304b20a02065c6bb168d032635886bb15c502de12d9420815f3d5c2b940a58972162a050c27f036d02061b2828e80bb0d9c3104059849606ca02ac03b0edd005e022874e8023054c291400d86d2037a005c6bf09f500260a5840c800b13741ef40038006019403485370009000e001801107ca00342419297000600441f2800d08f6002421b86890d1e1a4434191270a6e05840058301087e05d440c400b801200340058003057a00441f2847b0b46120c07a85eb0be240949ca818d0ab2155c569891d038a1c4c5dd400b800600441f2800d09060024005845508f610dc00b8011224e14dc7ce815b19f2344c2cb8274801b002c00685770c7e0f142a592c714c5005e0019296801b002c00482bd1ba2449c7ce800d1b92155c818400d802211742b682ee8017000c02a800900220f9415e8dd1224e13bc005801700fe10dc23d85770006449c7ce8dd50c7e371c008800d037e0fa4253845f149a128c65d40178022000c7ce8dd5084200ec2bb857b0282057c0b0815b19ee361468880fb04021ebc186823c801b004402e8a40801700245318003224e3e749638dd48013000c00883e50016120c0068009252e16a2004c0030aee002431f92b3016e47dc32e801107ca002c4498483204a05ac14380590ad21c2416b400d8022000c00584550aee002431f92b3016e373402a81530b7636ec006851509c2360467b929f00b229c2006c003002247dc020865d03fe358a005c68300060024006800b0aee18fc5468b9f01920714812817502c605ac0d38478801715dc31f87750016153c532400d8012005c006405d87d22a1a00bc0030aee002431f92b31b9a16ec00886890d1e005c28a84e11b020fa467b8b2318dd005e00880030aee002431f92b31b9a16ec6dd83db0096054c02a80b7084200ec8fb865d1ac607fc03087d70f6a0fbc00b84ef22c6169c20140178012000c2bb863f1b9a311428d8a62801b000c2bb863f256637342dd8dbb0096054c02a801100761a24347800b088612a42708d810a2233dc2da8f891a764b8c17d86e08013002400186ef040d0026001801107ca15dc2bc85c30012115423d84bb112603ac22b90730236102c05b892b002e29f40528dbf00aa0102004c003001a03ac46780b7165a0022006c00325660bbc006831700ba2cb2006c00325660bbc36685770af237346e3805502a600349b2842f0a1e13bc83593471aa207cc261405d9e7219ca006c003002229f40528dcd02a636ec22f8cbb00aa1a24347800d1886149428887f9050e1f3c39d85231a4e4dfc5548179090e477c66d400d8006004422f8cbb09422652005c577180900266eb80038006019403485370006001602e80cb00a6013c2bb88ab118622d445c85a7106d000e06a800d00161a442f28683000a000c0e286ed20c2038c32e872305fe2a346cd8d3d05ba028465e400380160014001833101aa00342a48009010241842a48331010215ec41c880f0aee135c8ee8a8f152a0c4c7c189e91aaa076c50b40818546062c32e80ae8013003400285bb036a002c001833101aa4b8c407800902ba4b8c491801107ca135c04087708013038c3cc400580060354005800500120714830869105fe04a436e85f312c219ea004c0d5001a00140048826815f1a4417f8a8d05ba1f42004c58502d9001600180d500161a4434192e310ad000e06a800d001617943418003000a071437690610a2e038c391865d2426)))) (q (q (q (ReplayFast.packedGroup 6 0x3ab40d78043090e0eac96e826d0071010e025841d007607b438d87cf008201e403e937f282e01545444039800a07b430d81dd1cce0c240cb8ec6800b07b403c807500fa05e475c8811041a08547568e9d1dae06bc02180a3000a3b3c0448ecd00da115401c84771d9624dc1ed83ed0f961f0c3c087cf245a1004136848725ba0eaa01cc5891d9e03a474e80391d5a012476a88f126da054c0a58ed31c7e0f2449b85e30b3e31ea036cecf042a028c1068e9d00ea01f403c88111d5a07b403a91ed1d0a01b40a2814b1cce4a7c71f406d81d200e4024871b0e762aa403640a592de3b52044ceb9042a010c051820d1d3a00e403a807d00f220447568049000a3b3c07481ed011205e49b6856f1da613fc2974089828a054c0a58e671da64d4471f40059d72085402180a3041a3a7401c807500fa01e44088ead009207b446b8ecb126e022470f92170c4e115423a8641213e3b54069863525ba385c06d80a50b9602bc1ec84ef07da00143e28ed30e4a14140a28e66814b3b5c766858907b616e441083ec81133ae410682150086235c49b8ecb01463b5c03a807d00f220447568179090e02242628455014a3b341ed90ef0801029675c804311ae01d40bc8fa90113121c10682151d96028c74e803900ea01f403c88111d5a012476b81ed214618cc90d80b5011245d47428e1723621cfc3e08729080205140a98ecd1cce1f3476940a39dae1094210841b1d9e3b2c76688d51f8e0f7405240439d72083474e803900ea01f403c88111d5a012410a8ed71bce010c051819b032a06747338e851c2e02ac21284270842106c7678ed31d96478c76640ab81c207b403a807d0e3649fc08a873b1d9e11542bf8487097d028e0a280978336399a021cde7041a3a7401c807500fa01e44088ead035e08540f681791d8e010c70b80970332399a04bc17903da01d403e8079102208541068e9d1d5a06bc01c8de71d8e010c70b80e11dae05148938ed326521d5c079809583263a12048c1991c2d010e0708ead00923b5c0418279267a1cfc3be921103be0c3c2c385891cce010c76981530eed022607080db1bce45d470b4087a6c23b2a036d3551c2d00b604b8ed4801f01b476a820711e2022401681610596003c0ca8ec706de062c9a7400f81123b5410388f1086e00b40b0800910f6003c6f3809101ea4dbc03f84db1366083449b400f80123b5410388f1276e385c0448fc51cce021c01680a30e7a036413680ab0e6a1d240078e3f012a082c05683c681574e0c2a589ac81471d1c00782f71c7d022605180891cce3b54769856b02a6021c0168009032a064c70b80db035a1d9c3a3800f1c7e02541e340a39daa3b4c04bc56b001226c2044c087005a002404482cb031e043a044c18f1345021e16d806d866a00b6004802d1d72269419389b8805b06540f04009805a23fc29e81a70146379c0048179005a23fc48080cd1cce4edc7678099012e035c02382991daa1184a188e3f00da407ca0b874b090e003c9da82db18e101b60168e6702f223fc3218901012e035c00481a701463b54a188e3f01f6379c05e831b276e3b3c04c81831ad6359c05f8ed7086a01b41b1834f07ae510c2a287bd010e137c1f88ed322ae1202036c02d0c86240400480bf1cce05e414c88ff012e035c0d380a3286238fc07d8de7276e3b3c23080991ad6359c760806d01121d2c9e8406d817e3b5c7608e3f01f6379c6b58d6700da04743a580cf01131cdc3ea80ab096212dc05482370c3e022437140cf88aa117c9338eca817f07ec0fa80bf1d3901b676081ed1c7e0b8c74e806d1dae07d405fc8e31d5901b67608e3f05c63a7416d931d10aa49a40369266810f11841fa93d10fc21d2c25884b70e6e187c48780a90bfe021a05ec5491c7e00b44808e6711fe4edc767809902f20a64765893f03f21d2c39b87c90db5028e0168289120100260bc802d120202f40168e67120205e447f80cd019e23bc321834f017e38fc07d853d1daa3ae49db8ecf0132025c06b80470532028c230810d0012407c84b885f1da61d2c49f8235001e11141c1410d89160ca40c8934d26ad033e01688ff12024edc478853d1da9033601a80bd8366379a04cc423082e10747698ecd1d96127c27f8fd6805b069c0bc80bd1da60334277850b1d9a497c71f803700f610640258299005a16646c0938480f703a407080db1d9e379c9568e16805b05e406685070a1a0264742925f005a07b40678eb90916080417681b11dae181409b816b00f6079c0f08355034208f40b985e703a6503411f8466819f00b414d4099817a03342858ecd0a1a13bc016817902fa05fc70b8ec721b23ae4086828f02fa385c7698419009605e408c80cf034a15bc04c88dc819f3b4c20c80fd02320a6483680cf0133215404c8ece821b3ae40f6848b04020bb40d881e905263b5c2c890ec819f03a401b84190096016c9c2874b0656516204cc49708620262066c02d02f204fa004ceb9006e05e414c901f0e9614f476a84df001214aa016c0bd1da605e4016802501f204140868e8502fa05fc70b8ec701ae033c24b849f1d9e3b342b7804b05424a0409e8e3f1da601ec03980cd0526122c99b83f310a90a867698423020a38fc07c82a0819f0434742817d1c2e041471f80f9004a02f47698179019e01cc0788ecf0ade108c09e82a189de) (ReplayFast.packedGroup 6 0x7b41968eb9021e0564165833c8027002400089b10ade15ac7678ed511ae1b3c0018439126e26ca007c00101b6385c04780d68003005470b8095002a385c0078ecf01e200046f380e1006a010c3af905f008a3b4c0178e67028a011c0bc80ff010a0ea40b2845509263b3420c932b0eae407c0ce8497274e0f1c7638aa708620e3476b8ecb01a202340fa8e3f1d3a0104756400f8002010c82f80451da600bc73380151c2e05e40078e850b06052427784f3262e3b32000c0451da601f400a8e17000213bc0228ed3005e399c2798ecd262e3b2c02187c5092611cc9b984551daa0f6426e814e8003005470b935500021d6c40080451da600bc733814502f2003c74281491d9e235c2398ecb1daa107c2b580128003005470b80ed008a3b4c0178e67000205e401c805f00e2206c1a88ec706160c3c07c8e3f1d0a3ab48678fa10ba6089424c4043808a3b4c0178e67002a385c0bc875300aa03b4021806d00e2206c1a880f91c7e3a148f68fb11f4204bc475849880db1d4c01c8ec7005e399c02f830f1d5a01540228ed3002a385c2798ecd093e4b74148829500da01f6767856f040d01b60c6849280bf00bc73380151c2e05e400b809480ab010c6f380e10ea61d9c0178e67028a005470b800102f206b40c9819d1d0a3b1c1e38017010a0e348d9810700aa1d82022c0151c2e06740178e6703263a1407f8179028a01143a98131061600049b34045802a385c0ce80010f8a017c0af804501da23cc445843308763b347658ed707b601241e3404580be417c00a8e17008a3b3c0c983c90b05017e3af8747005e399c00a8e1703263a1407f81791c7e101416d805f1bce02140b3405f802a385c0ce8ec707963ae40b0800118d623ca024c08f01da4d547d18455224a3a72022c0151c2e00043d481610087078401cc015033a385a017c091002b0054015ce85001f14f40074029808a016c01c8769010e3b3200ac02b00fa399c00a802904da022c06d800102f201243b087630eaa1d041a88017018600bc6708eb8805f121c277800106360c344778ead05f6079474e802f2406104c1fd806c805700a403e8e67002a09b406d800121d63ae41358145000205e43b087630ebe1d543b38351008606b475681e500be00ac74e9415240614647694049809201f60cd801502c602ec0cf80291d8e09e4756826d000216542b281e505aa032a00ac029011605e471f80fd002a399c03e87450eba05940cd8b0280fb38fc0a5945905b60054733819b000220b40f040159c7e03f40a5803702c600a404580db008a02ec0bc8d67025a067c1c5807d0eca1d9c3b5873b0ea21d743a380c306a2005c0b2862d0d860a0c1648015043e1ce43d1407d9c7e03f40a5808b01b605e40d6805500f31d840b3401589de121c0eb81d9203e005420983fb07b201b62048ecc80ab38fc0a581790e921d549a2945906a2005c28a82db063a13bc76985331d7101261358e6680531c4439e80291cce1d7c135404185f6072c11a825d25ee379a014c19b0052078429a8105021204ec28384e702d500a601487110e7e1d2471f814b28b20b6c0cd922903c100a6388873d0ebe022c0bc8029017619a414b8ead0e221cf43af873f0ee6022c0bc80491d72010417882db05ea3b0474e91910336399c07f836702c9012675680bb0cd20a5c388873f0eaa05e404b8043861a005a020c15d00020cca014ce3f01fa059a00bc1452369001621b8433085a11f2000c005009200040ca8e84800300a400b800100ea01f4020847308ea3b54103856b1da612447d484ff01a6103a01cc47308ee3b3c2eb8eca8053005c22a8005063605e46f3808500520ea4398875d03c2065c73380ff02cd00a670b81b91bce005c22a8001000a07b403a807d02f2054429d8e0f022a121c2558ecf08d6183c069855b081d005e000800500ea01f40bc80390372385c00b8491097d005e06d815103da01e403a807d1d9e010c00b80b30052009424391b10e7e1ca401b81251c7d005e00b8de6805302e40598029081213bc02a850b1ccd015606d80ff243e1d5c1e892031d82097474e4043883a021a01cc00109263b3c9aa8de703da0664733809924fd000602a8e8500723b34002831b03da01e403a807d02f200046f3806d1c2e0224767841724fe010c733408982f201f403a807903da0014766803900aa3a140008de700da4e9c70b406d81c200d40a8808900da3b3a044c417002d01b602584bf090e46c439f872902aa105476994bd1d950006000807d000601062ad8ecf040e15bc02040019daa00140a880551d0a00e4766804b03da01f40bc855f1c3e3b3c478841701d202949b687650eba000202ac195000a012618d81e0807300e4002831b0bb5010e0cb81e0807300e476680050636399c0a3800f1d0a010c70b819d03c1010e733872d1cce13bc279804191323b4a01cc0391bce1154766804b000a07b403c807d02a203840218ecf08da3b2c20a8041022a3a148f9853710a9010e766804b02f2105c08a92251d0a1cec02193590326385a021c193075500e622a8ecd0096001418d81ed08e611dc7678ecb083a00ec0a880e90072010c38d8e9d090e0eac3bc820f04064b74756858904da06740cc830b03c500e676683db00761074025800503da01e403a807d02a203a422d871b0f8a1de48928ed70412)) (q (ReplayFast.packedGroup 6 0x5c334406f93721a4c342823b135e15744d5833713650016002813480db00140374069800a0272033c0050e4d0196002809e80c700144404061800a08aa029c005109d01460028542809f001441e404d800a01fa019c00500161c2438085430389002e0198631009a15840199081088e002c53481a7135d01361a681d0806700cc318860f0cc2199421c804f208e4d1c026404f859e0b2c01f870b02d5013621c82cf05fe083c2e4403f800a14e2019c2cf219a00cc918803da85e0982019c005006618c443e4033859e4334883928f059e0982005c6310c1e05b411c80a102ea13bc1a68259208e026c019809b208e13bc85182070cd20af401e8273030a04b428d800a807b09c401e4033869a08cca1380b1027a4b84139803f269e00ca01fc60f0cbe00fc10993ba806713ac28e40238c3a25ca010c6a30a9a0be200fc4c10ded006699888310031001603c838b00da232c032806300a6008c0338069003e223c0108615000a01348ac8d730fe21bc447788b50d02230c94c805d00660b1433482bf0d82199c45c404d804201b44658051009a013c3878919044e018431a834a80c3223c03688cb009e230c193870f11a61af43348fff10de20543fe88a4809f223c03c838b117a230c19380610cd20adc45c8603009d018644788c3064e22f403c838b00c2013e4698679116900ce111826304d20a2c05b40218066234c43f888f003e01e4032806300ce01a4461891906760c9c010929906e22e641408883076221ea010c06700ca01b4465801f06760084092829c806701e4384806700ca0cec46186031172007c03c838b00da232c03188ef05720b0445a83b30272169c44b82cb0441007e00f804f112e0d8c03688cb00ca018c0338069111e01ec43f837f25320c7448c80790c060edc45c80330cd101ee447801f009e225c03c908f0f621e3403d8603076e22e42df866880f7007c48c804f80f201b4465806500c6019c03483b507620df41bd88d30cd221fc94c8b991185007e03c8021003e3e6c461804f10f6013403c807b11a61c2449a407b80da232c43d807b06f6132a03dc06500c60134027806700d24a6419e832b030101e603c8021003e01ec0bb8561123101ee026804f04e62ccc43d407980f221ec0b88b3280f301b4465806500c60144026804f00ce01a4139853d1efa4a64461833d0656223c1cb8e6b028101b603c88bd00da234c03d887b073e30d44378815111e22d432388c280f701f403d8085111d01f6447808500fa225a042c06d11a61dec45a407d80f222f403688d3200621b438e920b11121b64a1790370576012438a800080f705c444b407980f221ec447855b115e157c450806d11a601ec45c902710da3dc443887df115606244218883113607f4228887f15b6225a03dc06d11a6014c0288c330c5e16842d18919118617043468699111e22ac3ca884927d63d747ff866880f305e42e7406d8ac2173a030c051009a18f44818021003e0134027856102ee21ec384827280bf187c77f405d864e0c745004055854a2742024c2a70cd10106351854d239621843f6917b0fe6515c29640399b02113a015c1c1005500be31881d0805728bc1b9836913dd00a60d38206802f0bf44db401585760002009c37b2301003e30e839300ba3fb2004c48d023d0016032806706750006015816300263b4c000829900120054007816100be399c07f82bd0a6e52f496784ef086e3b2c766800502663b3c1ed91df0eae121c3e9935a801f003c02f8e66801f3ae400a800f00263b4c0008299008e005c2098437086610ec2168ecf1d963b5c766803b04021a9c1ed80610e7e23bc3da8aa90092385a00bc00f1d72011c00a804100263b4c000829900124b5471f8037136206cc0018e171d9e00a400b9457053e1d5c19484ab203d00a601b80150082000414c831d06465164014874a802b004c76980011bce00bc0af925f1cce005475c853700263b4c209843708763b3c4518ed6802b00040098ed3005e497c73380ff1bce00247f38ec1002a487c01ac4ef057900be02a8de702c6004c76980010532002471f80fd00be399c01a8039082610dc767858324fe1cd43aa802f026100e600990d71da500d602f8e671c7e03f402a8ecb1bce021401a800f0072000414c80091d7201149ae83e700f2011c07e87490eaa1ca4202831f0261011639a80450eaa005a02fc013236e3b4a02acde700263b4c21980552682399a02ac0131da6000414c8009057a13bc02140458e6a1d2418e8404808702148f240418072058c0098ed30002002476a89b10a9626a41a182bc8073002400089ac802b00543a9402f83da0c8c9b38eb88027004c0008009137100b645b8003004a049a00ad05f0ebe00b2007c0e1001e379a009cd810026002400089b110f215ac28d85211daa005471f87f71cce01ec01788dd11de07b48d04015800200244d8856b1daa15bc76780131d82497c733801501fe0d443a9905f0ebe00b46f38003234623ba016c0e104ad00560178ed48027000400480131bce00d40708015005a26c443c925f1372146c2908e6700720d44017403980020a643ab901f03da0cb48d98eb8802b00240008e3f002a36044dc4015801200044d88879137215ac28d85211daa1fdc7338015268a00be29e8e84802b004c6f380e1006a000414c874b203e) (ReplayFast.packedGroup 6 0xa41038ef910da3dc443888250f0e17fc15586bb004612b404a800b002a19a400783b10abe05c402888bb10d22952007c0290016157c44f800f143d005611a86410dea005204ac02900161edc7ae9003012a025e7f487ba812b1edc7ae9003011e283a00ac26d0e2e0052047c08f0032155c529408f803217fc155855b0016440c438882500be29f200ec5ff055605bc4188f5d20060074881800b0ab63fa4507401d8bfe0aac0b788311eba400c00e839f101900762ff82ab02de007441840198bfe0aac3588095003225d41cc839d011e19a204ac5b1012e0d9c04a8a26812f18dc2d88a12812b16c404a8637142502562d8823506c60dc404b8015012a024204bc64107450256a0d89fa812300a4005408f8786286450385ff05561ac44ba838b162217fc15586b102de20d440a907913d90226074892e810f146c35a8699151651ec368884b0e3a47e4533408594d20efc0378a7480cb0e4c10d83671569006e1bf8d730c2a006c0e4806480c3018453585f9220e0e2c1bc82cf0dea29c412f827680c301845398a2307260da413f8a7080c3288c30e8a6900fe02144368a0f104a01847b88669211e0a9c4e58ee1240e154c51b407d93ee283c03f8871010e29cc0308669104a187437a8641054e01cc9978ee113960d8c51b861500f9021e03f928710d90216438807fa006283a030c08500c201fc51b4085904a018c0438089139602142af8a488113209492b8a3703e6292462685f914d5021e53685a514d5021630e84ad20590186309861d0c76111c2a9816d00c2085c116816314462114507407f904a1874257902d13961854111807f0c76018c0f58a4905c21a349f583be80ff209425785fd14da4754535407d8aa60d1203dc54f067212bc2fe861d100a20c442d85710c921914873842702a6039c0ff916280f30acc111864c80ef05a450d405d80ba285c02e832b13d900f691882cf007901ce35e845280df069c2b0800a80c7069c00540418a361a7489586b5034e094402040158c820aac00a4039840e00e41f0402f8d6245948c987fc803717bc3838fc28033187400c40178e2e35ca006c5fb001a005c41988de802f0da40a640138ce219ac1b392608017004c4dd800b137a005c42d8f5d190e2692009c00b137a004c00d8669005e26ac4c2900d10de20544dc82d10d621ff44d6402f9372002c4de801b0cd218ac4d889850dfa21bc40a801313461ac483c8f650b4626bc203800b137a26d400d86690026268c4c28ffb10de1e841fb89a48037256400d899f06fa004c4d9802f136e18d410282b30626482412a8286805f006c4cf837d001626f455c8615045a18e44dc401b845a004c4d1800b137a0dc44d986a9037a26949ec91cd136e1e4c3068f5d200218a40f589aa8027004c4cf837f1ae61854165801b005e20fc1118313056618d4118812b04924ec403b80732336164c085829c805f004c4cf800b28c2039200dc9b10026267c1bf82cb001626f44db861d003619a415389a5200621c44128ee124f626a200dc00b137a26dc4d2900310e21f6c83a8013133e088c903854906fe18542a981eb135a26a44d589b30882430a009c9b1001626f401789a9002626dc30e82ab1dc220c47ae90031349004e005801b01ca002c4de89a50d7a18342ee801313720c9c4268541040a19a200dc00b137a2ae44d2860d00360b2c1b183670de6269c4dc8013064e15044d682051b0209ba017c00b24f2039200dc9b30d3626e200bc9b112b6442c4d9400b8016005c4dd837501be20ac03c899e80171574031800b002e1c644d589b90036005c4dd89b90d3200bc4cf803300f5006e4d4801b00dd018e4d1855900c501ee4d3878f1349018e4d78017137600bc4cf882910c2205403189b0805f005c4dd807d005e01e61678379219a26944d9866900f226dc9c889b880f300cc002402f9372268c00b89bb0d4a01f4113802f10c2205403c8d8100f501e603e8227002e26ec4d186a5005e01e416289a4805f005c4dd8f6715b226a401789b680f3268c195801713761a9443087970f42205417389b11eca1fdc03c85a308c616740ea89a50d6e0c5203ec9a7137201bc00b81db137501e69e489a48037005c4dd86991f7226c2005c9b1001626dc2ac89af135a005c4dd801b00fd002e03789b1135a145400b89bb0a9a13bc03c89a3057a3d442aa800b12b101e600b89bb250a218440a80639eca26e200bc017136e1c3c4d880630d8e26e44d789a50a360c9c15e89591dfa496419a406380f2005c4db86310e1e1c341c58b9f099e0b2c03189b313460b444cf838122e2046a03cc9ad136226cc2a989a90ab215744d787ef1355005e4d889b9002e146c037c559135d005e03c8701136226e40378017124e26a4042807d136a20942d54017936201e4382801700dd02164d880790e0a26e40378927135201f4170807f8aba26aa03ec9b1101621442b88549240e15644d18f65135d01ee8a189a4802f19042a981f70392481c00b40638e1e18544ac806322c101be4dc899f00de24344d3406f80de26e419f807b13460b2c1d0947f1f4a19a44d282b7136901ee4dc8677136501e64dc864100f2267c155800105762694a2789a728fe3fe44d186c50d3e41ec4da4079937235cc4d182d1134a0cd435b895906fa089c4b08ee31366392c17186c8802f))) (q (q (ReplayFast.packedGroup 6 0x3aa025c6690b360e5450d404990c221bc87e40478fd21fb47ae886121f901160818a44802b00547ec92348087009401bc207034e002a01ac207005b156c031402593e6081c0288a0514022e6c437881513da40144fa400b8abe002a008c2bb0022000200cca41147e271400c8a44802319a4024805480131a7c17240078cf6000e0048003040e42dc0218f11085600b40088e25040e000c78e80071cea009472780fb008e367c01a8ab3006e15ac9e8919509de146479087450e963f5c20490970cae1cec39b87c91e1a0f641918ded26b20fac1f7808308b2036405384ed0f7a448a021c01100063c740038e7509e600d401bc0251c9e001c73a8ab30fed00d625280031e3a009472794c109be1384790846d118d00b6008800700063c7473a84911e2213cc2438e25004a393c0168ab307fd00b60018f1d083212447884011840e000c0088f11216e000c78e80071cea13cc9db80f1092e3a2c0018f1d004a393c0038e750ad605ec79087f7298211b43254011840e000c78e80251c9e001c73a849f002242dc2b593b701e210ac25f8f211d1611b40bd94c10fed004624f80031e3a001c73a80251c9e03ec0a184ef0a2a4c5c786811f0e961f2485b80f108564dcc25f83d908aa053a001c0071cea00440bd8e8b00063c5c103856d0a7a3c82008c0251c9e000c78b80071cea03ec0a18037057a13bc09984b50eae0b6c27f8f1100b60ca47744003886e00b474580071cea00440018ded006a010a008c437005a3a2c0038e75004a393c790817b040e002c004804b1dc60f2c0228f09033a3894045805309c6152c786849b26ba00442438e1f1bd9014e0168e8b004a001c73a817b0016012c77183cb1e120674712808b1c9e050c0c3831d0999012e21b90d6805b00b427780251c9e001c73a804b0fee014c02f8ded275a11bc79084e31e19017e22a80071cea009472780fb028604cc3a9905f270601aa029c02d09de001c73a80251c9e03ec0a1804b02661d5c3a0875320be10dc02f8ded01c2014c035d3b71c49017e2ab8e1e80a7020c9ac80d9014e121c152903101ee3b02025c007276e2aca016d3b7086e001c559800b032a3c2429785d4804b014c74580251e3a001c73a804b1e42081c85b802d1bda010c2778038808705ec0a280428097012c78e4053804a3c7429e8f21009715ac103402d85be038c6b9802c804b0af4280820a8023115423789671bd90026070807f1bd9001e00380090dca3c240ac83cd25c23b02004c0890121001e04a84ef0a06142c78e8f1102a6012c20c808f1c9e00dc0048ee3004a001c6f680111842166429287fb0652364a008cf1d0832012c0a990b70ad63c84477805f0022389422a846d27063c34a6087350f8e01ea008cee31c9e00dc78e822f1e46134c1009163292a5302003c0091dc6023c72780370a063c742858f110832012c2778095000e42dc2b592ad1e42389423993ad1d1603f40be83d51d8208bc79184d3272e149c39f94c12362121c46a40079dc6393c78e841902a613bc0038f2118420042012c0090111004683680fd0a7a3a2a004c159011e393c2818f1d0a163c4420c804b02a613bc04a802502f2063c0cd8e8b1e12004407e83cd216e3b0403580531e1a5304791800911ba16dc29340258a06081c85b90db1d16002c0be90d91c4a00949b5408f8a1a141c08281b5011d025607480e101b63c5c6f692ad1c49023e0ab8105026e02260cd80dc80ff03a407380db1e2e3b0471293550932185c234824f037e06dc96e407b87b610541f5406b842201aa003c03709be0a1483687fb0ffe001c3a3901f06520482035c43101ee01aa02fc2530bd208a424b847101dd015e0288017802e187c2fe8057153a081c5318a8716721f643ee8f5d10761bf41e6805e80af081c00b805714ba0d1c54540578cea1e7453387e71061014603782068037156c53a401794a6006c52b8051003601ec52a8a570c82005c02b89f2803701ec52a807f0bfa1154320808f1416022400d89f3066a02541c583b30cd241a415b8835055e293a04ac37d097a244a044ca0b011201fc4e38581106a20543238a4c811f024403d8a55011e19a450f807f0bfa41a4418878904fa02ec4198f71106a1e8450593cd13e60e3c164944f102617644e38163025a52346b9408f943e01fc22a8641097a292c047800b0aca0edc52482bd0a363ca41c68a0a811f069c52540898c3a295c0378a4a80f7294c03f8a4b209a153c432871f18d2227c44e8a490ab2156c5258a57001601ec7ae83ad141501fe22a88ba8047008c90540578d620054437881520f216c452640518032271a011c85b1eba005200ec55b00150056801861d002a002c1cf9103161a283c2ab8a0a802b187437b855b0771003e007886d00ad003e00e8029001e005435d80230016014404b4057801e00547f4801d00521aec011880c80a30aac2ff801d0052003c1ba80150d76008c3c2871d105e15d430e8871104a40b4446805110de1fcc880866f09ed0146044805703f6090c120821d08c202a4399896e80470dd430e839920022ebc154887110de21b43388201064a1e1c41287a10e3a0c642ba80232059005600783750052023c00e861d1152229c00a902d141e4004154886d04020c9438e8023811220ba00ac08f10623d7403f400f811e003c00c8a70801f) (ReplayFast.packedGroup 6 0x2a540198a148043004c005836900b644f40298a1b04fe0e940128091007a0084334403d8c22088c125807f0a8e07ac063402580b60eec1118079049601fc0dd80250b464524509401380a2016c0094033864e13c4019402b8a9a2722010c369043e096c315860100cd002e1038091074e00f451080630d4616f401580850562132428a8807008e3dfc0248a2b09ca12943f983e51f0e0fe40058a1d0c1e111c010847f1386126489a8f9110b64e2450f400b944200ac04285bd007a1a8c03180490fe614b440386071eee44ec50f8183001500ae516803d14421a8c0318557143e1dfc5cd8a1d10da008438e913513850086516803d010e21b438e80710d62021c0358363004200ac0d1803d0742289c3598b21145101ae436871d007a1a6456c836300d6020c1d08042810f021c9278a2a810f2e6c50f86f503fa157c2ab839b0191020e01e806b0bf6010c24a8a2680e3426c5134021807a00843008a268043021428d84550d6200f434c88951122288403180212466012442d88151eba2e6c21e406b85b601aa019c4b30d6e1a641b4838d059240d43c780330f3e1ee42ec831107ae040403881ab0ad607c43ac93c50f21001600c8005000501e631a86110446151c0498078810344041ba82a52125009e0178a670d461324013407f9312004a03ec6b110c221bc87d933280f70b14a2e407580b6000a036c02f010e2a72035c06b06e600f2007c00f0089001600284d480d700140e0402b800a00aa034c005038d01960028b3680c700144c34061800a091a02fc0051189016e002871280b3001438c404f800a1c52026c0051535011600289d4807f001450c403d800a28ba01dc00514a900e60028a9680630014464402f800a2a7a012c005040e071c2a78044803300141c4401786f2007a009c0050099001e29090c4800b004c0038005040e01a437a803500fa018402c4013800e00141618090800f004c0128007000a01a437a8037002e0062012c00500d21bd438b80371ae600940318a528027001403486f50e2e024401b80131ae600940318a6312720914035401380d2001410380130fea001c01b805a8027001400380690dea0062003c00500d21bd438b80910c26154c2238ec30ca205c40034005800a01a41c98207067e1bd40488179006a00c416d801300721ac489e869d1b020efc2649165005e09d4437832f065a1fb43f9852d1f0e13e4a2b841b0f4a0a342a4803b06920d8c33f82cd02621d5c0d5901e8073004c0348031006a0014103833f006e00e401e92068073004c0348035000a081c19f8037007200f62a98a4106ae0efa01cc0690dea00c4002834906c6274c7178a168027298c01a803900d200c401a8005067e00f41df92070026272201ec03f040e01a42a485530e9a28d2009c00500d20e4c103803f201a21b47b8886f102a1fcc3148035280a00dc10d80650026207c88d8a350f2a19f40b185530b4613d47bc83f9007a1db201fc037148d00c601a800500d200c401b802500c6298a018c03100c6010a01ec68b271500c61c9833f14020d9437c83be800b00fc048860d006219a40348ff110de1fcc01a80050086018c531803714a601a40488171040e00e453887f503de29045478553088e013c13d400581221834018817100d21bd492c837b059e50bc91880050a6217bc01e807b00be3b7a035c03700d628b201fc0910ab6081c0348037143e0efc51686290a36288434e803f140d01a61038051089601440348a1a80d7018c0124069812205c40288a6700d2275ca17806a80d3014401b8a57012201a452280571532183401886690c5a11042538a670c160864036837b24b2156c0028a7506820af46e28dc10bc23dda036c05114ce01ae26c8a9c80d301442a98613006e2a7403180250bba112a02cca6f00b229d2025c04b206e014a033c7b31425018e028820705b6018c08b80910ab61ac4048832b05b60af42268f6310923d746098b9b0cd20ec419a855f1dce0e645054063840e1a7c8a68035089a02048958a0680b7298402b8a34800f0e040034059801e272a02ac3bd039d01364aa8054807f0e6419385ec80670da434c86d70ba23e349994017802e294200fc03f059e007c01985cd00c60d7a01fc2cf003e00cc2c5824d007e057c026807526ce00cc477404d809a019c356403f859e007c019858b0da64d9c180403380660b3c165818b057a00ce00f803f00660b3c02d80590252099202cc2cf1ede0b3c02c82fe80670b3c180805b006650bc1af822d287100ce00f803300c714f401fc113040d00ce167830100b64d9a00fc2cf003e193c32a806b047a0d7a00fc00500060f4c0004005806a0b3c019803900d2196c01980050cba00d403184a500d2007c73283d31ce5007e167835b033a0ebc036854905b600fc00f8e1507a63882034c171006500fe74483d31d05007e0a28179067e03fc04581650ec21d8c3af87490eaa1d043b3840506a204c406180c1035a1b0c3168571003e2024533858f153900ce0028063006a01b41678b6c800b00fc385803f0066158400282cf0d8a1a2c01a8fc3225a17d403580690e0230a42ae93bd154e0f8c03a88d904c900fe16782cb007e05aa03dc1cd04c901ae16780f700b61542031c2cf12c60b3c165818b079d017e10a86ac80b708443364055870e000a029c2670732)) (q (ReplayFast.packedGroup 4 0x1e5c40a874b0a4200240468862800f0144005833500ba36246c68207000e01b400d4007835606a40bc804302b618a437b886f10da1e8440a871d005200fc02f804d00620b142d68b910d961a7c06283210b8a04040fa80068053010c012928500061b7c2b58f6314c5005e001803a8027005c009401f803e004a008c6410021009e3208058804b1a643528a0080431e843cb86bd22b647f403d401d840e00ac0224015800601f2009ca610072000c35785610072081c2a686a30dbe216c00a855b0abe2a6401c82070a9a1a8c36f885b1eba321c0098bb0802b00a40888af480273fa45d0400d808a000e000800306e6010c005d1c50121000e1ba89c900ca0dd4001802d1395000e032837506e601444eb804113a500060288069040e002c1b4805100422a740008669043e18ac3d98a1680030144010800b153a016c0008033002601540fe803d14821864012400180de17ec00583690002000c1c9827f002a153c5204003948a018402b915f10c22a2c40a8557010a0bcc54e40018016000c3348029003a0002001c5fb06d20ddc46688d10019000600580130c82013c0f9808500023adc30b8053004e0da4091853f0a92211c3b68f2680033adc48b844706d2190402780030bf60e2c06a8001004e14fc3d58a5f0386291a019c0290016) (q (ReplayFast.packedGroup 3 0x1434c86a1150d0016001803500021bd402d8005059e0ee49f586690c56276c004c00f06c6007a001c0910012014400186991539000e000800f00a2000c00989d714360b3c0b893eb009619a431180808007002c0288019000601d2007c001004e024400783b1000e0042007c00100a2009c00780170cd200448838014802f005c04893eb0001005e0008027059e001200ac043004601da007c051005e003c005c00700010026028805a800b00040028007806e0244003856100b5001e048805100160cd402e8d891b1a081c003805d0086282c01d889f002e295c5298399058a1adc0128015035206ac93980212256) (ReplayFast.packedGroup 2 0x488001000600fc0018051005e001416793eb0cd2002c0228ff110ea1c84152804d00b6002432940058016006402180050cd205c4a2f400580060144017800b008a01cc01f4003812200040018007000a007400689d30abe16344e340058c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29612 : (runProg 6 (evenMask 217) (s29612,get4 s29612 0) p29612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h91 h96 h106 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R Z5663 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z6906,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,(R (R Z3982 u14 14) u78 78),Z175,Z175⟩,⟨Z1157,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1157,Z1157⟩,⟨Z1974,(R Z5843 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2930 121),(R Z7292 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4210,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1337,Z5087,Z1337,Z1337⟩,⟨(R u111 Z2221 111),Z6186,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u111 Z3243 111),Z7733,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4610 u124 124),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5397 u112 112) u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2581,Z6515,Z2581,Z2581⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),Z5701,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),Z6996,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R (R Z4008 u14 14) u78 78),Z225,Z225⟩,⟨Z1181,(R Z4911 u106 106),Z1181,Z1181⟩,⟨(R u111 Z2023 111),Z5958,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2951 57),Z7513,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4291 u114 114),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1398,(R Z5174 u112 112),Z1398,Z1398⟩,⟨Z2259,Z6266,Z2259,Z2259⟩,⟨Z3339,(R Z7765 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z765 16),(R (R Z4734 u14 14) u78 78),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1564,(R Z5460 u91 91),Z1564,Z1564⟩,⟨Z2665,Z6570,Z2665,Z2665⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1097,Z1097⟩,⟨(R u53 Z1874 53),(R Z5751 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,Z7118,Z2859,Z2859⟩⟩,⟨⟨Z302,(R (R (R Z4039 u14 14) u78 78) u124 124),Z302,Z302⟩,⟨(R Z1234 u96 96),(R Z4972 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2080 u112 112),Z6030,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3014 57),(R Z7651 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4354 u91 91),Z546,Z546⟩,⟨Z1450,(R Z5275 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2330 109),Z6402,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3386,(R Z7826 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z887,(R (R (R Z4753 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5495 u91 91) u114 114),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2699,Z6653,Z2699,Z2699⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1123,Z1123⟩,⟨Z1939,(R (R Z5787 u106 106) u124 124),Z1939,Z1939⟩,⟨Z2907,(R Z7187 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4126,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1302,(R Z5022 u112 112),Z1302,Z1302⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R Z3182 u64 64),Z7693,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4531 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),(R Z5353 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6474,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,Z3445⟩,⟨⟨Z941,(R (R (R Z4777 u14 14) u78 78) u112 112),Z941,Z941⟩,⟨(R u65 Z1700 65),(R Z5549 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z6763 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,(R (R Z5669 u106 106) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3988 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1163,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1163,Z1163⟩,⟨Z1981,(R (R Z5851 u112 112) u124 124),Z1981,Z1981⟩,⟨(R u121 Z2936 121),Z7357,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4234,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R Z5108 u112 112),Z1346,Z1346⟩,⟨Z2230,Z6202,Z2230,Z2230⟩,⟨(R u111 Z3247 111),(R Z7740 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z717,(R (R Z4663 u112 112) u124 124),Z717,Z717⟩,⟨(R (R Z1552 u78 78) u96 96),Z5411,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2623,(R Z6529 u64 64),Z2623,Z2623⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z4821 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R Z5715 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z7008 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4015 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1196 32),Z4936,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨(R u57 Z2955 57),Z7534,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4306,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1405 32),Z5207,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2267,Z6286,Z2267,Z2267⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4739 u14 14) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1568,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1568,Z1568⟩,⟨Z2670,Z6594,Z2670,Z2670⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R (R Z4850 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u117 Z1907 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),Z7124,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z321,(R (R Z4043 u14 14) u78 78),Z321,Z321⟩,⟨(R u57 Z1248 57),(R Z4995 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6050,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),Z7663,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,(R Z5294 u112 112),Z1471,Z1471⟩,⟨Z2348,Z6418,Z2348,Z2348⟩,⟨Z3415,(R Z7836 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z901,(R (R (R Z4758 u14 14) u78 78) u106 106),Z901,Z901⟩,⟨(R u32 Z1611 32),Z5521,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6666,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1127,Z1127⟩,⟨Z1954,(R Z5801 u112 112),Z1954,Z1954⟩,⟨Z2911,Z7238,Z2911,Z2911⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4150 u106 106),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1316,(R Z5040 u112 112),Z1316,Z1316⟩,⟨Z2160,Z6122,Z2160,Z2160⟩,⟨Z3204,Z7701,Z3204,Z3204⟩⟩,⟨⟨Z637,(R (R Z4561 u106 106) u112 112),Z637,Z637⟩,⟨(R u32 Z1504 32),(R Z5363 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u111 Z2452 111) u112 112),(R Z6490 u64 64),(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,Z3471⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4781 u14 14) u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1729,(R Z5556 u124 124),Z1729,Z1729⟩,⟨(R u117 Z2741 117),Z6831,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,(R (R Z5687 u112 112) u114 114),Z1817,Z1817⟩,⟨(R u117 Z2783 117),Z6962,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3993 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R (R Z4896 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u111 Z2008 111),(R Z5856 u114 114),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2943 121),(R Z7387 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R Z5138 u106 106),Z1363,Z1363⟩,⟨Z2239,Z6218,Z2239,Z2239⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7753 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z745,(R (R Z4682 u114 114) u124 124),Z745,Z745⟩,⟨(R u32 Z1556 32),(R (R Z5421 u91 91) u106 106),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2646,Z6538,Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5733 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2834 117),(R Z7026 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1205,Z4951,Z1205,Z1205⟩,⟨Z2052,Z5994,Z2052,Z2052⟩,⟨(R u57 Z3000 57),(R Z7604 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z514,(R Z4326 u91 91),Z514,Z514⟩,⟨Z1418,(R Z5221 u91 91),Z1418,Z1418⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6358,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3372,(R Z7793 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R Z5477 u91 91),Z1593,Z1593⟩,⟨Z2677,Z6614,Z2677,Z2677⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z4855 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5773 u106 106) u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2899,Z7139,Z2899,Z2899⟩⟩,⟨⟨Z330,(R (R Z4047 u14 14) u78 78),Z330,Z330⟩,⟨(R u121 Z1270 121),(R Z5009 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6066,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3075 u64 64),Z7678,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4406,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1479,(R (R Z5320 u91 91) u112 112),Z1479,Z1479⟩,⟨Z2365,Z6434,Z2365,Z2365⟩,⟨Z3422,(R Z7845 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4764 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5532 u106 106),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u53 Z2722 53),(R Z6685 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1134,Z1134⟩,⟨Z1964,Z5807,Z1964,Z1964⟩,⟨(R u57 Z2918 57),Z7246,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4178 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,(R Z5046 u114 114),Z1326,Z1326⟩,⟨Z2193,Z6142,Z2193,Z2193⟩,⟨(R Z3208 u125 125),Z7708,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4567 u106 106) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1511 32),(R Z5373 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6495,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3489⟩,⟨⟨(R u4 Z976 4),(R (R Z4787 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),(R Z5576 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),(R Z6868 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z5692 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z6982,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4002 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R Z4900 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2013,(R Z5866 u124 124),Z2013,Z2013⟩,⟨(R u57 Z2947 57),Z7503,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4270,Z440,Z440⟩,⟨Z1367,(R Z5155 u106 106),Z1367,Z1367⟩,⟨Z2247,Z6242,Z2247,Z2247⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7759,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u111 Z749 111),Z4714,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1560 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,Z6554,Z2659,Z2659⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z5745,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2844 117),(R Z7052 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4032 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1229 u96 96),(R Z4964 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,Z6010,Z2059,Z2059⟩,⟨(R u57 Z3010 57),(R Z7642 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,(R (R Z4343 u91 91) u112 112),Z541,Z541⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5258 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6382,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3378,(R Z7811 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5490 u91 91) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2689,Z6634,Z2689,Z2689⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1117,Z1117⟩,⟨Z1931,(R Z5782 u106 106),Z1931,Z1931⟩,⟨Z2903,(R Z7169 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z335 4),(R Z4081 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R Z5016 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2143,Z6082,Z2143,Z2143⟩,⟨Z3158,Z7688,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R Z4490 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u125 125),Z5329,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6454,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3428⟩,⟨⟨Z928,(R (R (R Z4769 u14 14) u78 78) u91 91),Z928,Z928⟩,⟨Z1659,Z5541,Z1659,Z1659⟩,⟨(R u53 Z2729 53),(R Z6710 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3975 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1146,Z1146⟩,⟨Z1970,(R Z5815 u124 124),Z1970,Z1970⟩,⟨(R u57 Z2926 57),(R Z7282 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,Z4190,Z387,Z387⟩,⟨Z1330,(R Z5066 u112 112),Z1330,Z1330⟩,⟨Z2213,Z6162,Z2213,Z2213⟩,⟨(R Z3233 u64 64),Z7723,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,(R Z4582 u106 106),Z705,Z705⟩,⟨Z1531,(R Z5381 u106 106),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6506,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z5656 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z6880 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R Z4797 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R (R Z5665 u106 106) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z6908,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3984 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1158,Z1158⟩,⟨Z1975,(R Z5845 u112 112),Z1975,Z1975⟩,⟨(R u121 Z2932 121),Z7338,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4214 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1338,(R (R Z5092 u91 91) u106 106),Z1338,Z1338⟩,⟨(R u111 Z2222 111),Z6190,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3244,Z7735,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z711 16),(R Z4611 u124 124),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1548 u96 96),(R (R Z5400 u112 112) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,Z6517,Z2582,Z2582⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z5704,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z6997,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R (R Z4010 u14 14) u78 78) u106 106),Z228,Z228⟩,⟨Z1182,(R Z4914 u112 112),Z1182,Z1182⟩,⟨Z2026,Z5962,Z2026,Z2026⟩,⟨(R u57 Z2952 57),Z7514,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4294,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1399 32),(R Z5176 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2261,Z6270,Z2261,Z2261⟩,⟨Z3341,(R Z7768 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4735 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1565,(R Z5462 u91 91),Z1565,Z1565⟩,⟨Z2666,Z6578,Z2666,Z2666⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z4847 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R Z5754 u106 106) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,Z7119,Z2878,Z2878⟩⟩,⟨⟨Z303,(R (R (R Z4040 u14 14) u78 78) u124 124),Z303,Z303⟩,⟨Z1235,Z4978,Z1235,Z1235⟩,⟨(R Z2081 u112 112),Z6034,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3015 57),Z7655,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4358 u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1464,(R Z5276 u106 106),Z1464,Z1464⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6406,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3390,(R Z7829 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z888,(R (R Z4754 u14 14) u78 78),Z888,Z888⟩,⟨(R u32 Z1607 32),(R Z5501 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6654,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z1124,Z1124⟩,⟨Z1942,(R (R Z5796 u112 112) u114 114),Z1942,Z1942⟩,⟨Z2908,Z7227,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z346 4),(R Z4130 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R Z5026 u124 124),Z1305,Z1305⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨Z3183,(R Z7696 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z599,(R Z4542 u124 124),Z599,Z599⟩,⟨Z1500,Z5354,Z1500,Z1500⟩,⟨(R u111 Z2444 111),Z6478,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3446⟩,⟨⟨Z942,(R (R (R Z4778 u14 14) u78 78) u114 114),Z942,Z942⟩,⟨Z1706,(R Z5550 u106 106),Z1706,Z1706⟩,⟨(R u117 Z2737 117),Z6795,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,(R Z5670 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2763 53),Z6927,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1164,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1164,Z1164⟩,⟨Z1984,(R Z5852 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z7361 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨(R u111 Z2233 111),Z6206,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u111 Z3256 111),Z7743,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z742,(R Z4674 u114 114),Z742,Z742⟩,⟨Z1553,(R Z5416 u124 124),Z1553,Z1553⟩,⟨Z2634,(R Z6530 u64 64),Z2634,Z2634⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z4822 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R Z5718 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),(R Z7015 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4016 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R Z4937 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2035,Z5982,Z2035,Z2035⟩,⟨(R u57 Z2956 57),Z7559,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4310,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1407 32),(R Z5208 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2268,(R Z6290 u64 64),Z2268,Z2268⟩,⟨Z3355,Z7783,Z3355,Z3355⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4740 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1571,(R (R Z5471 u91 91) u106 106),Z1571,Z1571⟩,⟨Z2671,Z6602,Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R Z5760 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2893,(R Z7127 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z327,(R (R Z4044 u14 14) u78 78),Z327,Z327⟩,⟨(R u57 Z1250 57),(R Z5002 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),Z6054,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3072,(R Z7666 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4382 u106 106),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1473,(R Z5296 u112 112),Z1473,Z1473⟩,⟨Z2359,Z6422,Z2359,Z2359⟩,⟨Z3417,(R Z7839 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z911,(R (R Z4759 u14 14) u78 78),Z911,Z911⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5523,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2717 u124 124),(R Z6670 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1128,Z1128⟩,⟨Z1959,(R Z5802 u114 114),Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z7239,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4152 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R Z5041 u112 112),Z1317,Z1317⟩,⟨Z2161,Z6126,Z2161,Z2161⟩,⟨(R Z3205 u125 125),Z7703,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4562 u106 106) u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1505,Z5364,Z1505,Z1505⟩,⟨(R u16 Z2467 16),(R Z6491 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3472⟩,⟨⟨(R Z969 u91 91),(R (R Z4783 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1734,(R (R Z5566 u112 112) u114 114),Z1734,Z1734⟩,⟨(R u117 Z2742 117),Z6844,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,(R Z5688 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2787 117),(R Z6970 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3994 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R (R Z4897 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2010,(R (R Z5860 u114 114) u124 124),Z2010,Z2010⟩,⟨(R u121 Z2944 121),(R Z7394 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4254 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,(R Z5148 u106 106),Z1364,Z1364⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7754,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4686 u114 114),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1557 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2648,Z6542,Z2648,Z2648⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u117 Z1069 117),(R (R Z4838 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z5734 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2835 117),(R Z7030 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4027 u14 14) u78 78) u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1212,(R (R Z4956 u91 91) u106 106),Z1212,Z1212⟩,⟨Z2053,Z5998,Z2053,Z2053⟩,⟨(R u57 Z3001 57),Z7634,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z515,(R (R Z4330 u91 91) u106 106),Z515,Z515⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5228 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6362,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3373,(R Z7807 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R Z5478 u91 91) u124 124),Z1594,Z1594⟩,⟨Z2678,Z6622,Z2678,Z2678⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1113,Z1113⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5777 u106 106) u114 114),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2900,Z7140,Z2900,Z2900⟩⟩,⟨⟨Z332,(R (R Z4048 u14 14) u78 78),Z332,Z332⟩,⟨(R u121 Z1271 121),Z5011,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2137,Z6070,Z2137,Z2137⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7681 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4410 u124 124),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1481,(R Z5322 u91 91),Z1481,Z1481⟩,⟨(R u109 Z2382 109),Z6442,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3424,(R Z7851 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5533,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u53 Z2723 53),(R Z6686 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z4874 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1965,(R Z5808 u124 124),Z1965,Z1965⟩,⟨(R u57 Z2920 57),Z7252,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1327,(R Z5048 u124 124),Z1327,Z1327⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R Z3209 u125 125),(R Z7711 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4574 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1513 32),(R (R Z5376 u106 106) u114 114),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6497,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩,⟨⟨(R u4 Z978 4),(R (R Z4788 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5585 u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2748 117),(R Z6873 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z5693 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z6983,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4004 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1178,Z1178⟩,⟨(R u111 Z2014 111),(R Z5867 u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2948 57),Z7504,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z456,(R Z4274 u106 106),Z456,Z456⟩,⟨Z1394,(R Z5156 u106 106),Z1394,Z1394⟩,⟨Z2248,Z6246,Z2248,Z2248⟩,⟨Z3323,Z7761,Z3323,Z3323⟩⟩,⟨⟨(R u111 Z750 111),(R Z4722 u124 124),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1561 32),(R Z5452 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2660,Z6562,Z2660,Z2660⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3831,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5746,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),(R Z7067 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R (R Z4034 u14 14) u78 78),Z281,Z281⟩,⟨(R Z1230 u96 96),(R Z4965 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2068,Z6014,Z2068,Z2068⟩,⟨(R u57 Z3011 57),Z7644,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4344 u91 91) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5259,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6386,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3382,(R Z7814 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R Z4749 u14 14) u78 78),Z864,Z864⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5492 u91 91) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2690,Z6638,Z2690,Z2690⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z1118,Z1118⟩,⟨Z1933,(R Z5784 u106 106),Z1933,Z1933⟩,⟨Z2904,(R Z7172 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4110 u124 124),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1288,(R Z5017 u106 106),Z1288,Z1288⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R Z3179 u64 64),Z7689,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4498,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u125 125),(R Z5330 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6458,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,Z3430⟩,⟨⟨Z935,(R (R Z4773 u14 14) u78 78),Z935,Z935⟩,⟨(R u1 Z1663 1),(R Z5542 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3976 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1151,Z1151⟩,⟨Z1971,(R (R Z5838 u112 112) u114 114),Z1971,Z1971⟩,⟨(R u57 Z2927 57),Z7283,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,Z5072,Z1331,Z1331⟩,⟨(R Z2215 u47 47),(R Z6166 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7725,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4586 u106 106),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1533,(R Z5383 u112 112),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,(R Z5657 u114 114),Z1770,Z1770⟩,⟨(R u53 Z2755 53),(R Z6883 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4798 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,(R (R Z5666 u106 106) u114 114),Z1790,Z1790⟩,⟨(R u53 Z2760 53),(R Z6916 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3986 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1160,Z1160⟩,⟨Z1976,(R Z5846 u112 112),Z1976,Z1976⟩,⟨(R u121 Z2933 121),(R Z7342 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4216 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R (R Z5095 u91 91) u112 112),Z1339,Z1339⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨(R u111 Z3245 111),Z7736,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u16 Z713 16),Z4615,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5402 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2585,Z6518,Z2585,Z2585⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R Z5708 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R Z7000 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z244,(R (R (R Z4012 u14 14) u78 78) u106 106),Z244,Z244⟩,⟨(R u32 Z1184 32),Z4920,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7518,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4298,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1400 32),(R Z5177 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2264,Z6274,Z2264,Z2264⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z767 16),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1566,(R (R Z5464 u91 91) u106 106),Z1566,Z1566⟩,⟨Z2667,Z6581,Z2667,Z2667⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z4848 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R (R Z5755 u106 106) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),Z7120,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4041 u14 14) u78 78),Z304,Z304⟩,⟨(R u57 Z1239 57),Z4991,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u112 112),Z6038,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3036 121),Z7656,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4362 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1469,(R Z5278 u112 112),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6410,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3412,(R Z7832 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z890,(R (R Z4756 u14 14) u78 78),Z890,Z890⟩,⟨(R u32 Z1608 32),(R Z5504 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6655,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1125,Z1125⟩,⟨Z1945,(R Z5798 u112 112),Z1945,Z1945⟩,⟨Z2909,Z7233,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z347 4),Z4134,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5027,Z1310,Z1310⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨Z3199,Z7699,Z3199,Z3199⟩⟩,⟨⟨(R Z620 u14 14),Z4547,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1501 32),(R Z5356 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2446 111),Z6486,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3469⟩,⟨⟨(R Z964 u91 91),(R (R Z4779 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1712,(R Z5552 u112 112),Z1712,Z1712⟩,⟨(R u117 Z2738 117),Z6821,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5673 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2781 117),(R Z6931 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1165,(R (R Z4894 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z1998 u47 47),(R (R Z5854 u114 114) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2938 121),Z7365,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4242 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5128 u106 106),Z1349,Z1349⟩,⟨(R u111 Z2234 111),Z6210,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3259 u125 125),(R Z7747 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z743,(R Z4676 u114 114),Z743,Z743⟩,⟨(R u32 Z1554 32),Z5417,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z6531 u64 64),Z2635,Z2635⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R Z5722 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),Z7018,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z257,(R (R (R Z4022 u14 14) u78 78) u112 112),Z257,Z257⟩,⟨(R u32 Z1200 32),Z4943,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,Z5986,Z2038,Z2038⟩,⟨(R u121 Z2979 121),(R Z7577 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z493,(R Z4314 u91 91),Z493,Z493⟩,⟨(R u32 Z1412 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6350,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3357,Z7787,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R Z4741 u14 14) u78 78) u106 106),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1572,(R (R Z5472 u91 91) u106 106),Z1572,Z1572⟩,⟨Z2672,Z6606,Z2672,Z2672⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1104,Z1104⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2894,Z7128,Z2894,Z2894⟩⟩,⟨⟨Z328,(R (R Z4045 u14 14) u78 78),Z328,Z328⟩,⟨(R u57 Z1254 57),(R Z5005 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6058,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3073 u64 64),(R Z7672 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R Z5302 u114 114),Z1475,Z1475⟩,⟨Z2360,Z6426,Z2360,Z2360⟩,⟨Z3418,(R Z7842 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5525 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6674,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z4871 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1961,(R Z5803 u114 114),Z1961,Z1961⟩,⟨(R u57 Z2916 57),Z7242,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4166 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,(R Z5042 u114 114),Z1319,Z1319⟩,⟨Z2162,Z6130,Z2162,Z2162⟩,⟨(R Z3206 u125 125),(R Z7704 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z639,(R (R Z4563 u106 106) u112 112),Z639,Z639⟩,⟨Z1507,(R Z5366 u112 112),Z1507,Z1507⟩,⟨(R u16 Z2469 16),Z6493,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3475⟩,⟨⟨Z970,(R (R (R Z4784 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨Z1735,(R Z5570 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2744 117),(R Z6847 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),(R Z5689 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),Z6977,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3995 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1174,Z1174⟩,⟨(R u111 Z2011 111),(R (R Z5861 u114 114) u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7397 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1365,(R (R Z5150 u106 106) u112 112),Z1365,Z1365⟩,⟨Z2243,(R Z6230 u64 64),Z2243,Z2243⟩,⟨(R (R Z3314 u96 96) u112 112),Z7755,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4690 u114 114),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1558 32),(R Z5429 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2649,Z6546,Z2649,Z2649⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2836 117),(R Z7033 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z277,(R (R (R Z4028 u14 14) u78 78) u114 114),Z277,Z277⟩,⟨Z1221,(R (R Z4959 u91 91) u112 112),Z1221,Z1221⟩,⟨Z2055,Z6002,Z2055,Z2055⟩,⟨(R u57 Z3002 57),Z7635,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R Z4334 u91 91),Z517,Z517⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5234,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6370,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3375,Z7808,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4746 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,(R Z5479 u91 91),Z1595,Z1595⟩,⟨Z2680,(R Z6626 u64 64),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R Z4857 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1924,(R (R Z5778 u106 106) u114 114),Z1924,Z1924⟩,⟨Z2901,(R Z7162 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z333,(R Z4062 u91 91),Z333,Z333⟩,⟨(R u121 Z1279 121),(R Z5012 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z6074,Z2138,Z2138⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7684 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,(R Z5326 u91 91),Z1485,Z1485⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6446 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3425⟩,⟨⟨Z917,(R (R Z4766 u14 14) u78 78),Z917,Z917⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5535 u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2725 53),Z6694,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1136,(R (R Z4875 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R Z7256 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4186,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5053,Z1328,Z1328⟩,⟨(R Z2210 u47 47),Z6150,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7714,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4578 u106 106) u124 124),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1515 32),(R Z5377 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5586,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2751 117),Z6874,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1033 53),(R (R Z4814 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1831 4),(R (R Z5695 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),Z6988,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4005 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1179,Z1179⟩,⟨(R u111 Z2018 111),Z5923,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2949 57),(R Z7511 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4278,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5158 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2254,Z6254,Z2254,Z2254⟩,⟨Z3331,(R Z7762 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u111 Z751 111),(R Z4726 u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u32 Z1562 32),(R (R Z5454 u91 91) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R Z6566 u64 64),Z2661,Z2661⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R Z4844 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1865,Z5748,Z1865,Z1865⟩,⟨(R u117 Z2847 117),Z7084,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z289,(R (R Z4036 u14 14) u78 78),Z289,Z289⟩,⟨(R Z1232 u96 96),(R Z4969 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2077 u112 112),Z6022,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3012 57),Z7647,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4346 u91 91) u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5263,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6394,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3384,(R Z7817 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z882,(R (R Z4750 u14 14) u78 78),Z882,Z882⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5493 u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2691,Z6646,Z2691,Z2691⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),Z1119,Z1119⟩,⟨Z1935,(R Z5785 u106 106),Z1935,Z1935⟩,⟨Z2905,Z7177,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z340 4),Z4118,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z5018 u106 106) u124 124),Z1299,Z1299⟩,⟨Z2147,Z6094,Z2147,Z2147⟩,⟨(R Z3180 u64 64),Z7691,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4502 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u125 125),(R Z5333 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6462,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3441⟩,⟨⟨Z938,(R (R (R Z4774 u14 14) u78 78) u106 106),Z938,Z938⟩,⟨(R u65 Z1689 65),(R (R Z5544 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2734 53),(R Z6730 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3978 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1153,Z1153⟩,⟨Z1972,(R (R Z5839 u112 112) u114 114),Z1972,Z1972⟩,⟨(R u57 Z2928 57),(R Z7286 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,(R Z5078 u106 106),Z1335,Z1335⟩,⟨(R u111 Z2216 111),Z6170,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7726 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4595 u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1535,(R Z5387 u124 124),Z1535,Z1535⟩,⟨Z2575,Z6513,Z2575,Z2575⟩,Z3501⟩,⟨⟨(R u4 Z987 4),(R (R Z4794 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z5660 u124 124),Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z6900 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,(R Z5667 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2761 53),Z6921,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z3987 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1161,Z1161⟩,⟨Z1977,(R (R Z5850 u112 112) u124 124),Z1977,Z1977⟩,⟨(R u121 Z2934 121),Z7344,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4230 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5100 u91 91),Z1340,Z1340⟩,⟨(R u111 Z2228 111),Z6198,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3246,Z7737,Z3246,Z3246⟩⟩,⟨⟨Z716,(R (R Z4662 u112 112) u124 124),Z716,Z716⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5407 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R (R Z5710 u106 106) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z7004,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4013 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1191 32),(R Z4930 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u57 Z2954 57),(R Z7521 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4302 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1401 32),(R Z5191 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2266,Z6278,Z2266,Z2266⟩,⟨Z3352,(R Z7781 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4737 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1567,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1567,Z1567⟩,⟨Z2668,Z6582,Z2668,Z2668⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1101,Z1101⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5756 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2881 u64 64),Z7123,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z315,(R (R Z4042 u14 14) u78 78),Z315,Z315⟩,⟨(R u57 Z1242 57),(R Z4992 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R Z7659 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4366 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R Z5282 u124 124),Z1470,Z1470⟩,⟨(R (R u109 Z2346 109) u125 125),Z6414,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3413,Z7833,Z3413,Z3413⟩⟩,⟨⟨Z895,(R (R Z4757 u14 14) u78 78),Z895,Z895⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5507 u91 91) u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R Z2715 u114 114),Z6658,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1126,Z1126⟩,⟨Z1949,(R Z5800 u112 112),Z1949,Z1949⟩,⟨Z2910,(R Z7237 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4142,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1311,(R Z5038 u112 112),Z1311,Z1311⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4554 u106 106),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u32 Z1502 32),Z5362,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2447 111),(R Z6489 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3470⟩,⟨⟨Z966,(R (R Z4780 u14 14) u78 78),Z966,Z966⟩,⟨Z1723,(R Z5553 u114 114),Z1723,Z1723⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,(R Z5677 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2782 117),(R Z6958 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1166,Z1166⟩,⟨Z2007,(R Z5855 u114 114),Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R Z7382 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4250,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5131 u112 112),Z1358,Z1358⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨Z3292,Z7750,Z3292,Z3292⟩⟩,⟨⟨(R u111 Z744 111),(R Z4678 u114 114),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1555 32),(R Z5420 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,Z6534,Z2639,Z2639⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z4824 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R (R Z5732 u112 112) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2833 117),(R Z7021 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z264,(R (R (R Z4024 u14 14) u78 78) u112 112),Z264,Z264⟩,⟨(R u32 Z1202 32),(R Z4949 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7587 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z512,(R Z4322 u91 91),Z512,Z512⟩,⟨(R u32 Z1413 32),(R Z5220 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6354,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3359,(R Z7790 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4742 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1573,(R (R Z5474 u91 91) u112 112),Z1573,Z1573⟩,⟨Z2675,Z6610,Z2675,Z2675⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z4854 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R (R Z5769 u106 106) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2895,(R Z7136 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z329,(R (R Z4046 u14 14) u78 78),Z329,Z329⟩,⟨(R u121 Z1268 121),(R Z5006 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6062,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3074 u64 64),(R Z7677 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4398 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5311 u124 124),Z1476,Z1476⟩,⟨Z2362,Z6430,Z2362,Z2362⟩,⟨Z3420,Z7844,Z3420,Z3420⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4762 u14 14) u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u32 Z1617 32),(R Z5529 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),Z6682,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,(R (R Z4872 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1963,(R (R Z5804 u114 114) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2917 57),Z7243,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4174,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5044 u114 114) u124 124),Z1325,Z1325⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R Z3207 u125 125),Z7707,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4566 u106 106) u114 114),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1509,Z5372,Z1509,Z1509⟩,⟨(R u16 Z2472 16),Z6494,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3488⟩,⟨⟨(R u4 Z973 4),(R (R Z4785 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1736,(R Z5571 u112 112),Z1736,Z1736⟩,⟨(R u117 Z2745 117),(R Z6862 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1023,Z1023⟩,⟨(R u4 Z1825 4),(R Z5691 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),(R Z6981 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3996 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R Z4899 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u111 Z2012 111),Z5865,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2946,Z7502,Z2946,Z2946⟩⟩,⟨⟨Z436,Z4266,Z436,Z436⟩,⟨Z1366,(R (R Z5154 u106 106) u124 124),Z1366,Z1366⟩,⟨Z2245,Z6238,Z2245,Z2245⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7758 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z748,(R Z4698 u124 124),Z748,Z748⟩,⟨(R u32 Z1559 32),(R Z5430 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2658,Z6550,Z2658,Z2658⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R (R Z4840 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u68 Z1862 68),(R Z5737 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2843 117),(R Z7036 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4031 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1224,(R (R Z4963 u91 91) u124 124),Z1224,Z1224⟩,⟨Z2056,Z6006,Z2056,Z2056⟩,⟨(R u57 Z3003 57),Z7638,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4342 u91 91) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5251 u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6378,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3376,Z7810,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4747 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1599,Z1599⟩,⟨Z2681,Z6630,Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R Z4858 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1928,(R Z5781 u106 106),Z1928,Z1928⟩,⟨Z2902,Z7165,Z2902,Z2902⟩⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5014 u106 106) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z6078,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4418,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5328,Z1487,Z1487⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6450,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3427⟩,⟨⟨Z922,(R (R Z4767 u14 14) u78 78),Z922,Z922⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5539 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z6698 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3974 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),Z1137,Z1137⟩,⟨Z1968,Z5813,Z1968,Z1968⟩,⟨(R u57 Z2922 57),(R Z7277 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4188,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R Z5054 u124 124),Z1329,Z1329⟩,⟨(R Z2212 u47 47),Z6154,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7722 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4579 u106 106) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1518,(R (R Z5379 u106 106) u124 124),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u4 Z982 4),(R (R Z4790 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5653 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6876,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z4815 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5699 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),(R Z6991 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4007 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z4903 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u111 Z2021 111),Z5954,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2950 57),Z7512,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4290 u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1396,(R Z5162 u124 124),Z1396,Z1396⟩,⟨Z2258,Z6262,Z2258,Z2258⟩,⟨Z3337,Z7764,Z3337,Z3337⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4733 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1563 32),(R (R Z5457 u91 91) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2662,(R Z6567 u64 64),Z2662,Z2662⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R (R Z4845 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R u117 Z2848 117),(R Z7117 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z301,(R (R (R Z4038 u14 14) u78 78) u124 124),Z301,Z301⟩,⟨(R Z1233 u96 96),Z4970,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2078 u112 112),(R Z6026 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3013 57),Z7648,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4350 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R Z6398 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7822 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z885,(R (R Z4752 u14 14) u78 78),Z885,Z885⟩,⟨(R Z1603 u96 96),(R (R Z5494 u91 91) u114 114),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2692,(R Z6650 u64 64),Z2692,Z2692⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1121,Z1121⟩,⟨Z1937,(R (R Z5786 u106 106) u124 124),Z1937,Z1937⟩,⟨Z2906,Z7179,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z341 4),Z4122,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R Z5019 u106 106),Z1300,Z1300⟩,⟨Z2149,(R Z6098 u64 64),Z2149,Z2149⟩,⟨(R Z3181 u64 64),Z7692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u125 125),Z5339,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6470,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,Z3443⟩,⟨⟨Z940,(R (R Z4775 u14 14) u78 78),Z940,Z940⟩,⟨(R u65 Z1698 65),(R (R Z5548 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R Z6747 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3980 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1156,Z1156⟩,⟨Z1973,(R (R Z5841 u112 112) u114 114),Z1973,Z1973⟩,⟨(R u57 Z2929 57),(R Z7289 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5081 u112 112),Z1336,Z1336⟩,⟨(R u111 Z2220 111),Z6182,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3237 u47 47),(R Z7729 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4599 u114 114),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1544,Z5389,Z1544,Z1544⟩,⟨Z2576,Z6514,Z2576,Z2576⟩,Z3503⟩,⟨⟨(R u4 Z989 4),(R (R Z4795 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5662,Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z6901,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29612 ok29612)

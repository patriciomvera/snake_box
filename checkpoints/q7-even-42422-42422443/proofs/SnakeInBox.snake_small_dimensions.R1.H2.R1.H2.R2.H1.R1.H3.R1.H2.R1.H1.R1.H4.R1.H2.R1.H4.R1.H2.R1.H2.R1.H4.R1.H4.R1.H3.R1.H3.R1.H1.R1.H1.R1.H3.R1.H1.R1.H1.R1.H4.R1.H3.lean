import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 140753059471464) (lf 90117)) (node (lf 10773348927599102173188) (lf 927853682350473292) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926681115941660810297348) (lf 126454441230426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 9298185947122674466894) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253521) (lf 3375461) (lf 6051252713483388846100) (lf 1253521)) (node (lf 1062952877965000868) (lf 126452897808486) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724082829) (lf 1026916379263713326) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1135032458745413732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 95666437472284) (lf 6936804522011184791584) (lf 1543675923)) (node (lf 101716973740197) (lf 1026922976333217820) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 963872580610506806) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 140752723279892) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 10604306544) (lf 1153049060572987452) (lf 14563942553)) (node (lf 68723570860085) (lf 918833290633904180) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832804045) (lf 963872580879171642) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 1022435873809694758) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1204359) (lf 3408193) (lf 1153006176397639692) (lf 1204359)) (node (lf 1035920284480454790) (lf 1135020364721520718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834057990211) (lf 139648580960368) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642343) (lf 1144030862041104468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3539307) (lf 8560172037099036901396) (lf 13624254603)) (node (lf 105015240155303) (lf 116558836432924) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 954862082686631988) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1022405085738827788) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 8926216220) (lf 1153049058693939232) (lf 14161240211)) (node (lf 31339772796951) (lf 113257751363612) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834406084) (lf 1026937269984591926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 1022413882771505178) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 954858787440328750) (lf 1153049061915164752) (lf 102264984453258)) (node (lf 8523341879) (lf 126454441230390) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 1035930176393625658) (lf 1810649) (lf 1810649)) (node (lf 3293449) (lf 846777893270290488) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3293511) (lf 990896381021896716) (lf 1351813)) (node (lf 15637749927) (lf 117656670568534) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 7527109347266800336942) (lf 5973286983) (lf 5973286983)) (node (lf 128108407095464) (lf 117655797973078) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 43433863553039) (lf 3424633) (lf 1153025968278323222) (lf 43433863553039)) (node (lf 3288719377) (lf 95663551791132) (lf 3288719377) (lf 3288719377)) (node (lf 16040714383) (lf 927840486801653812) (lf 16040714383) (lf 16040714383)) (node (lf 974931) (lf 1022398488803180558) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 138547525812252) (lf 1153022671488221232) (lf 954846693886673028)) (node (lf 8120639541) (lf 125351037190172) (lf 8120639541) (lf 8120639541)) (node (lf 16577667287) (lf 125352379449398) (lf 16577667287) (lf 16577667287)) (node (lf 2089211) (lf 828750299010629664) (lf 2089211) (lf 2089211))) (node (node (lf 88521357582479) (lf 98964972716084) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 927853684028194892) (lf 4228358201) (lf 4228358201)) (node (lf 17248755921) (lf 954875279242330188) (lf 17248755921) (lf 17248755921)) (node (lf 3162391) (lf 936852083230507068) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3359063) (lf 7674593210272011567118) (lf 204805)) (node (lf 12550758563) (lf 138546787336199) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 927837186790375470) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1144039658134208602) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3441023) (lf 990896381961420826) (lf 3288473613)) (node (lf 12148170915) (lf 102258474139676) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 98964100300852) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 140754333843470) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 116558836432901) (lf 8560136028093227171896) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 138546787581980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 7822347331036307374138) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 1022420480512458788) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830105) (lf 116553870131207) (lf 2214830105) (lf 2214830105)) (node (lf 5033746499) (lf 963886879093735508) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1144026463994839116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 1022431477910601798) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 5682263784414951669772) (lf 90119)) (node (lf 8412526037914533249156) (lf 1026932871938015237) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 139648580960346) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 1144027563506401358) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3506533) (lf 7674638249566820237332) (lf 1646745)) (node (lf 1062952877964951692) (lf 138547391594608) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306155323589) (lf 1144009971320176686) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 1144040757645934694) (lf 1941709) (lf 1941709))) (node (node (lf 1812127763) (lf 8925921308) (lf 1153022670414479392) (lf 1812127763)) (node (lf 103916265447589) (lf 1135009369000722460) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 102262634922038) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1022408384944848918) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 138549069389948) (lf 990910678028714046) (lf 32437539397651)) (node (lf 8389107741) (lf 1026919681690992692) (lf 8389107741) (lf 8389107741)) (node (lf 138553297895628) (lf 963872582892437562) (lf 138553297895628) (lf 138553297895628)) (node (lf 3227907) (lf 1022418282294476848) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3547567) (lf 990879888347234316) (lf 1597579)) (node (lf 3288670247) (lf 116555749425157) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 810743594062610478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 9298185950421209350228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3441009) (lf 1044956069761974292) (lf 11476885643)) (node (lf 105015105904783) (lf 126454441230364) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 1144013269854765108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856716849) (lf 828739303894351884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 125353386082332) (lf 990893084097576996) (lf 29139004497941)) (node (lf 34638307680279) (lf 116554273030172) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002017000365523092) (lf 1144030862041055286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077785) (lf 1022420479841370138) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537319477275) (lf 95663551791111) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705583) (lf 139648580960310) (lf 69823216705583) (lf 69823216705583)) (node (lf 1777873) (lf 102262635364410) (lf 1777873) (lf 1777873)) (node (lf 3260685) (lf 972878681226281016) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3490125) (lf 1153040261258608652) (lf 188423)) (node (lf 12416589993) (lf 1144031961552699397) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 8412553062806469427246) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1026938370301657174) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 3187075) (lf 1153009475872096282) (lf 113811198828687)) (node (lf 7583703057) (lf 1135002771930857500) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 8412670159695316156468) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 1022407284896333838) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 95668115193861) (lf 1153029268558086192) (lf 10256632912558071889926)) (node (lf 101716906541208) (lf 138546787336220) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 139646433361974) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 1022421579755667488) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805829775) (lf 1035926879402246196) (lf 10805829775) (lf 10805829775)) (node (lf 4228325409) (lf 112160790151244) (lf 4228325409) (lf 4228325409)) (node (lf 1153042465383121056) (lf 8486466156383682871372) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3293463) (lf 120958896332860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3227993) (lf 1153024868229808142) (lf 598033)) (node (lf 11476967565) (lf 125351842578439) (lf 11476967565) (lf 11476967565)) (node (lf 6107537483) (lf 9371873826633658515502) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 8053981274) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 10604306437) (lf 990900780007997466) (lf 5436219409)) (node (lf 837768498751226002) (lf 117653515976732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933395) (lf 1026919678603984948) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 1022407285298987028) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 117658348077061) (lf 1153025970560024632) (lf 5972893717)) (node (lf 105016045559979) (lf 837765198806204462) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048106303450790821912) (lf 8486430117691059191866) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1720444884832141422) (lf 936838890701586468) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2617548835) (lf 8926462006) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 116558836662356) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 954876378753957966) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211559) (lf 140752723689542) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 990873291277369356) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1135019265209892940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 1135032461027147876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 963886874530332756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3457383) (lf 7231952420594004721684) (lf 1006739467)) (node (lf 26941189349391) (lf 1144052852743716988) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 9371972905825460846638) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 139646433427568) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 112155286536197) (lf 990899680899006496) (lf 10134659219)) (node (lf 134702591025301) (lf 112156226453532) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 112156226453558) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 1022431474689376278) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 139648581017726) (lf 1153040265016705092) (lf 50031738707987)) (node (lf 16980091067) (lf 1144013272002838580) (lf 16980091067) (lf 16980091067)) (node (lf 2089167) (lf 1035930175722438714) (lf 2089167) (lf 2089167)) (node (lf 3416479) (lf 1022431476434206768) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 990883186882166796) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1135023663256404052) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 810743598491795502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 116556286525524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887580933094851559428) (lf 3391859) (lf 7010456384819777716246) (lf 9887580933094851559428)) (node (lf 8781505959783715651750) (lf 139648580960284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 9297996781644673400884) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 1022421578413490188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83417800140907063963435012) (lf 8926396444) (lf 8560081975002093977638) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1135023662652096540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 1135024762163740726) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466033208) (lf 124809334964250) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 95666438078510) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 963872585442574394) (lf 140200551866527) (lf 140200551866527)) (node (lf 1712289) (lf 1144016568390189114) (lf 1712289) (lf 1712289)) (node (lf 3260687) (lf 124809335210040) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3244369) (lf 1153002877996924942) (lf 1237127)) (node (lf 3959808043) (lf 8926396506) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 9371783754641110941742) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 117655798153302) (lf 811083) (lf 811083))) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7010555466210603302938) (lf 7600842271574581174406)) (node (lf 1466419) (lf 954862082686615580) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 963869282344288308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 846754801915494414) (lf 2007251) (lf 2007251))) (node (node (lf 711652314142883974) (lf 10604306486) (lf 1044956071641022512) (lf 711652314142883974)) (node (lf 12416516248) (lf 125352379449372) (lf 12416516248) (lf 12416516248)) (node (lf 16577650887) (lf 7600977394952135344186) (lf 16577650887) (lf 16577650887)) (node (lf 141304224719085) (lf 1022435873407041568) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671579279) (lf 98964099989511) (lf 10671579279) (lf 10671579279)) (node (lf 4094042145) (lf 954876381304094798) (lf 4094042145) (lf 4094042145)) (node (lf 811043) (lf 1144026463994593356) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 140750105632828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187975) (lf 3359067) (lf 1153035863346249742) (lf 1187975)) (node (lf 12685025421) (lf 125352379449351) (lf 12685025421) (lf 12685025421)) (node (lf 13758980235) (lf 954858786567913518) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 139646433427546) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 125353386082309) (lf 1044956070164627482) (lf 14026940559)) (node (lf 29140480991253) (lf 8053506076) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 1035926878395613236) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 1022418280415428628) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 10603937797) (lf 990910677626060856) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 95668115554350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 9371873833230728282170) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529086) (lf 1022413883576811558) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 954865384510095418) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 117658348109910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 963883577471844430) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260721) (lf 140752723771472) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 990874390789013516) (lf 1204357)) (node (lf 127005338443943) (lf 1026933971449659397) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167501956) (lf 1135033560538775654) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 9371909876321398472788) (lf 1908841) (lf 1908841))) (node (node (lf 2885902347) (lf 3309929) (lf 1153022669609173012) (lf 2885902347)) (node (lf 34637770743823) (lf 10603642908) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 1144009971320356910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 1022395190134030348) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 116553869918213) (lf 990910676015448096) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1144026463994478620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 113257214492726) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 140752723296278) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776331) (lf 95666437537838) (lf 140752253927494) (lf 102815008776331)) (node (lf 4228341815) (lf 116558836432950) (lf 4228341815) (lf 4228341815)) (node (lf 14430101663) (lf 1144016568389943354) (lf 14430101663) (lf 14430101663)) (node (lf 3178761) (lf 140749300326448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3162439) (lf 7010591487311040937996) (lf 303109)) (node (lf 7046897705) (lf 117656670388310) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 95663551856686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542600) (lf 1144030862041350228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13758472331) (lf 3539315) (lf 990879889018322966) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 918829986595848220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893198023) (lf 9371864822732938641460) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 124809334849548) (lf 958563) (lf 958563))) (node (node (lf 99516071190675) (lf 8926461980) (lf 1153025969352065062) (lf 99516071190675)) (node (lf 66524279136309) (lf 117655261069340) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511405016791359471638) (lf 8053801014) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 140754333941786) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962132) (lf 837768495663366196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139650796044446) (lf 102265185501242) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832836769) (lf 9371873843126332932172) (lf 14832836769) (lf 14832836769)) (node (lf 3227925) (lf 140749837393976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204807) (lf 3391829) (lf 990879888481452046) (lf 204807)) (node (lf 1532075) (lf 8053800967) (lf 1532075) (lf 1532075)) (node (lf 14027399365) (lf 918829989012013102) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 9372081014206750490710) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3539325) (lf 990893083426488346) (lf 2214731791)) (node (lf 3959873587) (lf 98963563118620) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 9371909858729212428340) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 1022435872199081998) (lf 2023603) (lf 2023603))) (node (node (lf 963857191810515078) (lf 112160790339660) (lf 7231970454783723536440) (lf 963857191810515078)) (node (lf 33539064487963) (lf 126451891093532) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076770979996205891734) (lf 8412634134196832010298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224522429) (lf 140752723378208) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095703) (lf 102263507337270) (lf 12819095703) (lf 12819095703)) (node (lf 1441185969645944864) (lf 113260301779022) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1859747) (lf 1035940071998275660) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 138003474792510) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3490139) (lf 5903651739295679725588) (lf 1187973)) (node (lf 15906349221) (lf 1144039658604183652) (lf 15906349221) (lf 15906349221)) (node (lf 44535388872717) (lf 963865985285799982) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 9371981942711529554020) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 10603429893) (lf 7010510433512864399392) (lf 11879587985)) (node (lf 33538661720085) (lf 927843783054671900) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 1144013269855305780) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 1022431474555158548) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 126454441500774) (lf 8560145037491505184828) (lf 10805780629)) (node (lf 4094124085) (lf 1135002774213197870) (lf 4094124085) (lf 4094124085)) (node (lf 1558312547387064346) (lf 8486457139288823463994) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114783983) (lf 1022424878693253158) (lf 17114783983) (lf 17114783983))) (node (node (lf 55528894308389) (lf 102263507779642) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 117658348355670) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 113257214591054) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 140752723837016) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 5903597691702104670220) (lf 155653)) (node (lf 15369281699) (lf 954875280114745420) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904068) (lf 10604118106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 9371972923417646891086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384593) (lf 3391845) (lf 6936696429023057936404) (lf 1384593)) (node (lf 1062946280492531852) (lf 126451891093509) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 112713566560397) (lf 95665028546606) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 1144039658134372452) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 95666571690012) (lf 7010591498306157215776) (lf 1812111379)) (node (lf 101716973740181) (lf 1035930175722176540) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 102260621656118) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1022401787874983958) (lf 16443547861) (lf 16443547861))) (node (node (lf 14564139161) (lf 10604290168) (lf 1153030369009254462) (lf 14564139161)) (node (lf 68723570860061) (lf 927840489888661556) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353237) (lf 8412679170193105797178) (lf 16980353237) (lf 16980353237)) (node (lf 17249059068) (lf 124809335062566) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1335431) (lf 3440961) (lf 6789122472035066576908) (lf 1335431)) (node (lf 1035923583015338118) (lf 1026937269984591877) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 138549069316216) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 8486529211176512684116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3285391) (lf 1153029266679037972) (lf 10403045515)) (node (lf 97318524477583) (lf 117658348077084) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 98962086740020) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1022407284762116108) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 9060433948) (lf 7674593222366639472676) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1135020364117164060) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 116555749425206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 828747000475746330) (lf 16577781975) (lf 16577781975))) (node (node (lf 837756402512576650) (lf 963865986695086126) (lf 140752254074968) (lf 837756402512576650)) (node (lf 8523341871) (lf 10604118070) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 1035930176930496570) (lf 1810641) (lf 1810641)) (node (lf 3326217) (lf 855785090914435128) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3342663) (lf 990900779068473356) (lf 1613957)) (node (lf 11879653541) (lf 117656804786262) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 7600896323561772761134) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1135024762163773526) (lf 909421) (lf 909421))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 140752253534230) (lf 9961448974183116652550)) (node (lf 7583703087) (lf 1026916379263352860) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 9298086853637220974644) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 1022399588314824718) (lf 974899) (lf 974899))) (node (node (lf 7822230218758660702340) (lf 139646432673797) (lf 1153024870511509552) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 126450683035676) (lf 8120639529) (lf 8120639529)) (node (lf 14564384919) (lf 1144039658134208566) (lf 14564384919) (lf 14564384919)) (node (lf 2056379) (lf 1022418281220735008) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282391) (lf 98965106933812) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358193) (lf 954875281792467020) (lf 4228358193) (lf 4228358193)) (node (lf 14564335777) (lf 9298113888429124780108) (lf 14564335777) (lf 14564335777)) (node (lf 3211543) (lf 1022431477239513148) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598021) (lf 3424599) (lf 1153012773601722382) (lf 598021)) (node (lf 12685025451) (lf 1035953267547095140) (lf 12685025451) (lf 12685025451)) (node (lf 15638143177) (lf 927837188266770478) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 126451891093594) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 3473791) (lf 8560145018799807512602) (lf 5435957261)) (node (lf 12148170899) (lf 112155286749212) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1135006070466101300) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1022399588717477908) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 116558836834388) (lf 1153024871048380472) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 139646433427484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 7896134307331279798330) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445872513899808129212) (lf 1022425978070679588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214830097) (lf 117656670355510) (lf 2214830097) (lf 2214830097)) (node (lf 5570617411) (lf 116558836482132) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 9372081008709192351820) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1022435875957178438) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 5903624713299868942348) (lf 155655)) (node (lf 1368103) (lf 1026932874152804428) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1035953269224816740) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1135020364117508174) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3359079) (lf 990888684977258516) (lf 1646761)) (node (lf 1433647) (lf 139646903238768) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8486529190285791756334) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 1135033558257041510) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 9060139036) (lf 990895282852429856) (lf 5570224147)) (node (lf 103916265447573) (lf 1144016568389681180) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 1135009369000722486) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 1022418280549646358) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 138549069316103) (lf 1044956072580546622) (lf 50029725442067)) (node (lf 68723570810909) (lf 98966650617908) (lf 68723570810909) (lf 68723570810909)) (node (lf 1761487) (lf 9298122885732774887482) (lf 1761487) (lf 1761487)) (node (lf 3260675) (lf 846773493613166640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3359043) (lf 1153009474932572172) (lf 1335443)) (node (lf 3825541159) (lf 116557158940756) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 6862999539014284247086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 9371972926716181774420) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3457393) (lf 140752253517844) (lf 13624369291)) (node (lf 105015105872015) (lf 10604118044) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551566) (lf 7600896326860307644468) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 1022418279878557708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190542357) (lf 126450682527751) (lf 8560118002699601379364) (lf 46731190542357)) (node (lf 34638307581975) (lf 1026937269984591900) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 117653784674358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66527500640313) (lf 1022425977399590938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 1026916381478387758) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672815) (lf 918836589168787514) (lf 69823216672815) (lf 69823216672815)) (node (lf 2105561) (lf 1135009369001164858) (lf 2105561) (lf 2105561)) (node (lf 3162383) (lf 1022435875017654328) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3440975) (lf 1044956069225103372) (lf 319495)) (node (lf 15637815465) (lf 1144031961552699399) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 837765195719196718) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 9298185951520720978006) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 990882088310046746) (lf 6420178585566483398790)) (node (lf 11216124826914795094032) (lf 1144009971319816220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 954862084565925940) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 1022408384407977998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 95668115922990) (lf 990906279042613296) (lf 10256777027746147745798)) (node (lf 12416614568) (lf 139646433181724) (lf 12416614568) (lf 12416614568)) (node (lf 14430134471) (lf 138546787582006) (lf 14430134471) (lf 14430134471)) (node (lf 1711436586065756220) (lf 1022424878290599968) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819112095) (lf 98963563118597) (lf 12819112095) (lf 12819112095)) (node (lf 4228259873) (lf 112160790216780) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 9371909871923351961676) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 124809335242812) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335897) (lf 3277145) (lf 1153025967741452302) (lf 335897)) (node (lf 12684976269) (lf 125353386180708) (lf 12684976269) (lf 12684976269)) (node (lf 6107553867) (lf 7896161322331974303790) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 138546787516506) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 102263507337223) (lf 990906277566218266) (lf 9731956877)) (node (lf 1482805) (lf 6040240156) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1026919679140855860) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1022408384810631188) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 117658348462166) (lf 990899682509619256) (lf 3825475609)) (node (lf 105016045559963) (lf 927837191353778222) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495359512) (lf 927843785336537146) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 124809335046180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 138547391594550) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 116558836727892) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 9298113889528636407886) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 1022435876628267088) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1153002877862707212) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1144039660281905252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 8412679184486756958292) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3178857) (lf 7674674278363839266836) (lf 1812045835)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1035923579323858990) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 1144052852273938544) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 112159112134684) (lf 990900780410650656) (lf 10403094675)) (node (lf 103915996881045) (lf 112157702848540) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007239381) (lf 963883575726948406) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523800679) (lf 1022435872735952918) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707979) (lf 139648580960263) (lf 140752253911108) (lf 50031738707979)) (node (lf 16980091061) (lf 102265185058870) (lf 16980091061) (lf 16980091061)) (node (lf 1695903) (lf 102262098313274) (lf 1695903) (lf 1695903)) (node (lf 3514795) (lf 1022435874480783408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3260741) (lf 990888684440387596) (lf 1089541)) (node (lf 7046766629) (lf 1144030862041055237) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 9371756733043346669614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 1135023662652325972) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 990876590483390486) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 810743593928343580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448519) (lf 9371783757939645825076) (lf 14027448519) (lf 14027448519)) (node (lf 111225344864161882050265136) (lf 1022425976460066828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83418980732527781374738436) (lf 7516422151) (lf 1153018272770555942) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 1144030862041055260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 1144031961552699446) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 138003474497562) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537319477269) (lf 1135002772535476270) (lf 33537319477269) (lf 33537319477269)) (node (lf 140200551768223) (lf 102265185321018) (lf 140200551768223) (lf 140200551768223)) (node (lf 2105505) (lf 9372080998813587701818) (lf 2105505) (lf 2105505)) (node (lf 3293455) (lf 1044959920468590648) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1153003977508569102) (lf 1368199)) (node (lf 3959775267) (lf 7516930055) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 7600977388355065577518) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1135024762163953750) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 990888685379911706) (lf 7600842271574514024582)) (node (lf 3691421747) (lf 98962086723612) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 963869283820683316) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 1022425976594284558) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 102265185673274) (lf 140752253747248) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 1135032458745249820) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430036119) (lf 7822338323837052616762) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719069) (lf 124809335013408) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819095707) (lf 1135006070465789957) (lf 12819095707) (lf 12819095707)) (node (lf 3825606689) (lf 963883580558852174) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 8486529206778466173004) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 140752723607612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253511) (lf 3391835) (lf 1153040261392826382) (lf 1253511)) (node (lf 15906349233) (lf 1135032458745249797) (lf 15906349233) (lf 15906349233)) (node (lf 927853687049044106) (lf 9298113871936450363438) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 1144052852273938522) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 126452897726469) (lf 140752253567002) (lf 10805715085)) (node (lf 33538930286629) (lf 138546787041308) (lf 33538930286629) (lf 33538930286629)) (node (lf 102157552558725185994768402) (lf 98964100481076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 846758100450377748) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 10604290138) (lf 1044956072177893432) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 1026916383156109358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 7896161328929044070458) (lf 14564368537) (lf 14564368537)) (node (lf 17249067255) (lf 1022418281623388198) (lf 17249067255) (lf 17249067255))) (node (node (lf 12013854883) (lf 102263507599418) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1026938373388664918) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 963883578008715342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 124809335472216) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 5903651734897633214476) (lf 1335429)) (node (lf 127005338427555) (lf 1026933973664432206) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 1144040759793533030) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1026937269984641108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3342697) (lf 990895282047123476) (lf 9597722763)) (node (lf 34637770711055) (lf 102265185058844) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1144009971320422446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1022398488668962828) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 116553869918215) (lf 1153040262600785952) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 954876376337989660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 113257751363638) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 1022405086678351898) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871821664394) (lf 837765197128482862) (lf 1153049061244076102) (lf 86871821664394)) (node (lf 4228341807) (lf 117658348077110) (lf 4228341807) (lf 4228341807)) (node (lf 17114521759) (lf 8486529196882861523002) (lf 17114521759) (lf 17114521759)) (node (lf 3211529) (lf 140752723509296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3211591) (lf 7231952416195958210572) (lf 565253)) (node (lf 11342766245) (lf 1026938371710943318) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1026916379263418414) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 9372081013107238862932) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13758505101) (lf 3252619) (lf 1153012774138593302) (lf 13758505101)) (node (lf 1450033) (lf 927837185984806940) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 7822347327737772490804) (lf 13893197967) (lf 13893197967)) (node (lf 958547) (lf 138003474382860) (lf 958547) (lf 958547))) (node (node (lf 117108257235091) (lf 8053293063) (lf 6936804530807277813808) (lf 117108257235091)) (node (lf 3825655833) (lf 117655797940252) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419007622332438) (lf 138546787336246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 1022407286104293408) (lf 1007707) (lf 1007707))) (node (node (lf 10478020867438799962124) (lf 918833288956182580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1144019321196232862) (lf 102265185566778) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17248788689) (lf 954875277229064268) (lf 17248788689) (lf 17248788689)) (node (lf 3277077) (lf 855787289937690684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335879) (lf 3424597) (lf 1153009475066789902) (lf 335879)) (node (lf 1400971) (lf 9060679770) (lf 1400971) (lf 1400971)) (node (lf 14564270277) (lf 9371864819434403758126) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1035953265466703962) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3359103) (lf 1153022670011826202) (lf 3288473615)) (node (lf 3959840803) (lf 98964099989532) (lf 3959840803) (lf 3959840803)) (node (lf 14027432137) (lf 1026919677798596660) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 124809334865934) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 113260301500421) (lf 7674692312553558081592) (lf 1253401)) (node (lf 34638576115739) (lf 8053981212) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8486421110491804434490) (lf 1777753) (lf 1777753)) (node (lf 139104664527069) (lf 1022408385884373028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095695) (lf 112159112134710) (lf 12819095695) (lf 12819095695)) (node (lf 1441184869865881632) (lf 113260301844558) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876069) (lf 1035940072535146572) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 1044959920871243838) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3539291) (lf 6936669407425293664276) (lf 1253509)) (node (lf 15906152589) (lf 1144039658134208519) (lf 15906152589) (lf 15906152589)) (node (lf 12249124497688531386436) (lf 963865985822670894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 125352379547748) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 10604290076) (lf 990883188224344096) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 954865381221548060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 963886882651390098) (lf 9372080995515052818484) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852433461) (lf 1022435872601735188) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 10604118021) (lf 1153025970828460092) (lf 12416393365)) (node (lf 4094124061) (lf 1144009973467955246) (lf 4094124061) (lf 4094124061)) (node (lf 1558312547386998810) (lf 954865383100809274) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17114783935) (lf 1022425978204897318) (lf 17114783935) (lf 17114783935))) (node (node (lf 10773132748219717271556) (lf 102263507845178) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55531042086981) (lf 1135024764445753430) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 113257751461966) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 127558584336488) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 7674485122781442850828) (lf 286725)) (node (lf 12148088997) (lf 963882479369502796) (lf 12148088997) (lf 12148088997)) (node (lf 117111747289283) (lf 10604183642) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 113257751642190) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646737) (lf 3424613) (lf 990879888884105236) (lf 1646737)) (node (lf 1062952877965000844) (lf 126451891093511) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 121509793849485) (lf 95665565417518) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 9372081021903331885156) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 98964972404764) (lf 990893083829141536) (lf 3422724115)) (node (lf 103915996995733) (lf 102262098051100) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 1035930175722176566) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 1022405086409916438) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576596) (lf 10604306552) (lf 990906279982137406) (lf 7969822190145161576596)) (node (lf 4094074909) (lf 954862087652933684) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 8486466146488078221370) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1044959919260631078) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3473729) (lf 6936696424625011425292) (lf 1204363)) (node (lf 1384489) (lf 1026937272199315540) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 139648580960376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 1026937270790029396) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3375473) (lf 990906277163565076) (lf 11476787339)) (node (lf 105015240155279) (lf 10603937820) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 98963563135028) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1022408384273760268) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 125353251864604) (lf 7674638258362913259556) (lf 1220629)) (node (lf 34638441930775) (lf 1144027563506122780) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406036) (lf 116556286296118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295513) (lf 1022418280818081818) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18143888236565) (lf 95663551791109) (lf 140753059414120) (lf 18143888236565)) (node (lf 34638576148527) (lf 10604183606) (lf 34638576148527) (lf 34638576148527)) (node (lf 2105565) (lf 9298194943326812946490) (lf 2105565) (lf 2105565)) (node (lf 3195149) (lf 1022425979412856888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3375437) (lf 990906276626694156) (lf 1105927)) (node (lf 12416524453) (lf 117655797940229) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 7822257252446690033710) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1144031961552732246) (lf 893027) (lf 893027))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 6936696432321592819738) (lf 9961593089371192508422)) (node (lf 62125695688721) (lf 95665028186140) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 9371873829932193398836) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1022401787338113038) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 139646432673799) (lf 990896383437815856) (lf 954862087049461892)) (node (lf 8120639513) (lf 7516930076) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 8053981238) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 846764697520144416) (lf 2072701) (lf 2072701))) (node (node (lf 10805829783) (lf 1026919680013271092) (lf 10805829783) (lf 10805829783)) (node (lf 4228358177) (lf 963882481047224396) (lf 4228358177) (lf 4228358177)) (node (lf 17248755873) (lf 9371900864724097204300) (lf 17248755873) (lf 17248755873)) (node (lf 3227927) (lf 972880880249536572) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3178841) (lf 1153018271159943182) (lf 204817)) (node (lf 11879669901) (lf 1035953267681312868) (lf 11879669901) (lf 11879669901)) (node (lf 1663051) (lf 927837188803641390) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1135033558256894042) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3506559) (lf 1153025968546758682) (lf 3288604689)) (node (lf 12550824099) (lf 113254932594716) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1144013269855060020) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1022401787740766228) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 116558836432903) (lf 990896383974686776) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 1144052852273938460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865689) (lf 927843783860142138) (lf 66526426865689) (lf 66526426865689)) (node (lf 9335178535360133824700) (lf 936838889090973732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297054836503805968) (lf 125353251864630) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97322144410151951708749891) (lf 1026937273877037140) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 7896161339924160348238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 124809335324742) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 6789068428839538032652) (lf 548871)) (node (lf 30239724199971) (lf 112159112429644) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377215173) (lf 125354929684580) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 1144027563506466894) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3408231) (lf 6936804515414115024916) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 138547391594616) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301325) (lf 1026916380069101614) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 9372081023002843512934) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422773267) (lf 102263507337244) (lf 1153024869437767712) (lf 3422773267)) (node (lf 101716973625493) (lf 927853678659469340) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1144016568389681206) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 846759199962005526) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397643) (lf 138549069406332) (lf 140752253861950) (lf 32437539397643)) (node (lf 12685107381) (lf 98966650683444) (lf 12685107381) (lf 12685107381)) (node (lf 2089175) (lf 9371909862027747311674) (lf 2089175) (lf 2089175)) (node (lf 3293443) (lf 1022420481317765168) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3178821) (lf 990882087370522636) (lf 1597587)) (node (lf 7046766631) (lf 116557159006292) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 7896017207143898185774) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1035944470044786772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 1153049057888632852) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 10604183580) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920481182758518798) (lf 7896044232040197341236) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129454063665) (lf 846753702403866636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801155093) (lf 126452897726492) (lf 1153022670682914852) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 116555749425180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1026938369496236086) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 1022431474957811738) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 1035923580733145134) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911243935) (lf 927843788423544890) (lf 105015911243935) (lf 105015911243935)) (node (lf 1777825) (lf 1144016568390123578) (lf 1777825) (lf 1777825)) (node (lf 3211535) (lf 972878682836893752) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3457359) (lf 140752253452300) (lf 581639)) (node (lf 15637881001) (lf 125353251864666) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 837765196256067630) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 9371972927815693402198) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 3375485) (lf 7010510430214329516058) (lf 7600770206283894702214)) (node (lf 11879702697) (lf 98959670804508) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 954862085102796852) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 1022413881966198798) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 98966650806324) (lf 1153035865627951152) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 1035953265466703900) (lf 12416614552) (lf 12416614552)) (node (lf 14430134423) (lf 139646433427510) (lf 14430134423) (lf 14430134423)) (node (lf 1711436586065690684) (lf 1022425977802244128) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10671579287) (lf 98964972896308) (lf 10671579287) (lf 10671579287)) (node (lf 4094107697) (lf 1135019266887614540) (lf 4094107697) (lf 4094107697)) (node (lf 843875) (lf 112157702963276) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 1044938474623098940) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598041) (lf 3293529) (lf 1153029266276384782) (lf 598041)) (node (lf 12685025445) (lf 125352379449349) (lf 12685025445) (lf 12685025445)) (node (lf 13893214411) (lf 954858784554647598) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 139646433362010) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 113258757996549) (lf 990910675612794906) (lf 10805715087)) (node (lf 31339638579237) (lf 125351036895260) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151171) (lf 9371972909123995729972) (lf 5839151171) (lf 5839151171)) (node (lf 8121131093) (lf 1022413882368851988) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972959257) (lf 117658348077063) (lf 1153029269094957112) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 954858789118050350) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601361141784) (lf 927843785873408058) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1720444884832141374) (lf 1044959919126413348) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3422855203) (lf 139646903238710) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 1135023664934125652) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 9371900865823608832078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 124809335406672) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 6124994649384040972300) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 954876379626373198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 126454441312358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 8486466160781729382484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885787659) (lf 3211625) (lf 990893083023835156) (lf 2885787659)) (node (lf 26941189316623) (lf 95668115193884) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1035923579860729902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 1144052852273938552) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 112155286536199) (lf 990906277968871456) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 112158239719452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 113255738097718) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 124809334931478) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404224881745549475850) (lf 139648581034110) (lf 1153049061109858372) (lf 10404224881745549475850)) (node (lf 138551150198964) (lf 112160789856310) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089119) (lf 102262635184186) (lf 2089119) (lf 2089119)) (node (lf 3547567) (lf 124809335144496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3293509) (lf 1153018271025725452) (lf 106501)) (node (lf 3825606697) (lf 1144030862511161428) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 837765192095285294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 1144030862041284692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797105876965343236) (lf 3473779) (lf 6125039690877872898070) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 95661135872028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 918833286070501428) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 1022431474018287628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 9060614172) (lf 1153022670817132582) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 117653784674332) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 125351037190198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496542763149099064) (lf 1044959918455324698) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477261) (lf 1144009971790233646) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015844126878) (lf 1026922980225876026) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832836817) (lf 927853679464792140) (lf 14832836817) (lf 14832836817)) (node (lf 3326223) (lf 140749837197368) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3162451) (lf 990876589946519566) (lf 1630343)) (node (lf 3959775243) (lf 8053800965) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 7896125293534955274286) (lf 14564270279) (lf 14564270279)) (node (lf 1007659) (lf 1144031961552912470) (lf 1007659) (lf 1007659))) (node (node (lf 1187857) (lf 3473789) (lf 6936804518712649908250) (lf 1187857)) (node (lf 3959857203) (lf 1026919677798285340) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226405969936) (lf 963869284357554228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023651) (lf 936826794463068174) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 102265185689658) (lf 1153049059767681072) (lf 963853893275631750)) (node (lf 1531963) (lf 1144039658134208540) (lf 1531963) (lf 1531963)) (node (lf 16577650839) (lf 7896125300132025040954) (lf 16577650839) (lf 16577650839)) (node (lf 141304224719037) (lf 138003474546720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014031999119) (lf 1135006071070359604) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010416) (lf 113260301598798) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 1026932873280389196) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 1022431477373730878) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3440987) (lf 140752253468686) (lf 1384583)) (node (lf 15906250893) (lf 1135032459349426276) (lf 15906250893) (lf 15906250893)) (node (lf 1679437) (lf 9371900848231422787630) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1035953266674679908) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 9060614149) (lf 1153049058291286042) (lf 11879456909)) (node (lf 33538930286613) (lf 139646432886812) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430150867) (lf 1144013269855240244) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1022420479438716948) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 10604306522) (lf 140752253812792) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1035923582410866734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 977398781112287384) (lf 954865381624414266) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249067247) (lf 846767996055027750) (lf 17249067247) (lf 17249067247))) (node (node (lf 1351717) (lf 102263641817146) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1035945572643422294) (lf 55531042021443) (lf 55531042021443)) (node (lf 8707908163813707907236) (lf 9298122896727891165262) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162419) (lf 1044959922616074328) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 6936669403027247153164) (lf 1597573)) (node (lf 783718705347707014) (lf 113258624057422) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 47834058006599) (lf 10604183664) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 116555749474388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3359083) (lf 990896381558767636) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 112160789856284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 9372080992216517935150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1022399588180606988) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 116557292929052) (lf 1044956070567280672) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 113255738097692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1135020364117164086) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1022407285701640218) (lf 7986667575) (lf 7986667575))) (node (node (lf 102265185853586) (lf 918829990421299246) (lf 1153040265822011472) (lf 102265185853586)) (node (lf 8523341883) (lf 10603937846) (lf 8523341883) (lf 8523341883)) (node (lf 17114456223) (lf 1026922977138868282) (lf 17114456223) (lf 17114456223)) (node (lf 3227913) (lf 846777891659677752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3227975) (lf 990893082486964236) (lf 1155205)) (node (lf 11879653543) (lf 1026938369496236039) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 95665565122606) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1026938369496268886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 3375481) (lf 1153022669743390742) (lf 918813498284261508)) (node (lf 3288719401) (lf 954858784151683100) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 7896134304032744914996) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 1044959917515800588) (lf 958515) (lf 958515))) (node (node (lf 117110136316053) (lf 9060679708) (lf 7674674293757002055728) (lf 117110136316053)) (node (lf 8120639543) (lf 1135024762163740700) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 139646433181750) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 1022408385615937568) (lf 1007675) (lf 1007675))) (node (node (lf 88521357615255) (lf 927840488345157684) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 1135009371282964538) (lf 139650795946142) (lf 139650795946142)) (node (lf 14832771233) (lf 8412670172889455689804) (lf 14832771233) (lf 14832771233)) (node (lf 3293461) (lf 882808887701962812) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598023) (lf 3473749) (lf 7674584203072756809742) (lf 598023)) (node (lf 12550791339) (lf 138546787336197) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 7822347324439237607470) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 125352379449434) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3383707) (lf 990895282449776666) (lf 5435957263)) (node (lf 92484965266054652776169490) (lf 1135006070465789980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027432081) (lf 1035926877187555380) (lf 14027432081) (lf 14027432081)) (node (lf 2056371) (lf 1044959917650018318) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 113260301951054) (lf 7969840217733447778360) (lf 1677910037)) (node (lf 32439015923739) (lf 138546787516444) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 918836586618650682) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345131228) (lf 1022418281489170468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7010483411371519295630) (lf 113258623778870) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 1135020366399242318) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 112158240014412) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178789) (lf 124809335308356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3318163) (lf 990876590349172756) (lf 1384581)) (node (lf 15906349197) (lf 1144039658738401380) (lf 15906349197) (lf 15906349197)) (node (lf 12249124497688531386380) (lf 9298122879135705120814) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 1135032458745348196) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 10603429895) (lf 990888685782564896) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 963872580610506780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 918836583665713206) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 124809334915092) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 10604290160) (lf 1044956072446328892) (lf 14563877013)) (node (lf 8389107771) (lf 98966650142772) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388194831515674) (lf 954865383637680186) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114718399) (lf 936839988602601510) (lf 17114718399) (lf 17114718399))) (node (node (lf 10773348921001831055364) (lf 1135009369605242938) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 1144031963700510806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1135020364117262414) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 17181728988) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 1152999579327774732) (lf 548869)) (node (lf 15369412773) (lf 112159112249420) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 138549069316186) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 1135020364117442638) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384601) (lf 3457381) (lf 1153009475469443092) (lf 1384601)) (node (lf 1062952877562298508) (lf 1135033558861054054) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121510062301381) (lf 1135002771931217966) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072813) (lf 1135033558256975974) (lf 2072813) (lf 2072813))) (node (node (lf 5570207763) (lf 98965106622492) (lf 8560118000500578123808) (lf 5570207763)) (node (lf 99517816152213) (lf 102262634922012) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 102262098051126) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 1022407285433204758) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269787) (lf 138549069316101) (lf 1153035866567475262) (lf 1269787)) (node (lf 8389107765) (lf 98966650437684) (lf 8389107765) (lf 8389107765)) (node (lf 139103053717709) (lf 963872582355566650) (lf 139103053717709) (lf 139103053717709)) (node (lf 3195139) (lf 140752723427366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3522881) (lf 7674566187574735667212) (lf 1335435)) (node (lf 2751782949) (lf 1026937269984591879) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1144052854421438588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1026937271326900308) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3408241) (lf 1153040261795479572) (lf 13624270987)) (node (lf 131404458762415) (lf 125354929586204) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182758551622) (lf 1135006070465806388) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 1022413881831981068) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465171) (lf 125351036682247) (lf 7010591500505180471332) (lf 29139004465171)) (node (lf 31339772698647) (lf 963886874261880860) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 1135023662652096566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440164409) (lf 846761398985261082) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18143888236557) (lf 95666437832750) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 138549069316150) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810593) (lf 9371981919621785370682) (lf 1810593) (lf 1810593)) (node (lf 3244301) (lf 1022431476971077688) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3457357) (lf 990910674673270796) (lf 122887)) (node (lf 15637749925) (lf 117656670634070) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 837765194242801710) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 8486529212276024311894) (lf 893003) (lf 893003))) (node (node (lf 96217938911371) (lf 3539321) (lf 990879889286758426) (lf 96217938911371)) (node (lf 7583703081) (lf 95665565057052) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 954862083089530932) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 1022405085873045518) (lf 811059) (lf 811059))) (node (node (lf 954862087250813060) (lf 139647037456412) (lf 1153025970023153712) (lf 954862087250813060)) (node (lf 94300641405253634983526424) (lf 8053800988) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441649815) (lf 138546787516470) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 1022420480244023328) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 1026919677798285319) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 112160789971020) (lf 4228325425) (lf 4228325425)) (node (lf 17248690337) (lf 963882476483821644) (lf 17248690337) (lf 17248690337)) (node (lf 3277079) (lf 1022435875286089788) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3211609) (lf 1153022669206519822) (lf 335889)) (node (lf 12684976293) (lf 125353251962980) (lf 12684976293) (lf 12684976293)) (node (lf 5302231115) (lf 9298086850338686091310) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1144040757645852762) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3539327) (lf 990899680496353306) (lf 5436088337)) (node (lf 12550824083) (lf 116553870131228) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 8486529193584326639668) (lf 5704933443) (lf 5704933443)) (node (lf 2007157) (lf 1022405086275698708) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 116558836850772) (lf 8560145035292481929272) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 95668115259438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 8412643141396086767674) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 1022431475628900388) (lf 2089087) (lf 2089087))) (node (node (lf 88521290481808) (lf 8926396470) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 1035944473131794516) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 954876376740692046) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 1044959921408114758) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 6936642381429482881036) (lf 155659)) (node (lf 56628540203047) (lf 112159112495180) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 125354929750116) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 9372081009808703979598) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3424615) (lf 7010591491709087449108) (lf 1138699)) (node (lf 34637904994347) (lf 139646903238776) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323533) (lf 1026916380605972526) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 138546787582064) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 102263641554972) (lf 990896382364074016) (lf 5570256915)) (node (lf 134702591025317) (lf 954875276826345500) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 954875276826345526) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 1022425977131155478) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 139648580960261) (lf 1153030369411907652) (lf 50031738724379)) (node (lf 139100906021045) (lf 1135006072748081204) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761439) (lf 1026922976333479994) (lf 1761439) (lf 1761439)) (node (lf 3326211) (lf 1022425978875985968) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3195205) (lf 7010510422517748121612) (lf 1597603)) (node (lf 3288670245) (lf 116556286296071) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 810743596478529582) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1035944470581657684) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3359091) (lf 6125012669280108625942) (lf 1155085)) (node (lf 7010555477762724118670) (lf 138549069316124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 837768492777685044) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992464) (lf 1022420478901846028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 7516422149) (lf 7674701308757696561188) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 116556286296092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 117655261069366) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164280) (lf 1022435873004388378) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 95666438012974) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551866543) (lf 954865386187817018) (lf 140200551866543) (lf 140200551866543)) (node (lf 2105553) (lf 1135009369001230394) (lf 2105553) (lf 2105553)) (node (lf 3244303) (lf 120958627897400) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3490127) (lf 1153049057351761932) (lf 1171591)) (node (lf 1400875) (lf 7516930053) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 9297996778346138517550) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1035945569556414550) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 990883187821690906) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 837768490630152220) (lf 97318457376912) (lf 97318457376912)) (node (lf 12396576851988690042896) (lf 9371900851529957670964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 1022418280012775438) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238889312262) (lf 10604290102) (lf 1153040263674527792) (lf 10256777044238889312262)) (node (lf 101716906541208) (lf 125351842578460) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 1144052852273938486) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 1022431475360464928) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014032031887) (lf 98964972961844) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107681) (lf 1144026466142371916) (lf 4094107681) (lf 4094107681)) (node (lf 811075) (lf 112158239834188) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 1044959920737026108) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 1153030365788028942) (lf 79791760605869320014184452)) (node (lf 11879620749) (lf 125353252028516) (lf 11879620749) (lf 11879620749)) (node (lf 13758980291) (lf 8412670156396781273134) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 138546787582042) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 8926216199) (lf 1153040262198132762) (lf 11879456911)) (node (lf 33538661834773) (lf 7516635164) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107586627) (lf 1035926877858742324) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 828743701940862996) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 117658348478550) (lf 990906279579484216) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 963865988372807726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 9298086856935755857978) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884832075838) (lf 140752723410980) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11208532131) (lf 139646432886791) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1144030864188883028) (lf 14161633475) (lf 14161633475)) (node (lf 134705543946405) (lf 963883575995449422) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 1044959922079203408) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 7010438364923710062604) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 963883579015348302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 126454441377894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 963886876543598676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3260777) (lf 8560117993903508357140) (lf 1812062219)) (node (lf 34637904994319) (lf 98966650126364) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 95665565597742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 138001326563388) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 113258757996572) (lf 1153035864554209312) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135019264605519900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 1026933971449659446) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1044959918186889238) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368996933625331722) (lf 810743599364210734) (lf 1153040265150922822) (lf 10404368996933625331722)) (node (lf 1564735) (lf 113260301500470) (lf 1564735) (lf 1564735)) (node (lf 17114521807) (lf 1135009369000984634) (lf 17114521807) (lf 17114521807)) (node (lf 3383707) (lf 1044959919931719728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3342661) (lf 6936804511016068513804) (lf 172037)) (node (lf 7046832169) (lf 1144030862041055239) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 954858784151748654) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 1135023662652391508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797112474236461060) (lf 3506547) (lf 7010483406417541988374) (lf 9887797112474236461060)) (node (lf 8781505959783715618958) (lf 837765192095219740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 8412634130898297126964) (lf 14027448463) (lf 14027448463)) (node (lf 974965) (lf 1022435872064864268) (lf 974965) (lf 974965))) (node (node (lf 83418980840616371656237060) (lf 8053293061) (lf 8560136018197622521894) (lf 83418980840616371656237060)) (node (lf 3825655861) (lf 1026938369496236060) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713788950) (lf 7516930102) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1024123) (lf 140752723329050) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 98964972421172) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796044462) (lf 1035930179480633402) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248788697) (lf 9298086866831360507980) (lf 17248788697) (lf 17248788697)) (node (lf 3195157) (lf 140752723574840) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139271) (lf 3375445) (lf 7674566188674247294990) (lf 139271)) (node (lf 1433771) (lf 8926462042) (lf 1433771) (lf 1433771)) (node (lf 15638012103) (lf 918829987535618094) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1144031961552978006) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3506557) (lf 7010591495007622332442) (lf 1140973581)) (node (lf 3557187603) (lf 1035926877187244060) (lf 3557187603) (lf 3557187603)) (node (lf 14027448525) (lf 9298122882434240004148) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 1022431474152505358) (lf 2023635) (lf 2023635))) (node (node (lf 963857191877664902) (lf 112160790323276) (lf 7010609525898806263864) (lf 963857191877664902)) (node (lf 34638710399003) (lf 126451354222620) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 918836584605384762) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 1044959918857977888) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671546511) (lf 1144013270325116980) (lf 10671546511) (lf 10671546511)) (node (lf 1441185969646010400) (lf 1026933975342153806) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859779) (lf 9371972922318135263308) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 124809335259198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3473755) (lf 1153049057485979662) (lf 1646727)) (node (lf 12684927117) (lf 1144039658134208517) (lf 12684927117) (lf 12684927117)) (node (lf 44535388921925) (lf 963865983809404974) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 9298194966416557129828) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 8926461959) (lf 990882088712699936) (lf 14026940557)) (node (lf 31339638464533) (lf 918836583665713180) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 1135006070466347060) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 1022425976996937748) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 125354929872996) (lf 1153049060304551992) (lf 14563877015)) (node (lf 1548349) (lf 95668115734574) (lf 1548349) (lf 1548349)) (node (lf 1558312547387064394) (lf 8412670162993851039802) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249067199) (lf 1022420480646676518) (lf 17249067199) (lf 17249067199))) (node (node (lf 55528894275619) (lf 1026922978548154426) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 117658348290134) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 9371909873022863589454) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227955) (lf 140751984681048) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 990876589812301836) (lf 1138823)) (node (lf 8486285992611741450374) (lf 113258624122958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 138549069316208) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 116556286345300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3457387) (lf 1153025968144105492) (lf 11476770955)) (node (lf 97318524510351) (lf 113260301500444) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 837768490630168628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 1022401787203895308) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 117656804573212) (lf 140752253616160) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 113257214492700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1144027563506122806) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1022408385213284378) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265185853578) (lf 927837189676056622) (lf 140752254009424) (lf 102265185853578)) (node (lf 4228309039) (lf 125354929586230) (lf 4228309039) (lf 4228309039)) (node (lf 139652339712158) (lf 9371972912422530613306) (lf 139652339712158) (lf 139652339712158)) (node (lf 3260681) (lf 1022420481854636088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3260743) (lf 990895281510252556) (lf 1220741)) (node (lf 12416524455) (lf 1035945571099918422) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1144009971319881774) (lf 5436416071) (lf 5436416071)) (node (lf 128108541313192) (lf 117655261102166) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1171471) (lf 3408249) (lf 8560136009401529499670) (lf 1171471)) (node (lf 62125695688745) (lf 963865983540641820) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 927840485325258804) (lf 13893165199) (lf 13893165199)) (node (lf 974947) (lf 140752723214348) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 138547391594524) (lf 990893084902883376) (lf 810731505810817156)) (node (lf 66524279136281) (lf 1144031961552699420) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384967) (lf 1035953265466703926) (lf 14564384967) (lf 14564384967)) (node (lf 2072827) (lf 1022413883174158368) (lf 2072827) (lf 2072827))) (node (node (lf 10805829787) (lf 954862085975212084) (lf 10805829787) (lf 10805829787)) (node (lf 1144019321196232862) (lf 1144016570537721914) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17248788641) (lf 954875278705459276) (lf 17248788641) (lf 17248788641)) (node (lf 3326229) (lf 891816086956720188) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3490133) (lf 1153011674090078222) (lf 139269)) (node (lf 11745452171) (lf 138547391594586) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 7896134300734210031662) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1135032458745249882) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3408255) (lf 8560136011600552755226) (lf 2214731789)) (node (lf 12550840499) (lf 1144013269854748700) (lf 12550840499) (lf 12550840499)) (node (lf 941365585509941392) (lf 98963563429940) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 140752723230734) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 113260301967438) (lf 990895284463042616) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 139646433361948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 9371864826031473524794) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 846766896543399972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 116557158711350) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 1144027565653999694) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 1144026463994773580) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 140752723673156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3514795) (lf 1153006176934510612) (lf 1646725)) (node (lf 846773498378748044) (lf 126452763590758) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12249124496039062568972) (lf 9371909855430677545006) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 1144039658134306916) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 10604306460) (lf 1153018272367902752) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 102260621656092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 954865381221548086) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549845) (lf 1044959918052671508) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 10604118023) (lf 140752253845564) (lf 12416458905)) (node (lf 33539064504349) (lf 837768497341087796) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388194831515674) (lf 9371900854828492554298) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106302) (lf 1022431475763118118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 125354929586266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1144027563506221134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 140753058463843) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p31080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce434c84ab0ee218ec42744b181e212c405380cca5df1cec39c8e72a5db41ac14a9138a5d7410484e81b1221d4ba622a845b07e14b9e0d281b1203d4b960c18348a5c7007c010819a8e9f1cdc3a752e1a352220296fc5cd0d2e1c6c96f520f84a20ea490752df841e1802907c69b11b71cdc46d51b78de219e43a4c7370e9146ae23591aca19346ac1eb50c584a24a3a3a5c7370e95421e12891b684c7098c337502ba10e40ac0d590c8a04b13ac2bc48db8e92483c46d484d915a213280ec811204a06ac8624811834a06c480e474f8e9e204296ec8d90f2a0f5296dc2d505f54b6616983370659473e8e786caa5af089c7c252c7a58e01ba14fc29f054a0dd205bc06f258e02da49fc12f127d4b568e5881e911f223c461884a910f22b444340c5808e0312969c6930bfd1e7645d879d00dd4aa6954806ea56301bc95881faa5a3221446188d2a59f05d404652cd8542087a965c8650f8323243e052c9912221da458c8d111621b2a95ec1e5257a1f123dbc8cb0f6d4b1e95d879aa58b04040a551e98e8247a2904c17702a11e9690487a4a5870cbc470880991862022960c6f91167230c45986ca8ff723443fd4869917621a295fc7d50f5723243d552bd91761f6295dc8cb0f494ae60c092b781f2023207dc0fb01194ad602487c302954ace03781fd25631f7c3cd52af8ada1e7e037879f10d54ab603784d525534aa43ce52ab90d24aa645d8850a54f013c15c4a7d94f229f404652a5a3560f5243cc1830119067e38a84eb0af221e443f881911ca0d8c3278770833b067c012819ca54705840b785368aff46b437986470e8d14ae1b1881b0afd148e29186d10a554a861f683e70a414a7e17382e52491495e3a086a524ad206e40d882910f54a763a0871f0d3e1dfa94dc73d074e49aa90bc73f242d486e90d877e90c7230c431529981fa02328ecc73d031e476294bc82910354a564058891915a224290cc73d074e486246dc8db10221dae39c876b0d860d7a949d1cb11994a4615d82b0a51f1cf41cc9218a51b1d0c3af86d306d9180e2e68602a51703bc066528985760f62943c4230bfd48fe934923ea50b16a429052838c361ac2940c24906a549fe2368494a4fb1174046527b8fb649e63cf806ea4ef091c31f480f90fa203a93ac4eb0a6d1e5e3cb8768a4371b641b648cf8d1a1da244fc89f0cb11e463c888ce90e7131c35a47978e76236c46f87970f222334439921b0c8e1d32917c73b08d219f4917527384ba19ba938c40f092949be36986e30a4921c646e8870a47f1cec2bd85790c9a48fa3b7c7390edd49b634c876ea4d71c5c3b652698e6e236c46f87970f222334439857b0af2191c35d8746a4cf04640ac52658d1a498e38b8768a4c31bfc292525f89ee13e4018525d8d361ce438b83ab0ed5496e39c8747243e496639c87130d261daa92bc3af0efd4956120823b0be5494e2ea85d9043d22763cb889d0cb11e4e3c98878a4a319f4927c739249a1d1c8e0c8cd0f2e21c446d91c0a49b11ac34c87390d6e1aec3b491c90aed492e4688872a49311c42378030a48f1da48e4d1c910e54916016819a87df02ac1f781210061490e1c886870501490690e88e0a47f1b043b4523d8bae1764018523b8e2a1da2423c8ad108d48e62c286850ec548de3589235919e23444535233a3522292918c68923f948be46f879110e6236c3cb88cd0e8e1aec2bb522d8d1a48ae39c876aa453174c37e867f0be5489e46692258f2e236c3b4522384ba0ad2910c5d30d0647f290fd20f11b54876461888e8c07108c30151c5a38a1dc290dc73b0aee1aec3a5521985b20d7a3b4c7390ed1485e2c186ff0eb948562bb847d10e22374422521384a20b0c14e521190e2483e46e88cc8fdf22b43f7479f91461e7a906c3e708650c7e020823b03de082218ac3150da60c7a905c053047a0a8410e520991961f5a903c117022a1b92902c2df06d9480e01f817b0119480630484570aa1182e2ea860b0cdd47fe11e823b050112e625c83eb086147f63a182590cdd47de0c1846323ed47ee35091f988da19ba8f6c25723d915460298550a3ef014c11f808ca3eb044c09f51f3876a1a941dc51f1822605ec09f4551844200bc21a454b8aa2152c37251ef82fe079a8f6c6a3056547ae89086ad222d47a63a183b8a3cf17543a0871f0dc94796089830d027d478e3448280a3c30d44044863e8fbf232c3ef51dd80a647728efc23b00a607bc11051dd8442006c046400180220024000806f084a1e6441cc8c91071476e26d808c8e9f1e5c466874ea3b30d94364857ca3af0964143828106e6027407a80bca3ab1cfc33f86fd0ebd474e230808ca3a347443a788cd0f2e2044457835f0ca61b2a8e8c6450c921b2c1af91cf9166230c40a51cd822205128e5c8dd102147263c888dea38f1ce41d4869b04a21dbc8e2d1b906c5470e3a183910d0e1d7a2f8c5d30be1470639c869908d61da43608576904f239c1ec87958f2a209a8dfc74d0c920d7a8dec2072377174c20785f8a36b0d8435e91b4a373237c409c8d1102546de16a835ea36b0d8c3248748a367117431f51b18e7221c443987970f22233446f87470c861da21a6c74304b20db21a5c34d010e0d2a8d7c6ef06821cc28d6c73b09ca15da8d5c81f2353237446d51a78dfe1d9231dc79311c918e631c808b0c75) (ReplayFast.packedGroup 6 0x1b92268c44d04724aa426853738e164dca9bec8df0f221d1a9bdc6790de21d1a9bcc0a501a54dde12c9204a6d313949b45375830e0dd29b9c6e9236346c42bb86470c9a4dc69138746a6df1bec45953698de615fc8d8857711be4da29b6c82910a14dae8d4857726d319343b45367910e17829b2c41b0a694d6e30c841b0c1d495630786150cb61a8c92a935b04394d8e2ad872c8c6b1e6c4178634a6c3487c3a4535f825e0e2c285874926bb217c46b535b83de17ca9acc3e708614d5e3a49355a5260d829a9c3fb0a0e11ec423885ca6a31d1c466932f90e215da26dc4db26a14c76374870f263a15748d6841b10ea4cbc307535183ce17229a7c6eb09d61574995534d8b0a4bf29a5c69f0e3e1154231860ea69321d42bb53478d3e1c7c30b860f048219029a2c679249d4d0e27a8520a683090410e533f860604fa99ed24b0aed4cee1c58748a6730ff440e806ea66f157429a53358cfe1bf43ae53338dd61782998c8b70e5a21fe43f88bca65f21f430c872ca65b097415c53038cfe4c0a995c3fb26254ca605180caa64f1e4445f53258dd618743975323849a18fa990c73110fa21d298fc5830a494c76275855d235a14d44318874a63705ec09f531984ba0db298bd30d0af54c56903813ea3af19ec8eb5313a3c22342988c207062d4c3e46f924b11a14c369088748a617103c290457fa4961e442bf53098f0e1eb2983c14d260b1f043c753038dfa17c2980c581081e13d42b792ff8e061482938c4d708da1a042c09270a5fb1a143ae52fb8146033297cc67d0e8d4bde3408703081e17c297ac67f242d4b4e37492cd8cfa486c962d2110e8d4a1e07880d0a4d71a142c3875ca43713ac90ac4690aed47962358576a3c3141c42d8874a3b311a42bd51d787f617828dfc24b0c7d212e42588630a6946d607780d0a10f0f9c21a50258f0a1e3a46ec55d0e59234623491ac816f00d405b452b8e7a14aa465c73b242923263a191d691871cdc8e848c18e6e46fa45dc46923b1067e39e819e8aff1cdc2bf48b98e6e46d245bc719250d22d63a0921a915f09248f046938b9a1a4a14fc743053d20460d98810915b1cf484348ab80924b12451c5cd25a5228602992cc913f1ce4812489b82ea0d2244bc73924d5222e0bd91e486c71cf41b145e18b961782098c037026117fe2e685fe83fb00e40fe41ff807207fa0fdc03903f50ffe01d83fe87fb00ec1fe44018076100205ac035016902c601a80b0816700d4059414d809205320a5c0490295053e024814e829301240a44135806e04d2061c0470185084e0258212842b012c10a42118096084209bc037026d100e01d8402840300e410042178096085a099c0370265109e0268426885301342144425809a1092215c04d08551db639c876c8c031734300485991a22162441c8d111051e8e46e87a287cb23741f2487f91ba222a430c8dd10c1201646e88048f17228c3c54833914620ca3f5c8a30fd51f8645187e08f53228c3d4483f9146225a3f8c8a30fe11ec645187b0907b228c41f47a191761e823c4c8bb0f1120c645d88308f8b22ec3e247b991761ee2414c8bb1079200e41488028fa720a43e9485f90fe217a424c87f10911f4643f87d0913322b444f4885915a22aa43ec8c311811ff646187fc90b7230c42d48379186221240ec81d106d21be40e889a90ab20744374853903a214a421c81d108520be43e88988fe721f43f947ed90fa1fb23f1c87d0fc51e1e46587869057232c41744f3919213ca16ec8c905b91e1646487848fcf23243f346cb91721b2a3fbc8b70d951fd645a86ca8f4722bc365465991421962279c85509e50f9641583e485bb1fd416e47a18fee0b72037c7a300dd1e6e3d0806e8f331e6c037478f8f3201ba00ac78f00291e2e3c580148f1b1e3400a47898f1200523c3c78700294bce1fd867b0dee11fc057828703ea17928e2c3a90d361ce40c78251238949b639c926c86bf1cf41af43678e7a0d9a1b0c73d06c10d9639e83648e8f1cdc3a3474d8e6e1d322bdc73b0af515de39d85768af31cec2bc457d8e7615f22f1c5cb0bc517962e585e4a5d3175c974520980a24822945c04f2515469e39f91a6a4ab174c92a520d80aa4832921c2592485499e0289266a4731cfc91c52f18d3248ea902c743240912e602a84b8a3e300fc8f85201848248028fac03f23e90876029821c843f014c10f422180a60882111c053044510d602a84348873015421c443380aa10ca218c055086110de02a84368eff1d043bf43758e860dd23b0c73f0ec102f601e80bc87e3175c1f84145807e05120a0c03f028104fe01f813e819f013c06740d3809e034a30bc5d50c2d473601f91cc82a701440a9415580a205520acc05102b1055e028815681a3013c06840cb809e032a066c04f0199050e01f814282a301440a84147807e051a2f9c5d30be517de2e985f68c2b175430a46138baa184a308c5d50c21183e2ea860e8413010410444138086104a208c0430821105e0218416882b010c20a4419808610621b6c74306d90dbe3a1836e86e31d0c1b843738e860dca2fac5d30be917e62e985f88ecb1cfc3b247638e7e1d8a3afc73f0ebd1d7639f875c8963013c25852ef8e6e4bba929c05324a51e163c28014a21b029c337484fa2aa453c39591408ee344348b183d322851a4e34986008c77)) (q (ReplayFast.packedGroup 6 0x530c8e1876506ee0e4c559834105aa0bec39781f50c523e628e1c7ff0f022b2c563870b158a1a341ce922b11be492c47187392986160c2c28abd1572139433b857d1ffe533c44c83790b962acc96f8ac29fff194c1ae88b08fff1ffc5624f998be62b0a3ffcac7269a2ae4a6186770ffe47543b08ac30b0618a455e8ac107f6139423485e1265e22023ffc687269a2ae45639217157a2b0439d84e508d253647ff8629158617c42f994df07e607d41bb867729860e4c8e1826d15662adc1a082d505f61ffc3fc88470f4611ec3568f989fff53645609217157a139439d8ac729863ffc1c991c315662adc1a082d529ae537e387870b157e53762c68aca8feb22643fa54d9a69a2ae45608469242e2af427294d910ee15daa6cc619269a2ae433b8ac729862214a6c839323862acc55b83410d5e131c55d859115961c2c1ce872f29b7506491554d98d1a2b2c34794d0a9af22c445f872ea9ab50fc169939aa9a7221c43b484990922222a66c2d30f45531e1698ab4a987531ca618ac90cfe5332a68c5911575533e346839d288d53363738ac70dde1bb45598abd0b065312a65c42325e2238c42684a6a99347943c988d70e99531e56186eb158d53161c98764a5ab4b541ea54c38dd22b1aa60c61925ed52fe3c09216a97b1a34a5dc70b0ed152e60ba824d06a1526e346870b0c52526c915527f89ae49fa8dec689237952dea5288e2a96b19d49c954b3840e1a0c14048a79106229aa1ed43d11c152c631485e3295f52ac39754ad8c521782a55c883117d4d9e9b388c4a7b3221c9ec54a9a35248aaa53c619294b221435843818dea0e043a45233a4661da2a51c40f0a5152861be874ca93f1a0c96f549d874e30daa4dd2330d5d52663798746823b047408d86e4a92f026c07580bd2896032c24fc46d0d4e51c2158c6a30561125ea42878e8927127c32f8496890b124c242866ea92b0b941308372a92705e40a054918fc620d2a47c5fd0425523634185f2a917039ca44c7d903c9521e0ba823f069d47e620a84110d0247e2a42c7c10291520e01a80e30f1d12262f384890825520606f8035009204043cc87b728f951fe330866d093551f60d88132a8f7040c0d281328f97210c3e55479810202f2a3bc12505ee1414293831b19911fce3cd87f3059518ae1d1839b073e3432311c04b007207a431182130fce1f743c7862b03f9518ea3187dca7cf021c9f354758d9a1b5c29254738cb6199424d54718d124f2a959c81f07ad188e01c86230c364acaa37c119241148de33a9236a8db110c3ce546b81160b3aa34c67528cf1bd41c38748a8cb197c3368280891f1a1c380876489031204247866e8a2f08c401c804902c249e2286c50d0a2e1b92a31c7e70425047e08f86e4a8c3040409941f183e20822183c307027d517e11d821ca8bb17b4320545b8262003c05854598a8e0552a2bc1130281515608181ab0265514e04e80bca8a302a40cd544f8fc61ef2a26c32703d20852a01c091018a02cc95d87ac8f9b04c4a01814a8f8b14540a041978212065c0a587c50f9917a62f485170829512e04d80eb01991dae8d491cb0ed55126410881f102646a43b554478e7a511444c881711c61daaa22c6bf0d8e510e9159441a3720d7a91bd2370e8d50fe169833705f549f6021927c802749e403787c7108605340098424a87b21f4397543b8dee1be43758ccca8730dec56f543799f20e145b154358c8648aaa19c7110e1e34c2a18c7a31179230e16c88c2a85f1b0c1af542d82f60c2c1a9542b812e0312a14c44b1fdd509e0bd831ca84b1f8c3cd541b8106506aa11c08301020d4aa10c4eb09c63882a0fc17506a15076a0e8cf90df638e2a0ec6ed0dde333a9afc6f526bd506e0408350a10f1144843541990fa2382a0bc1e903f5505612c94112385504e0be8146a8231b4c1b9540fa43e1d32a06c2e706e5502e1c4838715b1502690f874aa80f05cc0ab540581da0342a01c7b70f85500604e819aa7ff20143fc53fd8146066a9fdc69b24554fe63fe82fca7ef1c041c782df0ebe19841b953f58df64fce19b82d327bf04bc17e4dcda7be37329f8c23324f14fbe1d7825d24ae1b641ba53ed8dd21d2a9f5c36f06e21b64333877ea78f19ec9e347a98f521eea9f4c2d506f20d829f3c081059d4f9612e837489f70fb427d53e388d211fa9f0c12f0a1522d61d788b4a7bf19f43a653dd87124f429edc11902a54f660fa85e2885f1a84391842f0c1d4f5e2318640a7ab195c1b353d3870222b29e8c6f30e954f3e380875ea79b19243a453cb84ae19ba9e4c4e50af14f1e1fd85e4a78b081c18e53c3867a1cc2988c70526214f063a3921f0ed94efe34087050be14ef604d8030a7770e0c9dcc18f033d4ede3748746a6771bd499d45378aba14da9dac55d0a0d4ece33e930ca76305c40a852df840e17ca94ac71b041e4b7c94a832ca75f49a43b651bd8e0646f29d6c38b27571bd43a553a990fa1cc29d3c6e90de638c29d2c7a311994e8e908921aa74319b4142539f85b20d829cec17702ad4e6e40186ca916b1a9412e88b4a7330214209539782fe0d429cac4050a414e4e1c4874ca7230dac0ce427984f219ba9c7c17302a14cde2719336a71b081c9c5c6830bf14e263238746a70f0e3c3b2538585aa0d929c1c6a70cdd4e0643e8814a6ff138c28352a985be) (ReplayFast.packedGroup 6 0x175456c8ad70c362b52835c8df1dc3204c1b04edf9d7206c477e4a3d9f660f4c7cb4a2f9ea6289e7d883d31f2927467a98eb90362069c77e93311e61271e122820891ef05941169480907f1be42ef82fa85af3d647db83d31f35049e09382d705f90d2612683488f3f044c04e923c8c1b1454a09460990f64a5c1b0456988d615ea286c18f27d113ee37e876483e71a34385922a82371c14a4f400b8092002c829405d8f3e159a02dd36d099d002e76f8ee10096418c026906f03e6183408d811d0016155c839400b8a1a176c005804b20c6521c8338edf1dc2013483781f30c1a046c08e860920ee17ec02e805b0e5618dc41f886b09f615a40aa450d8016012c831948720ce3b7c770804d20de07cc306811b023a182483b831f20be1434839872b13a24ea42f7c2f70aa304fc828450d8096418c76f8ee1009a41bc0f9860d023604742ab411b809a41bc025906303e6182483b860d0016046c7708edf0da61c0ca43831f20ce417c2f790730a1a146c83688f720a1090634185f083e7012c831804d20de3b8476f8241044200ac0f989c70a9e15440aa49c7809a41bc025906304820884015855720e6477c82f800b02361c0ca4390670bde41dc22b863c8bdf1c0c2f7872b20da274428f82f720a1155e0bb94588483012c83191df20be0134837808b010e09048398547086a00b40aa42418096418c11f9067048241dc043800b0e56274417b9051085b044409f400b809a41bc2a9804b20c60134837800b085a05d40bb855120ce41cc304872b20ed002e08d82eb09fa002c02c842d027a15a482888670f6e04d2216c42d02361c1c0259063009a41bc7708edf0aad15a608d84fd00b201740bb856d20e513ee08d84fd009a41bc02c805d0a5a151c2b49072885b10b4026906f08aa1144044811b0e0e149c27a84f902a910b6044811b0e0e01348378ee11dbe04442169067060613ea216c11b009a41bc22a808b01120214383842c8bdf1cac2ef8a70861f0f9c20a411b809a41bc2a9804b20c60134837920120ee271c839811b0112022c228815520da04448288505145e1cac1a890668237271c839804d20de012c831920120ee046c0aa815902e205d482890670e5628bc282906d0b264d6208dc11b005a044482885ef0e0a10548368505145e289c39585df20ce0c3c82f45ef8236012c831948720ce1cac51789d10a0a0bdc836905f0bde10524e3c04d20de05dc22a857491ef0bdc2ef89c68237012c831804d20de3b8476f811b02ee151c22a855782aa00b408e860d086910b60259063009a41bc7708edf085a088401581f309f7153c0aa442da0e6012c831804d20de01447708edf0c12183483b811d0e56055447b842d0119046e27d905b02e641cc0259063009a41bc0288ee11dbe046c304860d20ee04740aa8151085a070c8358557272e419c1e3872b20ca23dc95b411b8096418c026906f1dc23b7c51e802d0056046c110854f011610d251ec1730096418c026906f1dc23b7c0aa81510a9e070c0f9906b0442155e11e823f20ca0f1c83344fb8096418c026906f1dc23b7ca0f854f147a183408e84fb0dc9153e2a785570dc9507e0259063298607cca63941f20cd531e1e983c920ca482c83554c3847a08fc83283d320cd28f6839804b20c60134837908720da477c900905f0bee41dc2ef8a27147a157453845518112021c2a854ad847e08829d9c11102e205529d4c17102ea414417b9066a4d71bfc93553418c2e4d0430753718bf2091c2f853518d120a1a998c17d23e9489637594aca4370e8444b833d275223828fdc36d06ee1d2a8ddc71724552b1691288bc8ea31d445624acb917a1cc2564c57d0f2623949784ac7a766486a560d3610ed12afe2758ab4916f173445b4ab58e8e48448f24751a9862b045638abf09d61d44564867526a22ad45658ac108d65342563cab529b9188e119862295871a3c2e6862126612af646a88850d5d2ad63a88ac90cea1a343a88ac929862ad438b9370957318a43964ab78b0e469a559c5d523f51ffe94b88e724551d6e38191ba8ea71cb443f85fe8ea3530c3ff86fd0dfe1c045618abd15662b1ca6b875b0f021d4c3a88acb158a1c2c34683410c5219cc39788c5110e22142f085e30d621abc1f983fb03ea0aec2628ab928ca12523add4d729ca538c55b87ff0dfa2b0c37f8abd29ae48e455c83fb0cf62b1ca6f85cb0e022acc36994c30eb62b0439d84e529ce179444094c70f45539e48081f5119153963438762a9c71ffc3808ab305aa1cf437e8ac30dfe2af4a6b923915720fec33d8ac729be172ca618ac109ca1e8c44085e10c522b12a6bc7ff158e0ddc37e8ac30e022acc37f8abd29ae0e4455b54d7a9be530ca6b8ac4a9c348aca6cc64f06bd535e16a873d0682172c31486730e5e231445f88870ff622c42f0850305f953163fe887d11660bf428087308fff1ffc560532f8e5e4b6e43e88a895770d0496d47ff8ffe2aec55b92df8d0e0e448e1c5a50ec92aee3438aba9f3318a43584abb8ffe1e045658ac70e162b14346839d2456237c92588e110fa238c442873929862aec30c872f06822acc7cc83930eca160c2c28abd1572139433b857d0d623ffc1e6944511313e662348ab90b0a531255dcf9908d62aec2c98a949f331ffc3c08acb158e1c2c562868d073a48ac470887d0ffa))) (q (q (ReplayFast.packedGroup 6 0x572e38788b2ab9351c42418282ab8f0e6c96a954aab8b4a5c46c874aab87472c1af53cf87264f3aae0c6470af556fe1ce818f0ffe0d8aadec81b06c956ee8e4922aab73190c324944290f3092443c46138d46184aadbc8b1100e0cb2ad5c44b01d21e3aa48c7030bed100e22485df017a11d420194912b5556d63428764ab3b0de4ace55b388a612cc21b55b18a6604240a646158e461852009c04d0a66004ca9780030f8e0532ad7c1d7250d56b602481630f3956ae11685df03d207f2ad4c0f1096e4bee0e892faab4f1a9c26145ed8bda0822ad2c16f0e5615b2ad1c03b10621e7400683fcab4303dc2469452ab3f4d1c31c51d38496474a054c0ab015219baa2fc1ef28bd567616a954b29d60bf207dc17301f54aa63a192a8ab37119c23d5599a46a1ad2acbc2c30d6156562298432856f05e40f342af856e199c15755938b2a16342c88bd289f719fc27d5591a40a1c04ac7c6610ec956363448494ab17221c2f255898bae174c20a55878e3215745614ac18dd22b02a30c15d28c1203e93c886b0ad504861a3880f0291047e090811eab070244ac155858c721d6e340875aab07035c059426984d219baac0c0870106079aabfc1e90421120624080bcaafb1154046557b812e5542a8ac1a7006a039c0af80490f324aeca8a5489a8da52223d2c7a5016555e63eb81e4a8b3075ca2c557788a612d42185575908601baab9d2790fb60792a88c0f72a2155c625b80f101990d260d281e48513060c1a4427f84fe1984144556f8f9610a2ab6c4292a9a1002ab5c241041155a60799567892202f2ab2c18308c615d2ab1c0f30179558629681c502ad557e1f384510821557604980b2aab710fc21252bd82be4af40a5480f901e1f229edc1bd27b5556622a843081d7026c07580bc932b04440aa4991932a264404647c582261f12a36c04d28d9555e00c80210119555600b801f0119516e903814086234aeca2d414382860c0c18886e4a8f70594a3d51f1861647c204fc09f014219baaa9c29b0185554625280c4aa3300dca8c532987ba17f421341cf839e4ca2aa7c5830ec31bfc3b0554d905620eaaa5c379073622b2aa4c3b30439551e3748748aa8b1c5c1d08337254a48aa247c393091d550e0e693daaa8314cc0a5553f82060bdc098545d88ba5172a9ec5eb063d54ee0f4804b256154e60178208a7e300e40b18049089e4fc23e2c17d0f8954de25f8430aa6b089c0f481feaa6712fc97d5531810202142ba552f907a49e40038424aa5b114425f9358a3a703f48e95009812e030a408c811201206a4807552b8e021bf41044f299e5206d40d48e9eaa530a0414380f50179549e2998f169137092444d5525814648f2a91cbbf07322ea27cfc39d07422e4a774cee91eba3e7c17c8ef0aa43036476b551f9dce05a47a854258c42388a674c15d02020522673c5d30baa339c675862119d14b5ea1292d71ed9547617c9416aa3705b40b28efaaa3349e4099c7bb02653ca679481a71d5d545e020803d050d545606f94ed812602c27c6cf8d1f3e0f447c44f8d879e0f4c7c64ef582e204440a04cf1a9da33c2774d5151dea0bcc774551585ea0bdc7b055139e863d1c1e68f3eaa23123405e54278696509c1a85425846608b47ad4201a84a0802a87c1e925615436a8681b303523b92a86cef5034a3ca2a85c0df01ce3ad2a2dc7b728b5542628e8491082d384e7098e16a9ff06cca7f5507803e01c405e550595ae3cd2a81c30d138d54061248350a3ff47fc11054ff836a3a6a16bc6870d9e0b5ca7ed1c30ebd3dc67b88f9704523e127b8c237045a3dc229fc4550a7d3b8e77b85331dc553e656b9000a9ef0a5476e54ef811253baa7ac6ad1f29526e339949a95af174c2ea8ad6a9e3057c0b28f13085a3bea16bc39306960b5aa77c08b06a50b5e16b86cf0d0e53bc2d3875ca9df16cc16b54e382f2051a717ce270c3638baa63c14b26db4b2c2b342d785ae53c47db4e158226051256bd36d298e2746310862916990b5ea7789d11c2a0e4c16b875915ae538c76f42d79e020b5c56b827103623afaa76c61b19e52746a778393085a385411c816b29ea1d6456b94f729da0f4c0f194f913a253f401a8f151e623fcc0248113089e051403784fd10aa15b2a7ed4f9085a3adc74e8e9f1d4e113c089826d028a3a8c27e851729f721ac2b654f984e253e479054eda9da1caca7c85ab1e5d53e68fa80730f3d53de0d394e31d712b5e56b936ca9eb0e4c3678687269a485c0a381450102009408980bd1e6e3afca79c1a729e510b60b8842ca9e7037c04980b10f4b1e940f254efa9de3d62a78c7591f6153be3ac8f52938f174c2ec89c6a9db077c4e894d69c2b530c70a54eba3961fe2a74c02501793d2e2ef8f4a95af0d0456b54e782be052aa71c271145d537e02680491e1d38567fd87592001384e2e985d51c2a187470954dd8daa1b7c2ea85d70ab212cc21954d79fe61cac7d854d1a0023fe43958fb6a98f174c2ea8b5796ae18745a754c38ba6175431c549f86ca195c2be5487848e0a0aa40cfdf0a0a3fe2a2cc4b7289514462e985d70a22105229fc5d50bae14fc21a541f90260d7a482c905120e0232481c90112060232243c48708b2104a9d4c3271e094e5e67083371a711e7e01f879ea6db174c2ea8b5996a22d6c30d8b58a56f05ec0a34ad78ba6) (ReplayFast.packedGroup 6 0x9641c88687091e1d9436982cd86e63a4467a834109fa2d7c70a8385025e0a861a5908c840b221c42392f281570b5c343839104b21d0c05582df26ee1c041b995b5030e58a40fa8207040a50dc16693211cf2044c08f83190e120cd41a8808128a60a1415382a123fa375c2328673296239c46f084e50afa0fecb1154b18ce652c273cc2d70d0e066cafd809d054e0a12166c25905be0dccb14820509fa0b34a2b8e78a86f1bb437b8e82863f11a42be42cd81024f9ca2982848157589c8e185a509fa38541c888010696507416b868704b213ec3b2960d0da619cc1b683ad22be50dc314831f05760b3415391fd015658b4a94846d2c5e1a3c35888a910fa57a4654838515e958be5928385198958b6a4a952a863f0e4412c86870eca1b4c1b683ad09f60b5c3a19243050a0c7ca4b91ed0c7245ca8e1c39104b21a1c1b986d3238558ae04f80bcac4f16941c882590d0e1d94369836d2c4e0ef2b14d529013a0a1ab13c39104b21a1c3b286d306e6074c1b656258ce618a4b129224ac1b3a0c6768b5506820e14b065625914e1ac2b11d4d30bc958861f4866eac3f196c3328494ac3b0fa420b4e7986a20c626ebce831cc2375c6a186ed09ca11a4388833d0afa21d443e91db0e62186473c855d0c221c8c726527f8d0a49fab0ac6f70ce618a427283fb08d258542f0561b867a57a41ea8795118d5856a69857cac1b04bc846558fab1e0dcab02c6910d6150c645f87fb05f949160149244a6430eb4902529f810a02240f35281868239c2883c70f0aba1cc22f9c61903ea17ca845d0fd211606948694e8da1b244140d290949003586467c83371a99066674681990f024c820ccce8d2c0a0e5c12c937706da0dc437082e7250206646138c210d0e0d2c6129619220e066c35180ab23f906661cb825906e20db49bb8199253e3a1467d8d4f16ca0e144005281872e09641b8836d26ee58440cc9281253f1b4c34395b52a5207c40418243017a0a12940cc9d073e353a883c6391cf2441c2df91729cf318a473c5171811615d2746c3912c192ace9f39280900304bc12c86f70b962a4c54883970e860e7c19b82d3193a0bf43fc880125de39cc438885f09ca142c3d183fb0e36378c7468689156617543518e0f246211ac94f93750af9054e0bb8152a2d703e40f34e798c4239e27d6d171212a14148b54fa989fa5084387855d0e623eb47d49430ac0b5854b025107a2c20f14883561986820cf4654561789ca15f21f8d3410cca0fc2b0ac3912c27169427d42e585ca575c1ba52a780a64a9ab08cb7b073e2ea2b02d60d264358141cb8c2704b20dc461185910b1a4c82b06c7832c0a0e34611834b2c19583e5d3839f16f158362d285ab0b1a2e9c19e8bfb0aba45c2b05c70d0d161884300887f0e5d4c86a1986ed030e2e9c19e8bdd17f6301c235855d09d64c842be56098e7613944584ca78682329a8d9c5f3236617e2b03c68304da17cc2fc845d237d58162ca8782ac070d4418d55878dda561a70bc70b0e2a385a45dc25d075a0dd232cc4690cb2226494b88771175580691d84eb2bff4cf446f55fd8dd657a49c0939eab6b1614ada53d98c521bac33994b703e60aec47193d9050157ee39f86870cde202e055819a853b0cb414e87ef1015481612e9204abf30b0ca5b55f78222054aafac6f12be64b6caf455f38c52532aaf8c7172352472c915864f251d57be327922aabdb1c2c38b8d24abd719e437885e2abd318a48ed433b91ce1e54470880906760f5c0af832eab9b1c2c3748821103e1e448d494350e91532e34894caa3b71c44ae64315808201f401f807b06a20c5226ec4dd23b55256aeb9494abcf18a4af2d43d03e5578e37586f11c6d52de346867303e618a4a5b55e1866e0e648ab55df86fa09448db9293251d57761be8749119a472c1ce8717251e193c9b055c3919a193cae155db88ae10c2941c2c32505576637c86292b7d575e013802b03354c5e2349316902f1ce434d82510752226440b887706ce5756364857ca65f4cbc358528d8d0e096494655cf875656fc9e9d41903e54d869b0922a87030e0494993d2a84b18a4a1255bf86721c44397559786f656fa9bec67526f954be33a95ce80271104009412182c204820a1c17b0285548e026952ea4371c2c90d4f9f9f3e548a561c7191585232e23488ca8fff1c5c3ff537f8de64dfaa65c6752b2d4af608492bc95831c2c560434982be0d229d8c11127613ffe34c94ca8cab19547ff54458c965112989c4e526254cae37b932aaba31a7cae851bb8d1a46eaad8c1632b61569622795a481f7014407d553f82ce54faabdc0dd2af502d607080b4aaa30374aa8532988924ca2aa0c1632a815476113951ca9e305b4a7855af82be53caa3ec16528f9500e06b9402a91f08b4a4753258e1a4c921f2c5cf07c9564625b95ae8bdb091c2f6448988c21222a99c38f2b215176123945ca82f089ca0b52258ce64892a0ac1d12a6522de34a88b68bd311742f4471387225052349c7130d2522ae0ae88aa91471c4c45148a1847a2282445c03f1115574e0bc94568017011c005430f88a20c3a288c45b0a214e36382938c956f1a1455b535988a24d62906c45124191ffe1d387ff2431574638f9340ab8f0de416195c6a5bb0e1c16192dd28d14df69be91baab9f4d848dd55cd867a1cba55dc6ef1575)) (q (ReplayFast.packedGroup 6 0xcf41a083351871180634586210e1a180261ccc3911aa59b261cc88518724ddc6514c39875e30e465195f305be0e349888d34acdb19d4aa3838915d559ae34185f4a93353ac05586750b2a1634a4c88d310fa441c5f85665a57e07923d2c09301be069c3d254d9a20e5362a75d4eb01561bcc33a8747119a21c427296650eee16942d985ab0aee1934b3492370e5646241e49118acd30f1c1e9910eaccb59940555667806e00ec28556658de619d43a388cd10e2234c43e91070b2216348d58d12ac8f1884386872ea9d702ac37986750e8e234c43e833d220e1bcc33a8747119a21c48d59592a9b316442c691ab1ac539f60c7837b29b104b634786b0815739f409680ab1b6213f4b23941d19f22d8c097966329d506e61e481b8a9d733e41bc82d51002353417e94eb2ca9598e0c78e70acb3131cacd54d9acaa353aa4fc71d116504b673e80ab025a36b45af949f29b233d2b2bc18f2cb1527e1bd86ed06820b5409782fd0ff221c48e58e6d09ca063ca4f54d9a9b2595cb30c585091d597e0d283d6acbb19342be565b879243f2b2cc39b04a20d8ab2bc0ab1cfa04b46d68ddf16be39b41bd818f22b621ec94b96551a9156f61a095bcacab0e649cf56538f161f1a424c84927c559461bd839b04a2593e0c7915b2c9b206c1b154d99cfa1e0aa0fc871063120961ea882510421924a0f48dd8dda2372412c3d5104a2084442881329b21ac2a18c12f2862441ab22d24b102658862be961b8cae0d8a883c6ed220d4ed627193b4ac331a3c42c513ba2761fe2afdc65706c956f616a93dea94f0fec9124abb86f22aea8adc18f063144ee43891cb293d237638788dca253039c95e48a7823e068242cc4c70d5d1fd634786290ce60fec2639225114e1aba354d5bd063119569cf9621102a0ede2be8651116504b673e878309fa2164b239619069604b46548379076e1d6457a812f1a7a063c86c8e1521290ede654834b09fa2bd4097908d1c2a43540c78d3c825b591c1a58e7d2c3221643c186ed05b20e641db83770eb24b5409686552bf6591409783d7030e0bf40ef81e10ff2200c1738805118e09dc89481e3294d1956376961906960e64388812d19ca0b6439e84e5031e4e7c7d791ce825b2b7c32a8815251e04b42728b4a876f1c4442c839905b2591c1a58e7d2c321e0c34386ed01560edc12b961b0b0a16ec354837b1f3a456c3fa82bb07aa2084afd960919c91fd67ce871105b21bb4140913b03ea1ab48ed88bf0ff6582455d8ce48d531c441cc82d90e7a1bb456f8b4b16320de4afd84e508d219dc7ce915b07aa04b435487f4ac370e6434386ed09f659340fa82810576593c1bd961b07aa57ec676564f87322b7c5aa83792c35593638886ed296233b41bc915e876f0e641a59619076e455ca1cc3792871591e73e87830b4a123ab18c2072c6200a4a944fa9831e302242cce7d0f0602ac686833d2c8e2164659834b05a63ea2b25c61923b559262728d989f531bb42d5858f1f52363242cc6ed0e020e4cada8d5f1616366433b962d09ca11a46cf938d02360fcc30c91db118a22fc423924b10b211fc18c81ab0a15591e0558bbf1cfb165473e55e186f25782948c20b25220f5296ac25105864b541af56438c32046aa6ac69f0e3e1842868c55d0a1139f605590d10f02308c3c08bbd183e39f45c782d506f22e9c1cc8655102a0d7c09684e5180d19561cc83792bf60f5416495c705aa1bb4b21412d87320de4afd83d50592591438895c705aa1cf437686530caa1b2ca6a8807117e200c0965645ab8e0de416a86ed073257ec9cf83d5102a0b24b21c7fd101221f455d812d85fa04b4a5356218e7a21d443d88b3252e194c1b355fb8e220de416a83410e7a208c41094c51026194c94754c58dda5312a53c71123b6188c96c50d18f02308c05590d12c760aec3c086ed183e2abc5d395fb06f60e64b10961b07aa19243278c11104a529c08d564186f62d22b1fc4e525e558865d395fb25aa4a3aae4c65f0cda0a1a868c7810e8202ac27e90d10d4a2ef460f8c23174e0e64557837b2b923044afe818f180d572612b96210d12095c2e9938d040e5722b10c5d30d064e34b109630ac7b11ac2955633808200f413f562d8dda0feca55d5e929564892868c0ab2c661e045bc8781183e1e04b1682c32c762abc603818f0eee4342b1dc781177958e634f8610ac6f082c308563590fa476ab19c0ab033914de3878536ac634e3408d845d082158be26b846d09353e663398f98ac5b2ef41cd8b788347047c0d153c58e0a4f12b13c3fb2c49588e8ed8d4e994f508c8f74199a13640fc0d8910a8157066465380aaac1b06dc88543e987d211cab05cc1f05862de2afdcc23067a2e9aac5c17b28ad50de1c28b8e994f1ddc65353e584b20b7c1c68372994f4ddc3c0834b194e4f929bbc38d26ed4f962d29164a5e711ac2be48738d1e21ca743c20f2c1533de31086b0994f329c67b83371a95329e19e8ca686e309741b84e7d971e0d046114e799cfa18747434dd7875e4f92055c0ab0f05232637b83fb2c460c66272831e85cf436488282cd834e40f2150d3e722d502ae12c83910d0e545c0558e910dda0c642c28ddf1cda139423482a105be0dcc464818703ea081c2be8e7f10ee0fec33d958a85432d7c74884fd19ea0d041c2812f059a0b9c0a282a08633) (ReplayFast.packedGroup 6 0x1bb48c443598f224e241ac874aace721f437685cb2ce55c3eadc93608c8b13943225673ace622ca2f8c7230be158e690f937aa86b04bc1bf82fc8c971d3c1af4645a86a191432594a90e8d58de30c820b2c7154be346952ea7fb1a7c38f9636a1a31bb486841d183a24ff2b86c6750e8d4e962e593a526f5557e028804f03b94fe6021803d093949569fc88d28be317c4aaf9254a9330ce41d382d90e161cf4b60944529315baeb7581f2ae17083c40a880906594d6e23386af26b6129ab84c8130f224f341af4acba99a2b2ab83c68d26f95c16128949eace71bb43149672ae073ed4a6654358e6e22c445988df11a650d2b80c6210bfd5bfe34d96fd913e472491d56fb8d1a48eab7cc0a903415b4639d876911c25b4446f56f7a37207ca8c4c4e32311558e04e9562a8870ea434d825128855bd631486730e161bb447188e12dd6221c43e82ed8bc60bb439756f38c3a4c9417685e2add718a42e5870b0e721bb447188e1110e21f4b3988b2a93f1a74233889ca39f11aca4f465189ca04bc37682d5031e0dfcb75857d0cae19448e783648ccf199c1425435a86a1d1aa70d1a9239653829c4d24b0f224e24b0b56f1adce21d2b77c8d727595bb696291aaadd70b54376887510f61e4c42d87fd252e142417e83650e4e194c3fb56e987061d2ab73c70f0aba138c431887d0a6a4d6c46e56e58ce62262b71c0ed01995a3e19e968ea88f1a642339446abef05c4afb56e187464feab6fd49911a5491e92388d0ad9b193cb6656dd83e64b84a53433185b20e6419e87110dda5aac4038821117e0cc2b6dc55d23455b6620c90ab234614148c956d7a39246aab6ad1690eb24592b69d0f3034a42aab68d33d11655b0e39c96c2ad9f56e4aee56bf89c65afab58c37b0dda1394b5856a98dda5aa2b5fd6bf2d571cf440996aaad9b237c91556cb919a46a40f9423b8476087ab64c68d0cea4d82a54d4a911995b1e1c4874aad8b47248f254c5873a1c2c39c834105aa0de4a2294c52d832054b6056c3a88a1b2c45992972d832384a7054458ca65112349c61d264a21fc34954098d360e8c1c49409245549ce3a086a524e5068e05481a2ad7f22fc88356bd858648daa35c08528d55aee282916cad7304bcb5bd175256e42aab5ad11f215606c48264ca58dda0e6465256b386824b72b58c18f0ca95abe0c7852aad5b09641ba56abacfe22c2b54c4e511855a9e22c841886630f5c19883d4ab7b1d2c99393c2a277063c27286ed05aa44ecade56a58eee077299ec65126794e06982814a8cab1cf4388839905b2195280dd3812ca9229e05488a6836f06dc80d56a387e64e32b50c3b126ed5a7e1c8834ca7034e049e1569da786533445e569b875e4c62a66c71129995a6634f860ea7971a1c16b93caac0b0b0cb02569788b61062b4ad65302955a4e1619692ab8f0d04ae356938d221ad2b48c043008217e29e1c71127854cae272932aa1a3138c868453789c614dab47c8d310fa441ab46c5cd0d2a11ac44c54d9873253628c4c55d11ba4624283568b8f161eea461c37d0732230ab44c80311b15a061c3838915bd49ee30c96808663039438891070e5e1cc495e844f046e159419881e5009649eab43c0e5046e55cab42d21126f547461be873707320b6438e91d0ad0713940c7857cad03046c5aa567f8ca61b1c1af567d85760a0a89fd65b227d59ee2ef83feacf306ac814567587f6566a8d6c7450f05462630c83f30be10d6e0c3963e815702ac3a2835b0f0530e60b3850886b702ac61c91ad23120e646a2837d0de61654601835b0e9546268c48595183946262ca87770b4a16ac2c691890aba2fdaa6cc8d90f2a23348e588d310fa20241be86f3067a1c4416c819723b65954197832d220e1cc41eb83d50312058c0a5822d03c60b2c3f887c6a93f1a7444c51ad815630e4a6c86f306fa19d43a488cd239621c446985950b1a2e941be86f30e6e0b6494786530cae46b472084e3293d53660558c392cea5362b3bc18f2c7d59d6379867506fa1d241cc859506b62e72b39c72d09fe4892a6cc0ab0de630e41be86750e9223643ca88cd239621c4469887d101216543bb85a50b563294a6c8b9cacdf472c43884e5031e5882ae5c1a50a11329619e871105b2595494791db194a441c1eb9647065e4b5419682530c6606240f0814b0fd6084a1adc8cd10e2234c379873709ca4f248d5857706b6564c32895caa9b346ac8c4855d2b25502e02980550c2d4fce10887eb8fd61f1a67bc68b19ed329619e871105b20e64b2a910707ae0f5419782c92579065e46691cb11a621f4404833d0e220b64b2a928f220e1cc419782550aca065a461c711118530e60558c39194a36a46a286f316b60e243a588d30ffa502c9bb93f319e5502e1d88c1c994b30e40558ca51b26341c3798b0507121d2c466887111a621f419e94d8a6eb5264469874a9a330cf48834ca5987202ac3bb93770de632949bb86f3067a502cb39874a994b502c3a588d3119a1ff443e88712cde4ddc12c9107194a34dc5778d2f025e165c17e8d1905a24dd4b1f54998e225262b39c8d310fa441c2ca96718b1a2fdab37c341194959b6234847ca9330b4ca624c39815630e4a4c565bacb64512a75c18727c95266a4c85951809526637986750e8e233443885950b2246ac5ed4c39815653aca4c833d1a06)))) (q (q (q (ReplayFast.packedGroup 6 0x4bcace529b8e3e5a62329c87510f622cc94b865306c945c622d85749fef157427186ed09fa441c45f88b11f6a3fdc0c19171069d337638092fc994b1c7c9b2969894a7211cacd4539809a012429c4a4f89ca138c72247cd8cfe5a422f2c67526ad13a61f984e78c324c0a198cc190c42307a106c1010f99065e128835e80bf4d5402f82d90e220cf41cc833119ba1794376929b11861d2cb849219194a13a4273819729b2201c45f818d149e294c106535586fa0dec66e85e5261f1654557529b8b2a301a439c67710e532961cc86ed05b2329266ec5e507321bb408782d919ba39cc736837d194b1d2cb8488cd100e208445f91cb194933762f2810f2d525ac45b245e585b21c4419e839919ba043c055929b0bca0cc42c6859517e117964e585e4a5370b64388833d0732043c66e80ab25360cc4722858f18114a6e1bc886c99bb1bb4087871105b25ac4055805f06ee0de466e91d5253622fcb0485cb0b2a2a9a94dc687279e2b64af48ad480bf1394b588399067a1bb438882d900bd3376055837919b948661be93550e95386e1bd837d16c933764e58ade90db272c67243318dda5afa02fd6ab0caa201c41088bf06620cbc1eb910700be4af219dc44f298d0b2e40496c0821f4a6c19d82cb0d0e043c37394fc821f0cec343810f091e16949e7410f821e0cec165886d11c220241d382d90e220cf4196820b10fa476c30c9107298a237c409930f06f65264a218cdc90db584c8ea410f90da237c40988e110fa0e9c8ed8619021e046c70d9499165657a45964e1b9c3657a470e410f91c221f49e191db089e0b6438883a710120cf4197886d11be204c90c939f2d86043cb62521986f60de45684b5386f20bea436c33b0d0e0b2c2c191a68bcb0dec1bc8ad286770cec1be886c867752cc90c833b0dd61bb4714433b91c221f440483a705b21c4419e832d24322d4c473879506f60f5c1ea80e504520cbc46f8813273e042419d944529325a54175833311c6221c39e91db278622cc30c844f0a5e13cc27f85e496a72d4c37596eaa43352cc19e969511c221f4165811b243218641bd91db0dda2cc2a59c8e1074e237c40994b32c8252645a986eb2e3152661bd9498ae3321f45a996ebabd22d72b20d4b311c20cf4b4a88df249621f4165811b243218641bd91db0d7646f490a8b16a9675bac3758e5f067a5a5416596412433239c3ca88df10260e9c90c94b307a95bae4708809074e0b64388833d2d2a13f4197887d0e7a476c9e18619089e046c72f85cb1166042cb62c52f298d5a56165876706960cf4b2e968b8f06458ab2ec37b06f22b721f3c3e708254f56409924b27a909063818240ab7f1a3435753638e064bdc207861926c61482a63c163298d298626584a68667012c024833288131c1c2908525081229829ead3d50af956be37795be841b1c44196832f0e6208340b19694aa83489455c83f30ab6148255cc6eb1571518643e96c0a61f2b64b758ad4a5234c3c91551edad8a5c5a530c13d011929761f9852893971a1c9e747338d4e272a20ec1e92e350b2e1bb83a705b21c44b60880910da510c399876706aa0b2c20e83b916f20cf4af886a704ae0cb440f9290883b164c165d29b083a0ddc46f88132432094c1d3939f11ce1e5416c87112d8221f490e880910da510c3998b49067a0cec0c8832f065a0f541eb80e5059510761bb873310da0e9c16c87112d82202494d88df1026486412986570c9e4e7c473879511c6213490e9443031a063c0c48a6114ba37f46438c07067a0cec19683d507ae082c15d822903c6163c721841d017e40248f687af1cca1e7445b86311cd510766fe8a5d14c2390c2578421083a4092665c33d065d0b2e16581e493a74a5c47388190f2613acb2e922a91475a2ca30486d8e221ba4b67473387261cca3f8c621116d1cce4e9886d0dde1bac3738377074e0b6438896c110fa487440495b928860d2c19e95f1065e0cb440f884507aa0f5c0af80e50fe2193c32b82532456237c4098733273d1fc6b8c92188e6756bc08482cb03ca160c66542cb84521f543ed87c10fce1fc410982cb0c42228caa087329997077c0c3818f19b60b9c34382770bf21d6c1f9847f1969274e1c9886d0dde274c1bb83a719962b440f988df10264e7c0c78cc6a8c707a4a3181fea933063c9cf49cb81920aca436d49907260e9c16c833d06ee57c440f83d507ae039438896c110120cb443e93c3065e058cb61852f0092476c116844f2886274c2b3805d10da00144e587ed2c8e084a279c56700ba219400384f2ae371fb43f18213264a07f2b8cd29711ce4a6aa4cc3770e220e9c16c96c32d8221f440487fd13a60ce4adf82fd0e620cbc080815d089e14bca634a73831e0c7a4e9c377074e1c4416c86ed2e360cf4af896c32d825264440881f117a20241eb83d52786476c197815f01ca158c27f86190bcb0b6438883a72d8220241978049065a08a4adc94432e3217943c787f30fce1a34b2387ff04a6084a2f2c03913a6179408d8a72ae371bb41bb83a70e220b6419e95f12d86510cb609499117a1394271880923b60cb430c820b072633766178cdf19a2591cb898cdcae331c44b6757178d3248aab88c69b2e215b3e16c83a72d9d5c5612b82b2ae271c8c3518610ae231a6463355ab8d621abcad5872ca967093c15d94b2a313) (ReplayFast.packedGroup 6 0x2c0c3818a531b4a49446ad85812615294e2738d9b16061c0c2b784f51b463ebc2cd8da70b064c2c2908da11ab60fcca5e8677098e294c4714b039b2235e47d7859b1b4e3d048d5879311ca52ec6d144e79b22139c6d286790b36369c9278fae89cf139c682856f09ea160c37f85211b420fcc6d186eb2955139e2738da50cf22c0a7fbc3fb2145139e6bc859b1b4e368c3858da109ce36427dcc2d30df622c27d7c5991ad1139e2738faf03e5139e27288e111be139c925855d235636142c58d6889cf1bb442d887d0a0e2ae439683f309ce366a7d7c3a11a092c0e6d0859b1b4e341458192651f430e24a074f419b421a342cd8da69e472374777d4192475399e113950e946702440614943809649e2464c0ef059d231e22d8043009e03bc43c48a381b20d2495f900890934c9430e93668be71bbc3fe887d287e17ccad747f787224e7a365c17923e904d63dd813489e7042c27986cb0fee0e446594825a3ae0fec42448058eb245ca3fdc0ab26991fde36584f306ee0d2c085839105a61bb419e871116164f7c3fc80ab1f723ed4b2487a28f9f13f439d84e50f9e1e8ca718147028a38547918f41010200940d380bd1d511b2e27983770dda0cf438880ab0d961fdc16987fb28622d92401c803118e441a3fdc52d0e6e3fda3fbc6ed19f62b7c88393272d8d1b2e3658cd90b1e2e42365c6cb05a613cc05583770dda0d2c19e873b09ca1fdc5b287a52e061fe23fbc73b0dda0cf47da93748f9f139439d812f0f4a3bbc9cd46cb815613cc1bb834b0dda0cf47398b4b25de5b1c7da96de89e713cc055834b067a458c3658387070a2d92365c4f32d0233ea279c10b0d9632cc27982590d0e11d405591d50e2633b40c396290cf607d44648ce48f4b0e149ef46cb85a613cc23a86ed09fa0d2c19e80ab23aa1b2c1c2812f1f423e749ef908d0ff2504ca718147028a3854a66915d22020224040802521aa13fc0d38419017a40ea365c2d302161c440558b4b23aa1bb45858b550b96139439d87f70f260c640c3871289e713cc3658b1889e70d2c2798cb90d9702ac91c44f38dda13f419e838505a604bc8af8fa1211a3e749ef941329c6051c0a28e150ff24574880808102b6009486a94cd0f4a13fc279956722b119560128613810204fa279d0370352408a0cac78b0f9e0652206c25d27050f7e27591e48677063c2b44127824a14a2085c33d021e0d5432a834b2872042c1ca968a8217043c32a9439067a0e6416c871102161aec3778adf19ea4b54619825719ca0b641cc8cf525aa30cc5c89499031e205440c91cb10121e4c40f832d07aa082c15d873325e63312085c1270b06043c32a943906960cf41cc82d900be1cf438888a3021620548e5880910fa207c199832f065a4f0c8ed83d702c608b422781e3000614bc7d788b28217049c08786552872228c19d8c09021e0cf419d96551cda4a3c12783992cfe431408585830d0e469c37f82d90e7a1c446728c891cc21b2c270840d2786476c2ad83df0a4a082c092832d27fe0bf2206c8bf118e1fec3ca8407acbe0bf21efc6190c4248a49818e6704da101c20697130c261ccc218410b86760cf41cc82d900be1cf438885cb07be20548e5880910fa22cc40f8333065e0cb49e191db02160f5c1ea815f0452113c29781e309e50f7e19d833d0732043c16c87112caa4a3c0c4818d0c92193c1298e6d2bd218a4a5888c5117e22f44638825007208bc44388852d5620143ca82c9244a1abc199832f07ae0f7c222815f2049228e09386870dfe043c32a943907320b6456f8b5f2b8e406c5a5810f128a250c4518b5514662ac280dc33d0e2220548e587fd101221f440f82fb05fa0cb48ed83d707aa0594164862294670cf41cc810f05b21cf4388967f0d9613ac2c78b3e91470cf41cc82d90e2257a4afe88bf03225aac27788a28cab049c1db810f1c361954519901b0dd239ca80dc127076e043c70d86551466406c0878e731cc24f3408d88bf2c95406e0878e732bc639b2519c399021e52640c7833b10321aec37586e90f263a148de831f1bc519560878b5f16ca1ba49e688bf23b657a493d43b78b06123a19dc33d07320b6402f873d0e2252640c788151032472c80d880910fa1e4c40f8333065e0cb48ed83d702be113c11681e3000613ac1db4003a98e000c02e412780be043c5998a331c76584c667941d1c42049c1bd818f09d61952093c33d06f60e6416c805f0e2252640c7881520361ff4404887d024e0cbc19d95ae94670dec087805f146e28cc19e839905b21c4437493cd2bf2201c41088bf065e0cb41eb83d523b6057c11481e3089e017429791d0ac271c04087805f16660dec19e839905b20e4c34395b51c6a388496a818f18ea57f412b96311c5558360809518a79b0df49e646cb8dde1b2c4588803117e5832451d5d9117a201445f87fb10261c4437594b103ee0b6402f839906f257f41af82fd065e0264451560d85f617cc39755f98dd24f0c45f93cd90261e449e6928eabc70df4af49327236d518e1139462aa771bccb744449889259ea172c1b12c19098613082e4a9fb0e8cafc54d98e2a5c5a9e3c6f7278d52ce37992f8a7971cfc9e551d78dee475aa3bc6f72bc54a361c8928ca88b0cd4a3b53cf807254ea9cfc687234d4d960b29518a61713d42b7930aa6ab0b64b8590c4a5fb)) (q (ReplayFast.packedGroup 6 0x2334442887d23521ac439783c703e530de96894b290b318a442c48d1a3b630da3d0cb731c520af433c870b0dce23445b98e29057a1e84b1c94bc8f431e843838d229a9718bc11895ea8f432dcc3858e291c661da434c8d4b26d21e842c98d149c670af4b1c8e289a972dcc6a58e298f42163c5b982bd0dce38cc1d08e2924361574385833d2bce1c047294e339c522dcc3d082bd0e0238cc6cd8d469c671c2c2ae85931a62347472f88df2496166468e91ab1a7538a65b987050e021c1c3738e291c663a0480d4e37821e34ea711c87126d535e68e48e5e9a970af437386790e1623461d093c08f4338dc6bc8e3d1c46352c5b982bd0e021b9c46f924b279213942bb864d0c8e172c385873911c222cc08691ab11a221f44718885110e0bac60f86291b361abc35885e30ac603a426781ed10a257a43d04e3d9c462dcc15e87010dce38dc470887d1cd657a469d4e379c462dcc385876d0e020e845d34e238dce0af45b98d790e164da433c93c11c030e845ce4d4b96e61c2c15e8e011a9646dc46691a9073a1db26a5cb73021e352a579c10f15e5382e0878ba69c030df45b9810f0e020dec5794d798e0e1c045f68b730e160af4373867927820e846bc4d9b8e1652f4a0c8ab89af31c1c5cc4d7791a64dea6a5c701174d225e1d08896850b0674a298259050930f661e83a7189911960c384652c2d350e3b7876d0c9e50ba690c251239d31be98691aa8a1713941fd850a96e731bc7348d2116e61b9c6a197071a71350e1d08d389a83186c60b4d2198de1c047374c6f98de3484380859318453486690858b18dd34865b98d211a5a31bc2c98bf89a5b1c549b44d2196e61c1c3738e311a4a0e84b834c6f96e60af4380870718de2dcc15e87011a42382cb6b8b730e0249b41d08d4a9a4319e4927937b1c0a23348d492651a3531be71b93451bd12fce346876e96e72fcc6378b730b222f6a637cb73180a2dcc3838beb18de345e15e86790dce5bb2637cb730e02308a61dcd7925f12fce6128b738b2a1c0474a87071c721b9c5b196c7119a21c42c98e712356383215ec705057a350438282bd1c022dcc1c48b5096e71c1415e8b730b2a303a5b9c705057a38043738e83074254bc73d46358e2e5b3a15ece010e0a1c1c37386cd057a18d46378d210e220cf41cf8b731c562fcc6bb82d9279a0df49aa8807117e388c196963723b52fce38382bd0e0a2dcc715937707622f925b9c707057a1c1431a8c6f1a42380438886e728122caa5a6d2112d8d18d63838705057a348438282bd0e0e2f9415e87050e0e18d42ca8e2a8c6b043c6bb8359871a4c8215ec2bd0e1638049b48635119a46a41ac82bd0e161c14b708c808c6b0af43858e010e0a1b9cb63936916810d6670087050c6a09741ac8b4d075a1b9cb638aa6969b380437386d323f50d663828e0106b20af446691a911a61a8c38586cd26d25b9c3b4876d0d3243542c58e3c8c6b0d6435182bd0e161c143668b4d11a62334b7391a90ed21a6431a858b1a2d2d3615e870b1c024da43828d8f1c02017ca9d870515d90af615e858d0d9a0d6434f8e010e0a1b9c5a68e3d2dce234c6cd4b4d857a16542c683590d3e38043828bf30dce1b3498e96e70c8e29ee469874694ef572c9e446359b06017c69642bd8e0a350c19e8faf169a0e5c53b8a7b06b217ec70086e716e60eb46488b552d8e0e2446988d910fa1e548ed93c307aa158c2b282c305820af431a4b738e0a304a5a6c70521450d665b98e010e0a1b9c61d870b204a5b8446f8b4d16820d649c494eb160140965b98c3b0e1638043739408987730ec38290250aba39342c78c12a04b1b9c3828e0118764094469887d2786350a6cdd6c716810d661d4870d0c8a49641ac88de98772dcc38286e7187616545cf833d1d0e303261dc59518152dce3828c3b1b363244382859516e5366e6cd8c3b0e0a40dc851d3771f5d40de61d86cd0d4a02ac3bf4d9b8e0a30ec6cd8faf07661c148514d9b875e0eb46094c3b987640dc1cb8e010e0a1b9c8ae91731b36139ca9d8383119a46a4b379158a2e72c0402f8aeca2bb0e5c70087050dce0eb48ae8b4d15da496419e88e110fa591c5a7515d8dce302c6cdcd9b24b1440619e95cd07ad40de61d8e010e0a1b9c3699101206e45746c7931906ee1d2c46691a922b145767008705206e456446f87912a762d028acd2591cb544063858e010e0a4da41d08d349a2f359c02f8d16a1ab0e8468b50a3976a017c5cf50378e164da47004c3b9c021c146458c3b0dce496c33a8c8c98771c141d08c3aa04b5b1c5aa5023ade246aa72fc6990ed1392eadd889e9c031c1438090231d0a30442c9858f1cbe38045298e4aa0471c0438285951821406e385943d29793ebe6a1805f1b3d38b6347869118d138967128e310c3a38b2717d4251c5d38a67198e370c5238a27a0c8d5110a532a693c87d23b6349a740c33d1a4d369e3b380aa9b4b2bfc02f8aea9b47188430d8e809b432344a6993c69b37487cb634d91858621ca6c2c67d0d821adc96292149af348d4b494d6986820f5226ec703081e124c9b884dc976f067487944e7976e164c2738d909ab711a4b00459b86821bbc39744e789ce11ac6b444e789ce36142ca85931b4e166c6b44d058d1a5802581c79126f5294e235859b8d325802273cfaf0b36369c2738d9b1b22) (ReplayFast.packedGroup 6 0x345e27592f288a71ff4b60443588a610d2301c7190c05343627187152d8533fe38d9354994b13949b74c73873a1c54275837b031e15f44e9961a98730dfc0c79384986f172cb72474f8e9e0d925b9c5d50ba618f253dc67d2cd927be37895dc91b7236c4f786bd288127be91586b711b5264e33a8748913b19ec37887488c2f1e4c472887b252e0e746a146118c2e18441f595da8f4340e40d391028c071a5430147538df604bc17f4705828a3854a0647018cfa4cea1fcc39f25b90fd61c693e505be4f1498891bd2b150d6e04e803086371b2436086bb06fa0e74adc970f2b861d2216ece1b16160e246d942bd820a010401f831a821b041403e8041007e01ecb0141058dce0af45b9835b05ba1c3c271855d113a1cec086867926f64e9446a88d3119a221c42d886310fa21c41fc85070a121cc439691ab07ea04140b3861d064314d493a842706421f2c0a4410d96e60b741ad855d09c61c3c08682bd0e0a1c0437387530c3218a473c8ca510c222f49e18d468ea72dcc16e835b0aba1c3c3a9810d0f420af438086e70d9a1cb446288850156307c339960516f2495c4c9489d857a2dcc16e835b113a1b9c33c875314f61574387887d1572300a4c9cbbd11a3017c5d3489d8ea61c0460347538b2a043239ac259071a478a1adc10d0b1a0b745b9873506b6264c6974735913a0d6e15e8b730e6a1d4c348835a913b04349bb83b117ed1cd63808b73286634c43a982bd0dce0cf472986730c521cd23a9c89d0ea60b740868b730d9a234463c8d2f24ae264e02f8d8691a31634086489d85ba1e8405548599766017c5ce47538ea62dcc16e810d0f421c0436680ab0b1a31f4698925700be362a3a9cb73021a0b743a987a101561b342c68c771a56495c02f8d808ea70af49bd88d310fa2dcc31486e723b60b7408685910b1a345c68945e18096399a1fcc3f90c5a1782383c37d2bf1159630e88b685bb2dcc2b282bd0cf20b7408687070dce16543a9837d2a8e234c43e88592bd22e6242cc707021a16545f447539af633fc31490248e6b0b0c348932e8acb1c04383810d0b2a2fb21aec70f08461a543a942dd85ba0434383835c88cb1ddc88f435dad422fa216ecb73057a1c0438386e70ce618a416e835d2c0a349c454435d85ba2dcc34882bd06b718a437396bc85bb0d6c08687010e0e0b74639435b96e60af4314810d0e0e1b9c1ad937b11a6233443e887111a2043438386d31bae061c2c685910af615e423584eb1bc90d6e63682dd875e4dda086c10d0e0e1e8459987011c7611945b982bd0dce0e248db88d310fa476c69441fb8d1e21620f6c73d2e0907ae06d8798821b04343d08701184e0af49bd8b7303da1c441ad8b7303da1c4423288d310fa23740f581fb0b161a3c3d08d1e83f71e8469941eb96e623544428465057a19e416e86b10d5e03a444395eb045e07b438886c10dce17841fc803911a621f4466885b0e6e04343d085cb05d615944c9879b0fc607ac44e846b06b907ae11781eb03f50b765b981ed0e221b0423288d310fa216c46a8885110e1e8415e86e70aca27bc33c86b10d5e03a4af5822f0bc20fe401c82dd0f3a214426745658aca30e439a435d8f4234f20f6c2bd0cf2119437388d5110e17841fc95eb16e6234c43e88850e6e04343d082eb0e5a1cbc27f8d4b274a07b461b835d246e1cb42b289930d5e03a401c92b086bb234c43e846516e61b9c8ed835c986f04343d08c2086bb11945b988d310fa23743d0835b0d1e347c2c58d3286b71e846a442dd986e475a086c4650f422dcc15e87010dce043471e91db1a9104361ad82bd1d120af41ad8d77057a0d6c9bd86e7057a11941ad8679106e178c5b992250076406c39b87a111aa23344388d0d2ce61cbc0f68d4b23b60af45b9835b0cf21cdc23287a10b960bac37389ef1a7a04342c98d1e821b1cb42b288850d1e11acb1f95ab113204341ae82dc9a1b233443886c10e22162c68f8d3d08d615f40c393e515ea063c686501b96e61e8480d82bd06b634cc23286e7204b4decb1a88d29c7b22fc3c88e3c86b71e845b98701206e0af438087a11d2619cc2329025115258141ad8c9ca04b11943d08b730e021b9c43e962286b71c043d0846516e61b9c3698d4f1ce6476c45f924b06b5406e23287a116e60af438086d311ba231445f888524961e4471e86732036353c02f8db32c0a3274739835b8b2622ec1ad8e0ea0370af45b9846511ba3a2658188be9c7b4dec749446596e60af431487a1204a11946ef861d1d121c1c71a86191c7a3954217901b1c114356336849488cb0af45b986290f421c1c71a90d5057a1c1c5b986290f4238d4736915922ba1b3c232515d857a5a148125159a04a1c1c5b982bd0c521e8471a861d1d1219e439b85cb26f6235446688710d421a8c7048c992c7e34840c393e51b5911969f28465246143566a4805f1b59428e3879336a06f36cc02f8d4ea04b1e843808b73057a18a4749501b857a19e49bd88d5108e59d426283fb0f421c0405584750e0a1c1c368858923260c3cb0e841708324664042808925d212942e49075039307240f34faf87f61c2c3468629244a589c44088872352231491583c70e5d38ce3858e329d0334540878d649c7b15741fd94b326ba4dfa719d3d315711d4e30e87529c5319e4314937b1a471a3438588d511a6))) (q (q (ReplayFast.packedGroup 6 0x8ee36f86d506b61564a6f933b0dbe1b3c2928e131fda3fcca8d91a70ba617547fe8efd006e06cc0978fcb04ee09c47b58cf11d1208cc2f083351c92393c4078693015504ee09d93a51fba3de498586630cd208ec051945706b61e7c27e805525e6541c26184750c4e3b746e99367142d189e02a835b270a469c3d588ed0c4e214c42a84d51fd63f8478885330acd189e02285d30c5e187431388f100dd18be02285d30baa2994479862f00dd23b62e985d50c52188453247ab80aa0d6c9c291a70f56214c42a856d1fd63b647f184a5099d1eae334866300aa130c029804506b64e148d385d50f563dc403788ed11ea23cc76691ce8f570d6c9c2826f25d108ee11d834b04764c2c18587ab1e6206a47e547aba74a541411d9503274a2b5c3d54dd980a24b723d5cfdd1ef2469c98580430bb2175c7fa8dd902da014408887ab0062026c76e423b9fba3de49d291a72616010c2ea85d90bae3d8c9d392bd15ae01440888f350062026c76e93830f560a2c1378f97047639429d3d30b1fba3de49d28f3103523fb47fd8fcb04e233c295ed50515ae37669858fdd0baa3c5c6ec92bd0a5a421a09dcfdd1ef24e948d380430dbe174c2ec85d70d9e022404380730102056cac48413081213f4292813b085a4c6c1048ffb29ae4ba67f98f6b25d23c52955c44b099e4aac2b353a5a6163f7422e81df16e609341258a2ea73701d45b9539981ca037c7535389a70a1e6495d80b31d7145ce8b98fe3089e3f9a9c2c16d02be3c4a7c7c53300b93b363568ecd094a3e3a7bdc04d00963dea99dd33b1fc9494e2ca85912895212637588489ec705b43edc16b1f551f5601c80351d451eae023930b1fba17549c181e505161f543ed87ab28561284906925324f200e47b3957b1ec5494e112925325ad4e0eb329008a253039ca904ddb83b6032a6eccf351fde3c5c8948dd39fea549c7f34cf1a9ae3a241b74cef8ba617546ec8ddb0c52374a0e4c0ed0391339e2ea8ce719e249543148ceea6ff0424a6353759e923cec9648f3d01fe3b9c782832b04e252147a387dd2a394dc602680b6a6df1244075536b896a4832678c5d519e2339a748c4511d220c3a9b3cfef094a3f9a9aec90f127a043c485535582ba58323d9c7ed0f654d1628e95d2a6773fcc2998f14a66f1b7c2e985d70d9e105c209845b0a490606079818103cd39e68008e791fe14c96118805ca63f16cc7f84f798ba6175c22c8f78a63b05cc9ed53118ba6175c04e84912732559a1adc05102320d6a985d30b0b4e16cc7fe530b9ea616947ac4fdfab1202240a04fdd9fbe3f72979c6d50dbe014402a8558a5df013c9de52e9a7e253ea96ec11124794b461ab832b15c1028e02780a2886b17542eb84349fbf16947ef435b8bb2175c01e835aa59308f41519252a58b08dca3641cf854a073a0e5c1cb03cd4afe0ba9500a563012c1168798a4f708ac1938210986b0e8461a4827904e496292dc0d901ca3b3292ac61d0c360dba91ac6b1246a264a0e3c1c703cd48de2ea85d9047a0882902d2051e850af615e89d6856f03b415b40a3807e17642eb80a3022600c27d4cfa9156148c67848f170bfa3c3a902d3a91e7947ee2c793b0a3c72bd40858b0aa39f45747f05159a2b23d328d3d1a7089e11347f551a7a8523fd28b9c44308823fd2243c5d30bae121a8aecfef0bfa3dfa8accf3d0bfa3d5a881d1032001455e2ea85d92959440e7c385fd1fd140de185834aa04b0c2c95b501ba0023f7c2ef8f6e9d1f3a3c7ab4fb9828e4c6c2c094e89f4706c40d38ee49f37092c5b9463d8ba61754126845d0c793c06a408f0085e73cec7a182f31e8d3e361f985269ef3122c2094f5b9eb6177c7bc4f4b8a3239ea748c58108253a3e7a58f3a9d1353d47fd4e7b88b6562273cc6ad1f3539a67c695129ccf003ca3e4e5382325492728d4f71f0938f627a856f0dfe4c7a697cd2f11bd38c633a924e9c371ba4a044e05a2a646341e5911e9bbb49543a44dd789d64dca55ec67d0dd2188455e92f89b531a64a5d4d238d3e1c7ca0543c388d658021e0c6e90cea1a343858d231b520f041e1932e9b53348c37486750d1a1c2c0f995e511c60f34a524d238cea1ba469195469a8f0e2c4c94d4589e638d2693c6f527be5a24b6340c5a6120312679c0ab17d1325e02a957c983b19b433093f896b71a1c3b249d3a592180a1b7c36f1839236e19b95b686df0dbc5ad46c38d36236a327c71513a50dbe1b78da91cd2063c1bd8d470c9e20643c98c731ca239a40c785690b163812327c39d06c60d8432786c90d8648acb2288de86df351c6a2836f075a325c6938cf30ece0e8419b8783069645a2693c35906dd325e1b783ad16b6325c1c79204992f35141d08cf306960cdc1c296d522ad0dbe6a38d271d1e325c6a283ab0d361c5c734836f1bae160c2c28e31252237726ebc68707221d8a6bdc39124710dbe6a38d271d1e35ec1b747a58df61e926bdc5a503a635de343839104b250443b2436f992e351c6a2925d11be349c74783ab0d361c5c734873b0b1e3944275836f19e60d2c19b85a51f463ee43fb8e3086df0e3c16f836f1a97061cb7e4d478b2a3a42693cb5b192e35141d5869b0e2e52a41c48d269a871e449d64d278e9a349c3a54d2fa49615a2693c6f519e61bc473d93a70cfa46f46ee436789d6274c9ea96cd06cd) (ReplayFast.packedGroup 6 0x2b6296930b02da3f7424380430cd219ac2e985d71fc201342998f1102ea550c79687ab1df254246ec823b01591eae0d2880e8c7b3f74243930b0c4f0354894950b0136559a204c16d0ace219441c840901ce03948948fe11f2210ac964915c8813159c43592ab2a463f8209dcfdd027602da0a8d30b02da3f7405b84870ba617542eb8fef01ce05449068451210e0c3c25084130a5a13f423a92aa82a34c2c7ee80b7090e3fbc073816d234e3f9c02681511d7a00d431e957282a33f9c026930b1fba02dc2438fef01ce05b48d385d30bae54242488eff082e00dc27e8626818f3f7405b8487234e4c2c2e985d71ec610240a880c71fea3fbc75e80e72a12124477f8417082600dc27e84511fce0134313c05d0f32374c3db835b28f63cd2063cfdd016e10240a8930b1ec6121c8d385d30bae189c27e851d018e3eac7d38eab1de2039c2488037082611447d2804d00ba1e6429987b71e1651ec1ad8f24818f3f7405b84870c4e1474063840902a24c2c7b191a70faa1eaa407c1032a311eae05b8fdd0a3a13f4243930b0f56039c894858101d63ad2063c5d30baa00dc77d872b018d1f567ee80b7081205442e985d5008e1f543958a7124aa2a123eaceb726de3b623d5c0b726163f743cc806f0f6e2154ad28efb1d6e51ec9888f2e8c4f3f7405b840902a24c2c7b18487234e174c2eb8417061e11d42488eb31d6e3ad4755804d0e56039c2c287ab1dea3a6c01b8ad729fe189a3d5ceb3009a3adc36a86df0ab23a742998a45101d1026335865d0baa17642048237047208cc1168f891eba3dcc13691fe881308942ea85d91f6608ac1108f8482a34c2c06f80351ec63f7405b8487234e17542ec84091fea3ecc31e87ab09fa14740a88eff079228f41a08fdb026e22843dd89431f091eae98580df1fba174c2eb8417061e11d49b88fe68c7b4c2c7ee81b1034e3bfc3d58f34881302dc9858fdd081218f40d881a71de23c943d5c51d02263f7a31ecfdd016e102498580df006a3d8c09d94891f49102698580df006a3d8c7ee80b7090e469c2e985d7081218f477d851d2b12105c187808908ea3f8ca2b946d1e5e1e9c0d388f28c7b4c2c06f80351fba174c2eb872b15ae069c0da8e910c7a13f428e92af009a3bda31ec4870ba6175cac48417011211d42c2861f0c4e0134a6f8ef51ded189e2e985d500de4abc429886f09aa133c35586270c6e398c74594772dd9189e6d1861b0de631bc72e461f9df2515c7964409a61606c456b415189fa24ec957413b8ba6175c74840b7816e1b7c3678fdd0c4e1164ac4852509fa4c2c09d803501be069c0da8ff31e623f2c0b680a323e23b6c7d8804702a23fec227872b04724aba0a8d30b016e1b7c3678fdd0c4e1164ac48525034e3cc40da8fcb23e2077c7cd8a2e827704ec75c40c79506495453640b7a986189c09d85d50bb202dc04180fd0442187a05bd30b0c7a05b42e985d71fba189c22c841308ea04ec2ea85d908124e644788221044a3ae406394dd210e45cca6f80b6818f4c2c09d86270ba6175c7ee8459082618f436788f11d7217548ef87d50bb208841128087044610249cc816d08ea1b7cac48525008604446ec8151011e031c05988ed0f5523c6204813b0c3f3ae47b8930b02764e6431e816d0ba6175c7ee862708b2104c23a86df0d9e562429285d511e2537484391731ef602da204c63d0276174c2ea92370812014402a92f3125a24a448f92311ba614cc30f88f51d65102691b8fdd0c4e1164ac485d30bae104c09d804308123ae447ad237261618f40b685d30bae3f743138459082611d436f86cf2b1214942ea803501be23c4a6e908722e63dec3cc92bb0166560c0498edb01463cc2478d30b01be00d40b68fdd0086376404780b325763fec7c1844f25611eae3d592c688131b7c2e985d9044a4b5c204820891db174c2ea8047124e24ac76e861b12651eae2278edd0ba6175c7ee8459082611d42ea9173241a1284a01463d8c4e3f7422c87ab1f363e4c9858fdd07a618f47d547ab8dbe1b3c7ee862708b2562429285d30bae104c23a813b1d6e4c2c06f88f325761eac01a8ff511da45cc7c088f1256123ce059958301263b640518f2e91e319ac32e94f11ec60c2ca81828691db189c09d8eb70f5645cc7fa8fe3009a4c2c06f80350ba6175c7ee8459082611d436f86cf2b121494021805311e23b6407880a325923cbc7c98093046e02cc9c487a7085a23b420448f181be00d42ea85d92b061e9c11088ed844a08fc7b1946c8f57174c2eb8fdd08b2104c23a85d5241a4dac25094031db1189e7f9930b1fda3f742e985d70cba04ec334849b0826114421d841709fa4cdc0b686270ace21ac3d580e71d7200d47f2804d24f208e41198fb12a063daa3d5cfdd0ba6175c32e86690936104c22e8ffa8c4f4c2c7f68fdd0ba6175c32e813b0cd2126c209845108ba10ec0458089082e13f499b8ffb0c4e08e47d885d50bb2540c11092d68d273a8ca818eaa8c4f14b434985d30bb2189c01a87d52a0608241898eab079e3aba349c99529bd189e0b680e724f221ac2b6862715ae3ca4a1694d68c5f12842cf46279fca14b429995431e2908ee29685331e22075cafb413ba6163f747bc813b01ce3fb209dd3a51ff62b5c7ee86df0d9e04ec29285d3061e4e947bc930b1ff608ec79881a51df9)) (q (ReplayFast.packedGroup 6 0x409b8edd0bbe01a406a83f30dbe1b843678ed909b208ec765823d22ae02347678171288a3b0211dc00107ba177c994883b0fbe20aca9a840105d613f428291cd1d81088625080d91da6136406c8ec30002001c09b8edd0bbe174c2ea82211db253742998e470bfa48dc765422181b23b0c00085df000e019c06a85d30baa48dc76593290bfa210453287ed10f2513476741d58966079209dc4b503c902b6ad4804f007a026c91e8007259204dc137805701aa1b8405684b7019e0a2c14f81d503ca516407f80010baa3c0c7838f091e1e48c40f483dd291e139c09d87e883cb17542eb959483ab001c04d80ad009e00f491e80ff259204dc13780651e2e3e1479a8f6d1bb23bfc0d281d502621eec3f0941683ab3bfc1378f6d05f209c47e7417583aa0a94065413b800200ec2e985d503d2177c3c381931cb504de2308f9a815b001c04d804f007a48f413780ff2a2202b205bc3dd084902b600392c900ca019c06a8f6b1f0607a425b80cf05160a947eb832b27e60522003c0e501ce496c9cc8f91013654447ca4001a61602b40b28037000e3f7400085111e964cdc23a8e7b09fa02dc7bc93991dbe04ec0ba81e50fae1f6409b8ea7258a3aca0f2d30b1fba00047a58511016e3de476f8007273202b40b281e482eb02dc7ee80010a223d2c99b85d509ae483209dc5d30baa18e409d4137a5761edc73380b2816f02dc0038fdd00021444513930a816f001ca6180b71fba00042888f4b266e4c2c0568165006e11d473d85d5026e088409d844d0ade421c74481752559088600385d50bb208941108f7082773f7400085111ff502de003930b01ce03947c84007816e3f7400085111e964cdc23a8e7b09fa4c2c0568eb901be001c7f2823b02763cc2003cfdd0002144405b8eb90cba3d2c99b86690936001c23a85d5241a4dac25094031db508ee9858fdd0002144405b8eb901be116c7a593371f363fec0568165006e001c23a844304763b6cac187a7257651b495882391f06455c7d8423b9fba0004288845b016e3e6c7fd8eb9015a39ec27e930b0086013c9648e531f0623dc78a420d81be04eea3d87a9081102de13880f504de3f747bc80070002116c02180ad016e231c09d8878826f3f7409b8000827719a433180550986014c0228051261644a40b28fdd00023d2c36786e1063a14442ea8fe502763d9c7e18f1105f208344e48423137904ee7ee80011cf613f4288843f1ed63c547c1822726a904de2888fec818f110c93c40b79fba000473d84fd015a001c985816504de3d2c77481370f723de405b8fa7079e3f0a05bd48b261502b67ee80011e96144477e40079fba00042888f4b26163b7c1388efd1fba0004288930b03663f2a000cfdd000211747cd8fdd016e000422e85d30bae104c248866b0cba521c5b940018002031c0568006801f3dc413792d6800f0004003822d001e031c985813b22ae031a09dc06b00ce3bac75292d7138e0bac0d8823a800f003c000806b00ce031c9858eff000e271c17583091f9e06cc09d8ebd04770c44abc415181de073a09dc0c7000202b6003826f22ae3dc2007c001018e540c003d15725ad00060638fdd016e121c8d3930b0ba6175c0008feb000e1474a84817b1d6e515c79795151dea3c4a003c00102763f8c063817526163f7405b84871fd6039c7fa91a70ba6175ca8d8efb006e51b43cc87a70f6e003c27e841708ea12440038eb6801f000477d930b2a36031c09d81751fba02dc2438feb01ce469c3d58f2f001e4c4475b400f80024c2c7ee80b7090e546c77d8feb01ce04ec01b8ff51fc651b43ec81b103c900060638fdd016e121c8d3813b02ea0544985816d066a174c2eb800108ea105c20984fd0a3a022400780ad04761e7402e87d90a5a134c74d8ee32a863e8c0f244d382ea05b427e83350476017404487ab0a5a134c56b81b11d6614ccaa18e9c89a73a7c7d18ad6815b02dc7ee8487234e031c09d85d70ba6000423a841709fa147400780ad082602140ba8151261605b419a86630cd24c4407580bd0986023c26980370f561e747958ec50f5e5542269c16d0ba63bdc7728ec1094a55ec3d787b510d21e7442985670ada00e450c84d30a621ca4a5840ad82ea4c2c0b68fdd090e02b477c803700b9003e7ee8487261644a4075950a80033f7405b84872616189c05b8fdd090e469c0638151027600040ba930b02da0cd431e86930476003c3cc806f2576214c204861f1dee3cac28e958a8c3f121c3ea851d2a0605ecac4861f28ae021404584d5094a3c7476286ad1e424b241678f1f0516188a3eac4a11df23b9426a84a50d5a3b0477680ef25f51a4e7ee84870ba6175ca8484911df23bdc25280eb1d8118f605b8fdd090e469c0638151027605d4985816d0ba6175c01b879900de4aec3db8853000e003c248841709fa017495780ad09aa1884677400f8b4a3afa003c0c726163f740d880b3001e51f409884fd05d653bcac4400182ea4c2c0b683351fba121c02185d30bae001c27e9589082e01dc04484912a1608ec3cc806f2576214c2678fe11d6a102430f8f2d036202ccac180011dae14cc7298f108813069caae423b806e00e401a86931d3505d68ab8f7a800f4c2c0b68fdd090e174c204863d015a133c42888690ada001c2d28fe8800f20a4a368007084e187451185811411) (q (ReplayFast.packedGroup 6 0x1b642db92568033097400c801703360dd222bc6090af1112637986752dd910d64a9894f06f659521e2c18f12a508868429679218d07460e883c504410f9e8079083034e41ea1e2c1d1078a006400b81a0878b07441f383c5086a16544c1443580f601fc2c685750b2a254c02f803f007a278c2ae90ef214e41240d5890887cf074405583e6884b27ac02f89fc8807100c02f841d93ee07544fe440393ca07544f543e787ce0ecc4b143e793e20a2c4ef8a2d00f600fc01e804100fa1c4419e82d907320d4481c9127211e435c1f38a3106fa57e437493cd02d2201c45f9455065a1ef4113841c87cf28b403e807f03aa28ac51286410c52459a0e8c2f303a20f162ca896283a30bcc0e880ab27dd074612e82f3075e02ac0e8436d8722073a0e8c6a500f601e403e807f253a47740e882b886af22f428187a2862327ac4ea83391519074600c81d085e728d44f68a8f03ca13ca110c9ed146a2a3c02f89fe83cb2a3c4f6810d02160b7c4ff41dd807e010c2b7852283ab1bf43e641cf84ae1a1ca8b417580a6013c3368665057104ee22883e682730a8c11e88c8826f504c082945a82471cfc3a1839481ab143c28d86e480d310bc2734057820a2b3c3738b0700ae035458486ff0dfa2bec58085cb00d22bf42c58af91b525bd458240698e72138c03440d5960e015c0828745072a2b3c1c38b070ece0d043c1834b22c5015e0828acf06822c2c582805716021bf43818b0915f651a4469887d220e163457e4057960a041456786290ce6035457d86ff16120e1caa388d310fa015a06ac105159e1b9c2e58b0b15fe1cec272858d15fa01a62ae969d15c1015ead78ae0802b001c00a8f0500d200041f986690cba112478880dd1d8603ac24a85bf1e31005600a83c500ad02b6010813e80af01a402b80ac81830db40ce40ad80020fcc334865d092a03ac7f680dd1db5015e2d3801580d2001c06a800107e61b5433486df0cd61b8432e813b02ea3c6c00a8f4f01ba03a47638f3f009e026c96480ad01d609bc1388f3d0246125479d8f4706e604e43068f5100ae092495b920309fa100c7ab822108ae3d247a6855906ae0cac2998d0080af3d1c1799205193e0e0c5664015800e05d478d810903ba001c78d8069015a3b1c06d80971e7e09bc09b8f3b246e075400080071e9a0f747ab805700ce00ec79e915903d200543c388430fd24ca4060821282eb001c03481cf02ea3d3a0e7c069000e019406a81ce827701a4003806501aa04ec0f28f4f039f03740748ec71e7e02b4051826f039e4dd20f2c0690276001c0bad5a11ea504ee034800700020fcc0ba81e5015a3b1c06d8f3f04de04dc74782d7026e075409d41e582ea07760038069004a54447a94175800e3c6c03480d50cd61b847a780dd01d23b1c79f92c904e23cf416b8f4706e608847a4832b06ae342a09cc6e10d9e0c5c09c95008277174c2ea85d9182239dc0ee88a122b102b601e85d90bae4bba034c0ad000e01a409d85c30b6a3d4a09dc0e3000e3d3c2e28ff080d302b407180070daa1b7c03485590b1607940ba4069815a001c09d8311084a10d40348f05089316f478a44359ea216f47f9442580020fcc334865d093a16f42dd8f5880d3038406b800700ca01a400085d30baa0f147638f3f1e9a04dc96483dd0a6645642148dc91c8e20e41fd88650acd0f162e385bd1ff90c4605680e3000e05d698f8f4e827702b406b80e30baa175c21a8439097e3b5a056c0071d42169c75c400780d2000406f80d9000e02b4a858e99026e4b2475e8ea502763acc1ee85fd02ea3a74ad48e9f02120c4421487cb29cd0c4609d8eb30a6616a475b429faade22aa0bac0df015a001ca8581371d7a036474c92c91d4a04ec75985fd053e013c7298174853f00042e985d500820a7c5314175815a037c00380d91d324b24752950b026e3af409d8eb30bfa19ac37085d51d3e05d4757837309ce0d5c75882a52b210a7e2ef8ea282eb02b406f800701b23a649648ea52a1604dc75e813b1d6617f4000826d1d46177c2e985d503ae302a056c00701ce0354056912904e2013c04d92c91f863dfc14f8425062205d41e28fd4884b09bc7b3879f2a3a3be2188c0e7015a3c44003912925923dfc1388fc301aa19ac3708f2d06e606a411092d11fa9088604d8220853f039c0568001000e09bc7b3829f0bbe3fbc89492c91efe013c01e809b247a03fc13880650baa1f743f087bb06223c44a428327115e3e9a188cfc3007a112214fc0e7000e09bc0568f6722524b247bf804f007a026c91e80ff04e23f0c032829f1faa0c443ee87e10f761094788844986b63764a868ef905f204c2212c06506565212188c1e900ce07f214fc007015a44a404d80d504430a946ed40ad800e48dc06c80ad044207547698001000e04dc76e826f1d92177c76585fd053e092413786e10d9e09c4a13429f9db23b742e985d51d9e1cac73a422181b202b40ea8ed30002001c09b8edd0ba609bc76485df007a03542ea845f04423b0c91b8ecb0bfa299443c8ecf064e34fa110c45f0442000406c80ad03aa3b4c1ee8007026e3b741378ec90bbe00f406a805102ee21e40468ecf047a3b2c2fe823b106a112423a84de847707a403480670fda1f8c41782152a6a0ce431b42218b5200f405680070ba609bc06c8ec903aa088402884a11da6) (ReplayFast.packedGroup 6 0x1c2c29686b10d5e1cb439782bf058a13340b7805c8a4f14043818527119a46a4469887d06da006492e89ab2bb226c2293c36d0d1a356c92889e30b162772280c8cd23520db434683350a01144646691a906da1a3428845018a02144691d8a388a0323348d4836d0d1a00646ad89a324ba278a1b6c36f0dd21c2c00c89af0d360db491392f88703006438589b086db14041b68041145628344e6875b0d12299c33c851107021c2c1b74511803226bc1d589e687031bd400c89af0d360e049b089f906ee0964a8b450384a21b0a280c01900f201f450682cf06da28ac020875b14ce1bc40828511003226bc01e827f0e6a0ddc90789f889ff1ba437a89ce86db0db4379801913320e8c4f4870b27f6237c3c896c712110db61b684ff13820e1c19b82d31a4e248227fc3a10e2e1bcc00c807b00f201f403f864505a6265ca04890486db1c5c379801906da14c44cd940912190db6379836c88af0b4c1e2442f919e487cb8644258082010c34085f886db1c5c1be96ce86af4a943b7434f8d1a1ac219dd1a90ff10ca68a4847920690c4630b833a85e31bc497c41cf80f600fc021807d0a0213fc1a8909080330ca400c81cf06221d143b3807b008601f43c1834f05e21a243418a0d14ce0fec1a889e7067a45b2178c34f00321d9c0e787450f06095c19483110dd21c2c39c803d00820a0ca8b82bb06ee0bc453391b711b21e540f289e685e301ec01f8041008601f42fa938d0c320d4c4e6834121321cbc7da916d225a0bc41ab434f84ae00640e783110dd21c2c01e804100861a3433a834f0506545c15d837713264d8446a88850d62186431485f5074227921a7c019039e0c4437486890d0638a41948019039e282ca5988cd235249944f243298622073c19480190082010c51583c10c3218a4b358a248623073c1948a2d0de600f4020825706de19d418894b30e92283c1bb935086230dbc00c88cd235249944f441cf8652006401e8041039e0c441a78a2d141e095c9a8836d14ae0ddc1c9893913f613944e7818f073a0b5422b434f86220db4194831103aa073c212834f085e0d0403e807b06a600fc03f89f713e227e4320890d0c5204bc84b442f8032043ca6289de869f075400c803d008227144dd82570d120a0c1b689cd05760d3c4dc44258622100e1c983148623073c00c803d0082010c5468a1104ae4d44344828315120aec18889d5271a0e3453a89fd069f0e74a5b4311803200f412b81cf14221a24020828315121a3415d935106ee55144f541cf86220d3c0ea81cf14de0db420141cf803200f4020842513d2095c1b781cf0d0e0a0c1c9868d06ee0aecaa289ce884b0d3c00c84250dee3ebc4f3442580be58b41b689f8869f075419480192bda28b451289df0dd6043c4f88531137e0ce41d095e714550c461948a31151a1bb400c870b0e7201ec01f803d008601f44f584250a6227541a78311085e40ec8068ea90a061414565442f865228c454684250a620c4403e807b069e275401f80430a4e10bc01f80431f5a11e48b785c122e9149e1948a31151a1094298831100fa01ec1a789d50a4e11e401f893f212616ec84c4527807e010c217c93f21210cd601f804309ea15bc29343298bfa0cd419480190ece01f403f862309661e0c32086270c3e49446eb842e8c4f15b42d191a4885f189c30e862914fe29042178a1c8c4f286c2c58a3a8967010402184b28c47010402184b30bfa0cd400c81d114a20f0452f461f94ea18a454445fd807e010c2c185230ab6075419a80190bfa293452887f71c660e744f945fd807e010c2c185230ab6075471e83350652006423485fd14ce341451d45fd80321bac2fe921b13cd17f66cd8018866b0ca400c83350b06295c5469251143e17f42c58a468bfb356c346836e866b0774523832900320dbc3468d5b14ad0ca601f803d00860ca419a8a0e865300641948435141607543818a110a22281c6eb85fc8c1b1c2c01f80430a4607742ad8a051dde1cb2194c03f007a010c19a86eb0b96006438586090ab615bc19488bd15722832194ca0500321ce48d48861140e13ac93a876d0f460ca44ed4609807e010c2918583140e28446eb86790bfb2814927858b1401175e16982fa8b8f0124983456d807a010c827919508f24682298c2df021912ce381938a83cb0e8419e83d483a329443148a4c8033074400c81e5142610d601f803d00860cd62c08523057b16a424941e583a20064545807d00fe0af40ea8641151e12cc0f282eb151e01ec01f804100fa27b41a783392256425c8bb82f9100a45820f2c1d10032079215ec43503a200645458a8f15221ba425992f911a621f415e871113d90af64eb8105007e010c396872f0ab60cd429386e3057910d60e8801915162a3c54886e909664be4469887d086912ce03d80790082010c03e807f0c3218a4a488a7c886b074400c8a8f2b5e27b20f2c1e513ad0f162e592c0803316442ca898312ba006425981dd12d625cc23584eb11f60f142be887b252e10d2259c5810b0623ec4b9895713120e241e284b28a2319c433c86752d22299a26cc4eb2991134e33a874c89671ba433e9316890f121c4e7833713d1121e19e8341136d11861be965c803300fc02180190a4611842d5925688c300fc02183758d9a1b5c2944019875e00fc02180190da60dd4371852686eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27641688711067a332c19691db27861e8c1ea81630452113c29781cf05820172020c01b002e0df41cd80410dd2043416895c5032d01060218017271a29bc00d95df13d100fe1cf89d8803b14c400b401b802e0754021938d1512075400c89b30586075453a801900f201f403f8641059e07544f5807d0032006c10e89b303a22a44a6a8a870c36083c8984017803a186400c807900fa0b3c00b82f303a201ec020804300fe00fc4ce8a0d0586033c5059491140602ac2c68353141e15d442740cf802e00fc506801d0c52283a00ec017003a00fc506401d803a005c21a81d5007a284401fc01900f201f416781d5057e107201ecf4128d1007600c8017090e10d40ea89b3135e267c4ce86f50d1e0afc1ca81dc802f00742438019002e267c50e869103aa288433e843503a2010402194690586235444286b10c3202ac50f8a152be6524450d401d803201e401e804300fa00fc00e82cf065100762438017143a00fc03c807f08ea137c179807d0d5a15b400e863e807f121c00b8a1d0032267c1618079003201f4167848700f201fc23a84df2299005e179803f0032005c4d784c70d1e07544d9867d086a006c03e80cf11aa221435786190701033e33e9466807f006400b89af098e1a3c4d681d5003226cc55e89b0802f005c179859512f9005e03c807f090e11d426f82f3002e006406781d50036010403e84c7043e00fc7b28f6920ba2624146912f2a92448c167829522490a3633b8297053221cca4f88a4807f0a3400c8079007e01f416782c321110a3621a801900f201f417b828d059e0b0c89e428d80f601f41a9421f8cee10d439b86f50e8e131c33b869d08ce01e403f848708ea137c17980170032033c00d807d11aa233442688850d6a1abc30c829109523b5420d949f25360a3410f90608523131c33b8019003601f41488295293e08747be44878b220bce0e88a8b03aa2a4400c89b5086a51a446a8885299618640208043090e29e4a4882f2890f074400c89b503aa2a44a3488d5110a532c3148a8e886b075400c8041008627544cb89cd0cea1a4416189b7139e13fc24387112bea4cbc4e286192cd5007600c801b003a01fc21a441d872a58ca201c39919fd0e0610e94d486db1a1c3ae42bd841e180a0eac1d507020db415e84b314490af60ea8381149a249415e8a0b03aa00644d5874500f2010403e82cf2486594420e438186da075400c807b00f201f403f83811362240c3208403057a2672201c019135e269c20184b31341100e3148673007e010cb0a882507f606ac8504381870224e41b6803f008614045168403139e04bc15e8ff7141d0af6343801900f200f4020807d0b0a307415e450186da12ce34392168703006403c807d059e1bac1c082c30965133639d865889670db402089310d0e100c9219217139a27e4515834125f910d634f871f0b1a10c49a0438186da075421a85830b0a12cc03e807f0c820e0451583fb141912ce1b68043229110d61b681d503a2007403e807f0c820e0454591510c3a29fc94d84258b22163421843818c5245521b6c1d503a2006403c807d00fe1e044da8a79151e2a2c167864101560b0c3148a350b06454219ac2512d5d09fe1d488ac83a30cd41c081d104fe100c1b6427f803201e403e82cf066a010492141d18702006403c807d059e0cd413f81d1008253f421292430839109613f838129fa0cd40ea95c7080627121c0c27f070249744f44381866a006403c807d059e01041c0924313f50e0613f833511be204caa58403139d0db6385827f13f22734162837f12610cd60e88a8904fe0b0c0e88a8d03a22a2413f836d14ea0cd4a5b436d83a22a2413f804100861a0c9c685f90bea275437386192b9e27aa19ac3ab13d50b1616a9442851f063c4d3427f803226bc00c807900fa0b3c00c81d11366269c1c0868d00f601e401e804100fa01fc343924312060a0c4cd824f2b2d07763448675007a0104021827f2b920aec24c84c52b325c320e8c42503a20a3c19a836d003207744cd8999074e5c1a0eec42506da19d416289d903ba0e0c48442c583a20a3c19a82c4884b0afc14743358dce1bcc378842514490b161b683ab2e0d0afe00c8079007a010403e868904b20af61678282851f0a3c1d1836d057e0af44ed89e92d9652ca15ec1d1057a5c1c1b642bf83a20af41b6868d26fa277a15ec6e90de628b2147c36d003226740e889a1296623348d49265133107761d4850283a300fc01e804303ba148c15e803f00860774291855b03a20db43468041141e1ba43068d9b0c32524450541dd83ba0cd40e8836d0d1a16044898a07140a1c541c4879683bb074438181dd0b02144c50786091415077637381d106da00fc01e80410086148c0ee855b051e264c1bb82bf141e30749a842bf8e06366c21a8a0a851f0db446691a9297a0db4346923b148d07461b681d1051e1b9cb86428f83a20db4346828f1ab65c343748a56851f0cd497c86e9148d07461b688cd2352074437386b7066a48b41d182be83a312cc0e888cd23520a3c19a82bf24ba278cb7d836c857f0db434680191346356c4d3428f919a46a446a8885110e0db433a868d0e7200640828997138a273c314922503e61ac43578477051e30da0e8c5010e06149c469887d11aa221427e836d0cea1a3400c8033134e295c477851103a2) (ReplayFast.packedGroup 6 0x26bc06a49b18e82175438f91e7135f0c144b949ad849622ba4d5c1b5203d269e8859029035e431a4d1c3cb2309268632e866b050d0c1e0be9207060e03524cfc3b103350d765548aa715462a7c1ae8aac933b44748be81b32151199e32f93a085cb196c333419985ca06640da81b320210b9684282e52051266e9a5860a886f27445ac427988aa10da133c26704f125ce0be93148c171d04a6a929b12e6182a159c703291909ee35282b284d309ec134499982ee550a3d5c1650f55265e37a899292fb118c93b41f1aad607c44be49899312303c3108c0a932b1b3c35849898c523502330c66121a9260e12587ba92fb1764372497387d610c24b5c053047a02324b1c25d075e0ae24aec1cd0ab1255e07180d720e122be02788ae92a707a493d494f929e254c07180dd2005254e81380d720ad253e06f80e701b240124a1c6750dd248d2419c2bb0ee20f441e6910884bf097c88682b28f7718fc691808c8a5304040a643eda6b210c41f685288d87012436143fda2420f448c040c7809a031a006c16528f61eac3dd800d10660ff249fc533147d24e67408dfa8933197433484989263070c9d8492b83de482a10ec2a3047a0872408c3e7036a204219fc33f065e058c3984927835a06bc80543e7a03a0f9a461cb9311862a62492c1a7034a404a490c2a926f1002622280089227043c5af490982162bd2481c2df12122b8448183a1121b16545854909920616541cc839d15e9240e48183991531240e16f8a9a9203238c274c677110a211c23d84e90d5d23ee37d93e091ef174c341866e91eb1a8c9e5441382265002106c415082613f423a820c91e704149c346b78712388c46686b691e3185c63948ef9ffe1ab43de48ed8e3a2bd21b3c18f06cd23aeb2981489193443c84e81a521c1231e0c78bb89187063c5ce48c19f522efa457c0ef0119130e23686a1098521ae16a886a915b1bdc37d8cec9143198432d92a6911f063cb7e432d8e2e0cb243cd5552aae0682435ccaf05a6340a258c2a9096219ba3e7c7f906961f3a1c7c10505be0e3cac74869870a5512432c37f0589218637695ca86c709441d4836286bf0b541bc835e90ab1b9429083f30001213e1d0871706fa0b64425c31f2b722334a5048438df60b54686482585aa0f1240cc39d245646e49f4480fa87633ac37d8e26900b0c5c170821c8903027c24047e9806a038493c47e1809256c422093048ad703b4a0a407b82c615ac965807a8fbb0e84864889689a3039c398872d057e13420dcc7a5025e06e235bc74d0e96190c35b87968a4b049429247d98a860714afb43618d920d823d9d64d2c7d10760fa841c8c0f181c8ef45fd8bfa1ecc10847d588b2137a3e6c37d073a48ac46f88130f221d2c35e88c08cdb131c33647cb87364b523dec8b724824bc21fac68304b20e349f2820707ea58a23dcc2970bf91ed638c84230d2a11ac275884b094d005e00b8c9689bb005c26e40fb802e03ea3d4c01710f11e7600b91d287df005c1f7475f802e4ae23a3c01724911cd600b925e8dc7005c8fb4031802e00c2046c01701191b0e0b18f8e8c8f1a6c32343ab987a0eac1d48d088d631b7c52e80008d4f56bc24388bc8c07180c92094d88d3b54ac3af4693802e117c94c467182c20522336c67d1875199639d8ca4826f05f409b43678e2a0d9a2f0c0390bc1196633d967483f719cc0fd435d8dd60d72328c68d1e45191e38a8e4a8c8b1c44665463d8e763482313c6f32dd913fe33984fe80ff131c03f440d8e861032311c67913dd184633286108c3f1bd46a3460d8dda4ed2285c6f70a1512ce37d84b286a71bac1a9401182ba00420eac0f103a902de21e80b68c13089cabf45fd81b240222b7c58524fd15b63468e2c8a63035c5194527820a4aa218bc105062d0c76082831c8a271af4b7945118dde5a72281c3992bf9140611793ce87e300bc1f844ff8d164a0a27cd58923f112ee3478a60896b0b545a944b385aa50d2254c6fb27bd127639d8650890f1bbca6644358dd2230a20ec6eb29611026b34965a87031c2caf243538e16579a194c6eb2bd10c7e1d095f08027058c009413187325262059c6772cb1006e00b846304964ae2008c1010261002623c95a30f4e02cc004801100350bfe082953c832f11e40cb41278d061c0c207875b03ea080c17f80b9024d0c561c884fa8173005c20784f924be492405c849c85e752f4970922485831b343688558857f05b40b587308533130425d866e852b0694a9f42918a864e7206ac17d01aa04da147c0d927050a360bd933e843f00d4071879a83bb07a4a9a861d0429075625a80cc83a30214041863e839f1c3c34784230c4217fc44784a68193032435383ad2659065e06f8408821b1a3c442884d098e4d6a067c87d10121c4419c95af065a18649fe407f88ce1a3c253407d82de03a402e407b82c6052a03cc819252e1e4c46c857d0c8e1d32021d4990083206c18f403f802e01449674033864a33a200ec6f3261a585a00dc03b08f2111499c40198b2210c200bc0190066006c00b89aa8037007400c80331336266416c803f00360df433c86f126ae0a3c4804017802e010c9c6403f803a0064019899b07322662019c01d008200fc020801d0086005c9c689f700360c541bb91b711b21e54469887d101223344fd86f10b9623ac39b8033021a)) (q (ReplayFast.packedGroup 6 0xc437f839480630db41ca402fa1e642ac0d5904c8033028400c817d28ae02842d5802f0ba6198c36a853f04f61dfc0e985d30baa2624800402f8032146c28c802f0e3e00c44be87b4806300bc3bd87790db20064050811300621654a2880c08063028400c817d022604fc2d487c50b561d049bb96f904e6268a017c0a10032143c2ca802f0a4e0672017c0192662028200cc5a10b5602840a980a9003200bc2ca89b9253a4e4434f89b727ae118c5b989bd01d600c40ce818328c900be0a9801913721c7c34f85ab253a26dc9eb8591014202a404e8741023e099447b84730c2200bc905411f82a60064ab280a10b5616544dc929d272216b418b40318d061c7c34f809d0e8251742f5820304d2047c0d1803107de12e41d783f0803302840a98595015226540cc835d0e3e50042318741005a047c381801904f506660a980a1015216ac4ca809d28a6020c0e893d7253a1a7c38f87030d06229a0a9c5a102a616a42c88595014202a42d58689133606741ba89a3030709c445a89b482a716ac05080a90b52514c07a89a281d71a248fe819c815316540cc80a10b561d042c885a90b424914a3984932ab20fcc22d800101d60d74acf85e90bce02a494e40eb8b22165405092452ab21684075929b0b562322075c5910b2a02842d481990b42124c1f9845b0b5606742d692f7266a15d40c1815306d60ebc4da80ea82a7156c2fa92eb02a645d2054c71f0152229a13dc4632b3d06660cc80a1041b16540ce41998b4216b42ca85910142156caeb92452ab208341b583af2ba20664334420d8b2a16842d685910b564a742ad96b50cd1054e1e4911e81d727343b883d101d504de06c80df200d028605085910b2a16a42d0820d02fa10143bd813708c6530c1ae8575133e124c330944b02a61d040be84630aea146c2878973060e149c3ad959f076a480413d41378e8204dc28c851b0a1e4bdc24a87410dca25cc17085ab1192535490589a2826f271409b44058b2a08342d084050141105628c9170880b16ac94e835d02fa10142ba814708b64efc4644405a53a0dd697b88c886bb118c4dc863f048e561210ccaad15422a6402f8a9a841b08342c885950b4216a42d680a10b56273c4db8375080a4d2c34293350c82266a106c35d0ef608342d085a90b5a16542c880a10b56156c2b98571139e49ac5568aaf15462a7c3748ac31552267c10c915302a603d44b594d4843323fc16180bb2b1a2a5404682190c210d762c885950b4216a42d680a10b564a741ae8375939e27221aec5ab253a156c1ba840f139e0d72106c5ab014216a42d0849308b616442d6820d082a27442fb441589261a1499a849b08de10522fbc5950b2210122facaaf154a2a8454f86f3235613948f04405955e2a945508449153d0836249935908b616ac202840f133e567c4e88437209e4484856820d21e91456344826b0cdd119623695a686eb587c1ba877e87db06c481043cf86560c9c8b4425ba18242ec19190bc849b08ac89b415381ea260a075c9cd22820f3c8a140a187da16ac2d094e50142165445140a18b4216a42ca85910b5a09341f685ab0e82269c07589b72a6226ec05e8029004a55640a980a10cb6198c34f877d0ef204dc4dc89d51022267413785f51311028605e80a104b61d0447b93d713464a6c13a89891ff658aa126c5a10b2a0fb42d58761049a228a152c2a523690c5e419877121fe0f3c8a0424d8ae215cc2d685ab07da165412684652a0e03d4137827504ca54a43d48983004a054c28a86cf0dc21ac418b813e8a2b16542c885ad0ae615c412685ab07da1d843a084652a0e03d4137827504ca0accb15860b0efa4fac4d989890f5245e485f90df11864582126c5a907da16ac4d18515049a506c3dd45159066454a232c9ab223d0fb62ad83ed02fa119428a85750b2216542d685a12696118c22d8271028e041418985f713ad1456232857107da143c28d89b1237e09c42d685910b2a14542ad89d913af19a44c489d693b3143c28d89b12c0d275e88e90f1034e412a464c989234911961f6817d08ca118c2ba85190a36143c23189b10c7e091c4d887b5a71618e2232c5ab0b5216844d143ed8b4216ac2d483ed0b5a11944eb93350ab616542c888c887db11942d5855b0b5a16442ca857113ae1bfc99a83ed268e09c43da49d78b5611942d682710b2a2744451caad154a2a7455192d3155d11962d485ad0b2a16449ce88a30b561192451c5ab253a228ca25855b0f6b2744334ca9f0cd22a9455187b51551268e8cf91530d5a4692464c8c913aa2a945508a9d26562a9a464c271044219a2232d19f0cd25b4c23248a39022452c4d19114902319a484588c9223e41d487990ab21860a5c4514221902208824ead0eb214a069488a49d19022447a4e7d0ab223e069487949cda3d643fa4e4caa915462a8454f95871559271673d8494934f269c4d5c9ab207e069c86e49ab835226aa4cfd359081e4d1a334ca9f098e2a7224ac65d0cd21252453c741023e267c453499ba536266c9ac866093831ba455f49bf835a431a4dbc08b136d26f603b80730ae926ee22d84110aea00a4a3c49b988c618fc4dbc0870ae9230e19288c2936b51ac9f38574924f0f2c8b2426384e6098a408d2e720fa069c80843e78cea13620dbc81107ce249c0db907893670dec1c48bbc935f) (ReplayFast.packedGroup 6 0x94c3c3863303d5067e1ce8819185e067c616427f84fe315247bcc6518f6321430b899c91870ea41288583091e22dc385836310ca063c65f89b1196922de1d48bf3238e237c0c788132a96338235cc8b70cee22e426386b89173571c66248b7ab8e32e235cc1ed114a5a4a355c70b1031189635c86aa84ff189497888df2496204c4ce8c5704fe32d244cc7152521010e0c7804288ef11dc3064367873a0d9a021c3990085128e1cc84a290c30e640c789948e5b37847388c9b2cae13ac39641378b2604da396c81b14e51c661d18c348d8f1c2c38a8d888d6f1c5427586b689471ba425146c586f61afe30b95d511ed0c6e18d839d00f222e4908836083a3074472e46ab8d8a1afc36386530af91a5665a89c319c21d6c9b18203017118f61c484948c4b1c546da91c518a518062ae84e310c117fe6d4921f27d914ee1d488c2826f165409b4535a4960f7a297c9b70261132e275818f2c790cd6275833489770e244dc44a787be083c4e944a385b214bc383441f80f204c21f7c5cd0e6e19d437486210e1a264c4a188d511a62244442887d0c0217fc35796470e5a08a420f84cb094605bc3cd889900ba1fb4128825300be084212ac4230d2a1c642e684eb08d6267443b8875109a224443184af094e12ec45b85350a761aac26486252b5a18f41f787af04aa030a4dcc79311ae4fb242ad1c9297904de09b8854914f395c0858d3290ab21546c68e451cb20e0c72a8d33114e472c09848559372390c6fa86991b1634c41d3871710aa48aa4dcc9b91c7e361c6f88383092926e633a89b91b02493c6b149b9870626e424a8e41137b043c69549b98706344c6f783a70e2e063c4dc49bba4ca340209bc1371376383c6d98e73133a21ec94b8e7c83db472c1cd967f03d926ee16e89bb1ae236b433a84d91b3126ee16e8797137639b41b786e90e9126ee33a84d90bef17dc73847979c1a042c68f4137826e1e5c6b78dab1b5e52f446f924b07be365a3cbc37b0c2e31cc71b8e6e826f04dc3cb86750d1a3e8491d47979ad6364c1c48796826f0e741c18715277604dc6fc87cd8d321f3209bc137245926e633a868d245a4d8446f86bd1dc126de40d899c936319dca2348b38c3218a497b8e6084831a3c33a84c7016607ec35783f31cc21864120464f89d6063c327899c81731a2405c42ed90fa1bbc339862905da0f12453c8cd09a51e5e38a86990f2d184633a84d309b2233468f91a92df514be8e893cd0a5e201c3224587a52a1af4743421b8b0e1bfc2ea861108e2086c3a39207114d1f2e16c833d0f951d265a68748819f0b4c067436186c258823a4c18f2b821d223a7c4eb13624792292c4e10a4a0bf21fcc33707f11d263a488cd10e2063c2bd85790cae1b243a744ed8b9e13b445949b59a964f924d8c7932ddd175e19e83850dde175a4d7c67727464e4a27bc4f72729199647088df267a19924d5d26506760ed2086c67702191b7627186dc933f13ac329889e8c9f0b5437786528a1b063c327850c8ca71cf4329499d831e345a42ad1b902610cb636a885485970b64165832c933718844a1436387525bdc1b1499589d6010a4c1c82522fd14ae1cd852a8dbb1bec36e497da22a43ac0d3904492e754347a34927804a02f40c14925858621a20dcc2d503724fa2489c39116b523de1ce906b0edd230e46194d891930e748f648c3a3720d8a40ac81522fd0c7e18f8337256504de33a940e81af04dc06b905a916b1b3c36f8f8d0001126600083f30931229e39a926091470d0419b8ba490ab1b3c37086df10a907560ea80292aed105e192867081531a0c054408b8832105c045953890d7468c8618533233120ce2358ac8904b447c0da904c902b447c0d990aa902330843eacba3074e2ee23ddd2551b391ed670c8d3300be395a2b8cb090ae22d82397c70b158a1cba3bec6eb0e5d17e62fc8c228ef31a349234771a172444c29991188dbb0b541bc96aa8db33344a628e408d631cf441246698d1a5bf2331cbaf176a0fec5d546618de6264a30ed3e503a64dda305caa7155a187455445e78bce2d8a294c52927d117e67058bbc8bd317a41b745f79a7a042c6cc45f586de36b40858d488bd73d540d38eba8bd32c144898aee8ae32bcc5b24409881215c488245e796662c2c02f8af48ae71c2c1ce82d528c246ba2b8c409124e44fa29fc53f21fa0384814453f81ca037c8194529902a1ff455d451b831e1eca287c39d07462da224dc3a316f1125692691c10e95122e19b87dc88e70e741d18c4a88df0b4c2544405a206299214bc2a3059d0a4e9768293052e418a1dfcb2516422be40878ae486d30da41df43f18662308a183caad15622a6c0878a9881ab0c1c06a400981c600220bdc17b1f710c1e369830687df1cecb4643ed85d621aa146c11505190f46113944c876b0e149fa415381e6054a1d5c15d0a510c8636483208007058c00143a5a69a137a0eec22d03b90dd61c58d2686d71bd46ee435d8d162af2183c6dd0dc226ba13dc703294509ce1d582731b620e946a642738756326a134d35d128d07460878d348347068c87541ab8356074484281a920f907460d581b3137d06ae84d910b034a43720d1d0d30d5a43c20ccd2330d69060e88f904d034e43ca0a9d4e92925047e99a86391345030624587d48153080c2fc40a1a05624941f6907e813b))) (q (q (ReplayFast.packedGroup 6 0x35b46b2923b09d6238c47088df110e492c90a8d51156e067c1c98caa833f21f4176859b2982359a018c595026e00c40cf81b9891e16944e5419f833e50740dc8df71c32395c7228cd9149e1274b3b812f10ea216c3fe85090e4e12ca0dcc27f07520dec10d818f2cee21d443d87fd0fa64a5c0dc82508437339473882d506c5067e0cf835f04361b640c796770f26239416d8da919a90b6e43d92970fa621d43fe837f0371086e34c8310833f1c540cf836709c60b6c464821a86cf32ec66381898d32062216dcce1021e328a0cfc19f06fe0b541b386fb076e101c38a839d05b65362203d4c51bf50ede38a818f133d0d9e16a83671c39086e1ec8cbe833f086c3da837b033d0d8e1a088030f4909fe6678e391c4237b41bf827e84a304c4654421b8d1a094410d831103121b62188c1891c21086e3468311111e086c08794c51945086e10d8ce086231c543468363133a1e4c472831086c71a3470f8cc706f60e7416a94e10ff2207c203425186be0dec128435f9bca32f46f983571bdd0c461ce922a85b71b7446f421b86fe0e744214031826e00c42fa83b704350b360878d3684370dbc385837b04361a641ce922b11c2237c47387fd24961e542038cdf133a334a10dcdf91be233041ce850c806304dc2c18031091e160c9cf8377114e067e3cb85f7033e042c387864f1951067e4ce887b252e04c46a6418d90fe591a018c137076e00c20c4c18f08d61b12018c1370b061bfc0c480312a9d062609b819f0b0616ac346939f06ee06241b184730d2a26f20c4d39f06ee1a3438a82510ed2238446f88e70ffa492c3ca899d06220e7434687150ed2237c925899d1026238c426939f06ee0a2c6708a5914aa20641af818d0312195c12982db1b9e086c731842311de180c3de8827095e21a411685fc8437338452d939f06ee1bfc39f88f504360d2c69c86d7066e14843ee8483059911ce34a8e4086c737bc6f98cbd031e1aaa188c10f080e328a16dd2f111c622144268715098e01fc439863b08420b2498480c284a31a34128888f1d0109464788dfa83d7131c274419f833e07ac12882db18d2322463a81ed2cee063c43a887b0ffa1f4c94b837b0372272c61942db85b6320c1b18311235611dc08284732b6a0ddc30b447399060c4434c8c5908e6226463c4477985a0f661bd88f086230dec188436386fe0c441b191aa86230e74188436389ca063c175837f05aa1bec329870b06c50b6e62e8c6d18d626743c988e5293a5362128c1eb033e094416d8e3503da11dc2c28cdd24720ddc1d4839b0a360f6467243a99bee0ea46ff447783da38d41bd84ed2ca221b41ecc12f0df64a04ace43a99c1a3314387849c85b707ac0cf83d90d360ea4128836f0e164fec46f924b08ee59dc71f837b05b511deacb8e1c87b30ea46f88df906f64ee21abc70b09390b6e376870b021e0ea4271853b0aba53640c6818911c2237c42d88632d564344b3390a30a6e14e416d812b084223aa0f6c0ab1c6907ae0cf856d03da07ac1ab8c7f1936322463a870f093a30cc08287fa86af1a141ab837b031e15b447b870b2b2e195c35f436398f630c438a82d5133d0d5e6368c8518ee31842ae92f11b362384640885b10fa0cd637e918883d707ac1bd8585066a0d8c1ab839b0ff6571c08284ca86c7094439e8ded1c3211ac4ce887710f630dc94b8e2b09f60ddcb2b43359c4239c43fd95c7020a33920f5c33503d6063c1bd852a83d716141bd83a904a251243b5885703d61c2c1b1886505860f640d290d1091e334219ac5851c2e0cd41bd91c4866b21942478cc683db067c0f6833518fe316c64d8c8918ea1c3c376855d093a4d3c9898c332d46324219ac56d066a11dc266846922b621dc3c9884711ca157c2638659297a13a4647455fadf6317a266cc8518c21fd423384c71b522404640447798ba31b463584672c0107b62b6847706f607b223bc37b075209442b682c328921dac1ec8857114a133433b9447299e158435a8dfb1bce11dc6f744cd899a157c6e78dc70c020d8a2b0c18f08d2189440b455f831e14ae1b183a904a2191c3d98df2899b37046dd818f06c507b62768677058614ac26381ed114a1acc30c81ed108a0944acd83f326061334b2886591cc1133671084cd1c5514ae6ff96511bd90cd662b888f18a90c4662f93b918c1067e2c1819f06f60dbc1888e0919323954736846b06690c461bd870b0a56318c1888c828a57094434d88652b2e123c66f433587360cd20cfc583033e2adc1bb852b0ac231a463f855f1935158655b83770b060d5cae3839b091e132e12888b919ca132c66c435784a2383472b8e712cc60d5a295cab706ee15b429588f7091e158234ac18f08d61afa2b0c39d03e6238446f88e70ffa492c3ca8407185a31cc6174407873a1c2c16a86ef0682101c40c452b956e0ddc23a856d04a20ea43b588bd03d61c2c1b188652886063c35e870b091e1a54a7e8cda83d7123c45b419f8b060dec0cf81eb0a5631a463f855f99121c3c327848f186514ae2c1852a899b172c266452b891e1ae2276c2511b7237446e5818f06af13ac235852a84ff1c3c32741eb8e5a395a0cfc56d0b06230c47b848f0e161cf413f8677033e063c0c6818918ee31844d289a9185e0e7497884c708ce0b5437783410ae6511c31d88e109da0e041ab85610abe) (ReplayFast.packedGroup 6 0x1a1c17286670cdd0d9e19e8ca084cb09942424363866e0d04692435f86f60e2465841278e361a5c09343598e160d0416a839d29c24aca13cc09d0ec1043634f871f021902fe13c80be866b431494993ec86431c2c374842e83a307446c742cd859a364a188c3412d6d0906018824100790bb687e90d3034e40ca14ed095220a06c481e42418482097694681d30e2509068e183910b4a074c5ad86d32d3d083e2c1939e83f7188419e839f0b0d04a619e812883770ea4651833d19c100f62c9803c82530e7c1ea4127841e0e7c1698337053900f62ca803c817f4a8421c403d806202fc01e8129075a06ec9bb8e931cb2383c67d81fb1bc60e142758a930e76353c38e82d3048221d43fe8457076a3a1471d85811d2a1bbc093424186ce39620fdc68f08d613ac145873b242a131c33b887710ea232c423884d0ffa02cc03f84ab087a108429887af1062353c38e8457076a10020ddc031025200f405f81bb05be22ec0c381fb06be37d20fdc129006202fc01e81bb05be22ec0c384eb10660b7c19a41bb807a02fc0dd80bf007a00c4094878314a61c5427583ad1986381c34696fb2dfa58040c38469117636dc1688d1d0cca0e846f58581231904a601e80bf006204a40fd8e0f1d2639641ef887510fa0fd47428d4f06523a520fdd71103f637d463e83a30ede237c92594eb0ad107eeb8889b4825300f405f87830252383c64e8cfb1cb20f7c43b8875110a1ff41b18de303f638ec1da8d4e83f7160464e8e93058633ec74a834122ea2acc8a94129807a02fc09481bb9bea335c1c282ec825302fc01e971107865c446618c671c0e0b0c4348d1c807b00c401e8359006202fc01e824104ba33646fb8a4b14920e2437a846b1cae0d049f688d3119a235c46c87fd10fa21c43e8879503f606ec0c388bb05a234cc17d82fd2b5e4f0c09481a5089e08cc1ed805d0592395212ec25d07be1e4c46b93ad19ea33e4158c6e92e1909fe1c484d884bb33141c58e0d0e1e0d049f688d310fa166c8838ded1c1218a470186830e0617cc68f4241817e18f435b8cbd275a23348d48d13074246ec6f8403d8062187401e41eb87124fb20c5cd790ad100f605f818b03d633646fb8c7f1caa51a446987fd11aa221437a866d1b9600f430c81fb1c324bdc72b95f31c9907ee1da8d3283d707ac6628cf507120f9a0f5c74f18d238241c582b0831702fc35b863d197a317c37a8321281102fe018818b0c3a390c6fe81eb075a097467183851a7639cc1d080bf1cd507ae6718e731bfa1a646438d3b1ce62494735419f870a11ba0c5c0310c3a062c6728e45033e34f438e82d3066e0dd47108e711cda187c45981fa833f33946ff8dd10e02234c3fe8d3d076a388446a8885108e39c41208e6c83171e0c0cf81eb072e0e2418888df0f2209fc0c58cde84ff09fc188c69925e20c4491541eb83d6334469583a1076d07ae0f5819f07124bc446f8791236e0fb44e18cdb19464f741d08cc722f61604381840f0eb602a413b80b9250a124a1f6c27f25e10ede1a5916907530d049cb41eb8712067c34c81eb19a2371c38088cd2352498c695419f9bf232fc37a96c7119a46a40cf436787be383a1b1cd911d250d7e69788971a610cd645d81871bea13ac2bc879311ca225c68e43218e2e344a188c7171a550bb669881e388d60cdc16988970916238446f87fd249615dc35d82fd034a15a20ddc3410afa1b04364859b235e0bec17e844f046604a402e81e3037603841ed42b187f2184213fcd4311bd02fe97888e11012238c42687150d32551496c82bb04160ac41578e65017e1ef421186ad095907ee993859a83d74bc446f879109a637320cfd2651a29062e34686750c3e2b046704137870a35a2018c5930061010640c93e90d820102018c595006204dc6d68137033e00c40c581eb03f6358c6c48251a356086e3c988e51b5107ee018819f026e062c5298d6a83d7062c6b98a531ac1062e6c08d7506de1bb42ae921b1a0d04de0cf8031026e062c6b88db11b1a35fc2718d9923ca21d442d887d0c1a0fcc2ae870f11ba2ae430c93031b3d062e018819f03d6062c6b18d731b1221548d5418b89d61b1c346923b11be492c8f2868d2476237c92588e110fa218c42d84eb1ac235b4376855d220e428c46e889f0c1a5b44951844307ba18840c5832083d700c409b819f03d636046b2868525e2238442d887d1aea36542ae8d9b066a363a0f5c1370062067c3468d6503f635cc6aa8d8908ce1fd46c181eb11c626ea0fdc68d25e2238c470888710fa07ec2338d751b2a529c0f58d8e83f7354c6ae821b220d067e018819f1ad636b46c386990e2a1da446f924b07be364a0cfc1370062067c12881fb04fe36c42358ab71b1a1c3c275839305da32ca13fc137156e1a3c01886c70ed2238443e827f1b120c442cd839319590c4630c862925ee360a176c73b269220dc43e82ed0b3653046cf427f88d61a3cb0041fb88d61a3c13f8db11abe363426383df10ee221427481fb1b3d09fe235868f0d8e1da44719601110a11ac3478d551b12131c0fd84e91b0509460cf868f0b061bfc6cc8d811b2a48ec36388e311c21ff443e82511aae2adc1c98ab706ee27d465786ef07da166c09386291b1d094644281fb1b1e19fc27d83931a060ddc2f98cae84370cf467e419f9ae2358c38a868d0e72)) (q (ReplayFast.packedGroup 6 0xf203fc07f183e01fc555807f180601fc1b786e903522f241c4858d158e2fda0d4c07f06de06a46108bf70c7a162c5ec41a99bae4b4c6ef407f80fe2abc55284e9155a2a742c692d31545043658a81a916c501fe03f8c0700fe308c0f08bcd08d216442c68bdd05ae04345fd41e1979a11a433b8c230f06309c26e868d0e16162c3b482d711c6237c88b88472496078423e418d831a124a03fc67504fe14ac60286e92e1a23544268891110a2f1c2c8858d17aa138c5f8807f0fe2186420d929b180109fe13f85a5067d124e3868492867f1ba4b8688cd235221c446a88470cea52f426385910b1a149c234833f0a6215ea263cbcf0a1211a42c5857b17be131c298d117034e29ea13fc6750a6216442c68bf904fe2f6a298cbcb0352309223ec47d29e615ea086c3df039e21dc0868c1889bb309c34684dc8a5730141908c088a4f2f2c5e289c117810cfe2c8833f098e4b4cac9451ba49e06a458641b3831e06ca284cbfd1812309c4d78bce89db2d2458b8d5b167913a65528a9d155e06a455844e3978e58645ea44dd980e2fec6ad8bcc89332b9c0878afa89271a2cb80445f81562fb2217c0ab175d10162798af487fb02ac5f54373873a2b821adca97070e2aba1acd265172d0ce6612833917510cfe5e584c717b50cb65dd83a717490c76385871517f10c6e1ce8a9a85af2f742638bcc848b1a3434c8b1e845b0e24a1b422781562cca0f8c0ab17dd06d61bc835883670df418d40158b02005206bc0af01ad06b61bc8572801f1a4400741a9a45e3614467417b8e220cfa0b8c1630fc1028e22086c2802b1a0426e400f8736484a003cb1507f62d42000c2d7000e00042d58ffc800f003c00085d50ba618e47fd86db065a001c6d38782801f3ff4000c00f0b72003c00085bf25e610bc02a805300a217547fc8f19220624fc7f4400f800210bc02a80530b4a16842d180151cf2028c20290011fa609bc0078ad68147168c000842f0b4a168400a8e7900aa014c1368404802b4bcc217805500a2174c2ea8a4314d62a0492a8dd2801303f422f87a88003168c2d08000800f174c2ea8e2f02e1000616b85a70002001c29b81f08003169400384990012162427e88b509da00542938001007619ac32e85d50bb22684a8191ff09d2028ca6194d1045a2b5c9578ff4814713a427680150a4e000401d84e32986534411692ae801f3d640da8ebe800f1694003400d93662abc1be8a9a800f0024003879f298653e47ac8fd303523cda003c0090cd61b842e985d5116a028c1ad81ad06e6162423a80070c7209bc18e889b1dd22b5456784610a55001e1ad81ad1cd2001c1ad85270002455ca5c800f15ae3fd47ab8eff001a3cd2051c0090b4a005428d85270cd61b8432e85d50bb2028c137831d298605ec77491ff29a2339c2988adb1eae06cc77f417b84921b8413786cf284d028e45a800107e6174c2ea86391cf2028c78081718ba6175471240a38baa174c31c83fd1f2d00262d2852702f612640f8853904da14ec28480090146253c2c484fd044e05c4aa1852d0aa60914000803b1ff23dbc9928fb6844f09b491b84e90a4e000401d85d30baa18e4a6892d7255e3fe2004c17b03e214e429d84990b1213f491b826d0a12124c0008ff11d7e089c004453b849250b229cc555061614e20f8c4990a7505ee0bd81f08aab174c2ea86391cf253441b7417b8ba6175413886391cf20dbca68830b284605ea0f8c53b04e211d428d852700020fcc2e985d50c7239e41b794d103e2455c0078555009629a47ad8f848aab17542e986391cf2001c000803b00de214c26a8ff08a7722d42c440ad80e602b2295c0011ec2177c7e7422d8a5608e41168f728a573ecc1158f84880b00041f985d30baa406c202430981fe0552122c52b25923dea006c505001907c600083f30daa1b7c36d85d30d9e091418481f08a7319ac32e89c70505055e2a98156800f001c7a780e91e7d14de8fd93b2844f3dbc1138f868a633d842f08f7689db4e1427645098a121f6c7a8452b809a011c7694527800211142238fea8a37546ca8f450d87422b9a271c4e31ea114260b7816d1e8513b67a881631e0913a602580491e11138e75b81b51f8d06b64b9950d1e3606b477344d38b1e00c2266c3b703cd132e0108073028110be03b939a864b15542a6852684b7096c192842e896715549d944af834e40c2256c3b709091276209881489273afc7ac81a71e6d122e3858e1a8907120c1928323202a42bc0d390b48907120c193902f21f2069c866448591462df419e8b8c890742dc80b81a721610ea63d090d684fb12dc943409f84fa027c1d44481831e2eea1e7d139079e4302068c0d30caa0342015c0270056184c05e44779776063c60242a985520a62239cbab021e2e52237c98906de2e8c610810f1771119e38594db0e61115e2c286852c5d10e61b78d451a9110be195913488430a4c8a39133053641921f4c441088e463a126c2390499099607a82648277156409d852084cb0994b1543a989060fa21b3c0f7090109ce1d482730c5630fc0858c5084fb09ac13e866e86c70d8c1b38ccc800701240014407a21e069c82043eda08e069c88c43e7806e00e484043c387421c5c9619262876f163c12042e585ae0b921d4c39d0e310d7e1c2835e873f18843148c8a86eb112c02e42e584b2) (ReplayFast.packedGroup 6 0x49e43e3814e85eb10f4220906d0a3241ca070c44b2905031e039802105d617bc82f80c704ee41a417a8550818f0bac01185ef20be17f40298051068a418c115905302c20154837800b200e00d4300905107560bd43e3906904da145c07087e9018e10f483b85ed20d917be17585ee8c030bac05645fd80a2414c02a906f0a6641cc2d090748bdf01cc01085ee8beb0b3c28b45c784560c9c2e3453d889605bc3cd44bd897a4d620dec5490a7a050a08cc119037a4e3a28bd1530a2e16848a745178a2e454c2f8c55b03e1145e2d39152826b040428b82f7026917666548ccf09e633e22e9c6a50efd15a660b805f17cd0d16831832720a5047608e920884eb08f42e9426584ea099215fcd7b0ad102de15f834507ad016e21f847900b602da01ec5a70b4200f20acc11d02b117561be86608a4b06b42ad82d506f25b043fe86ef06821494b6144e98dd21c2cb6440cf819e208a19ac37d0669034e9bc84e901a5174ea2f88048b73063c87945878b061bfc2d5836c873f0e7c92a8c930c5232521cfcc8f073e3232187d26109f60c3a2bfcb7b058630822b0c5a103e115565af8b39165a34b45a2425d96160e6457a41f183e2165410cc25d007a16142c1821916962d143468aeb16522c445a386ed07420cf4b6e838108ce2d0430c86210aba19fc37e8b430be22cd212ec1f10b2a0972274c0a70561097612e8219007a15842c285830bd212642aa84e88aef2b6c0858acc80d31864310806889d313a457b456184ba086401e85830bcd09762d281f104ba00f22aac4dd0ef108661db81f1807a07c42b082190b06134210cc5550b0608622aac5850b0615dc5d58555178515de3c085830aee13942bf818f22b6010c16d89cb16f915fe2c187810aee16144e58b7f0df616345c98bb1076a0cdc169871d0f9d15de5d7858d173221845f04555972a017c5e545318f0215a20f8c03d0b06158410c85a503e2160c2988bb317c6272c5c394c5180914c62c1858503e215dc2988bc917720dbc8ad839d06f61c2c3c9964f11ca57ba298c19d0a6216142c18bab0aaa2eea2bbcbe917d62ebc346870b031e20644e58b848a630e740c7853083e32ac42c2858303e22f3c6048bef177e23048ad82db13962e422b9d2a503e515b65998405880a2d8a2b0c5a50ac115a61c8855e8ac300f41c885850abf525434382590e2658a434e82858106090c14245558d1a1c2ca5e91c908d2491c2bd854f831e2eba2a5caad1546128c54c453b977a308c4688bec8a734a1c258c2ad096114de46f879103d514c61dc90e48553063c5de400180020aa2192c00106490d9e0008366813f000404f426580020992295c0012629035600080d48a2b000428a40eb800203aa131c00104c5099e000826684bf000412f44b1800212c214cc00105311036000840c8a4f0004939449f8002127a0a1c0010285146e000854e823b000408e45098002525a271c00128e1131e0009206867f00042a542b1800219ba03fc0010dc900f62d1807f007a0ac45a4833f0b2a2a9219fc58116522d2c27184c7119a46a45528593067d131e9bd93d116820e1c1fa8ad2856300f415884c7261d13b600693d0898f0ac401e807f0b2216542c08aa1153e189c33a8aaa856300f403f82b10b02131c59842b180fe00f415884ed09ca4dcc6968b3b0b1e2ab2276c58109da2bec1be84951542164c58d44ed8b022cbc6eb8b270b162c6c2ff924f070e19e456883f516550ac603f8581007a2ccc27286f30561126624c8b2e898f2d845b28b5d297a237c92591ab1646164c55742b185624dcc26391b085632ac45af85930cea2ad45909373164900f601e85950562301c158803d00fe16042c68bf117c62e741c486f3180a1574ade42b1807a01fc2c082b10b2a2fb42c8858d17ba46ac43a887d17f62fb45d38d19184512ee0c78bac856300f42ca803d00fe16042c8858d056212ec10d91aa89772f4c5ed8b970afe22fc68c42b197c22f445f584eb0976479210dc79311ae07ae1c493ed296a0dba01ec2b1007a06a4603403d856207ac01e807f0b0206a42c58c2309da086c5ee44ed97da46ac5ee42b183d600f403f858103520ac427644d1980a21645f1427f84fe0dba1eecbad17b62f4402f8b96856306a42c583dd11be1e442bf8be905622faa1eec3dd0cea52f49278bda87bb0dbc6d48bd883d707ac18ec1a9184d0b361ee842883d701fc01e81a91812162c0d48581184a2fbc5ef81eb242246aa01ec07f0f0600f42c082cd0a12301c284859f094211d46118bed063a262c4c38bfb09ca15743768e232236467442b88bd2b9619a426845098a1213b62958c02859b00f42c08c27007a302401e8c2109da19d49c988d3119a216c43882cd17fa2fbc88d942114ed142618e936917c2375c5f544ed8dd21bcc71c44e995c6043c58a44e395fe213c57544dd8e16131e38b8af089272efc23ec10b175110460a28147005a0224208441b960e213c578433f963a2bac34c926286430cf45d442d78c8a4dfc9e142cd984a2fbc2ae8bfc83c32ecc086cc0502162e7203fc07f0b2a04341b7807f03c22d145ae8b5f1bae163c59c427f859a39b2086c07f0b2a043403f81e116ca1a342c784ec821b01fc2ca81e1021a2d1c1908b4a821b01fc2c781e100fe19d42c9810d0a361ba458c92cd167d078603f81a98b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x14403b85a90b160b041d2405380e601c405081e70b460114039802100a6123c09f405380a6028400f80110042066c2d182212a0e135c2cf40a1876e0042029c59512ea25bc6918979130213142c8895f08d6073c4c24045814205040cc81a1008a348c2c8818a808b02840a081a10332252c2d7804500a6013c14981748343263433a807300e201d403b858d0b1626444ba924f12bd06660a0898d014201cc038807500ee25d40cc858d0b162644718895e8333050400f8011004201140278053055e0aec0cd89750b52168c4b781750332008c0c7895482eb01cc03a807100ee05044c8896f0e2a02844c68675098a05d2050c01103522602022c04525c6074c022c5b101420684262801100e601c403a8077008a137c0d5814112aa26344ba81b3132106ae691859d130a26044c6897906ba2562022c4d70356348c2ca8011008a26044748955001a26344ba895f12f2261412a81cb8d1e0fba0d5c01100e601c403a8077028226344ba89910c7a257a0a0c1a9002102860d580730042123c0508583028106ae39f81a1002201cc010813f076e06ac34380a1044209ac8f98366814306ac008801f2a221d6405041ab802206dc0d5848d2a0d068600883b703420e5c039807100ea01dc4c8898100222fcc46f879127ca253430f898d0e2616ec6bb41a18762008c3bb89810642252a0ccc05500a243b487485332165062e4a8897912de257c4a584a712e905d6346819881931bfc2924023875e008a05ec67b03a102b60b085c6804705d4450852680230044011807100e6072a011c011017a250439f8071004601d40648687015a068434e8763062e062c16741a1921603240088397017a250439f807100ea24d449e833d03421d4416781fb125a348c4a3826906a60b9449495070b0a13ea0d0c011060e09a41d688fe8317095c1408287054e0992064c8ff0192243c1bb80bd128201cc038807500ee242c1c98905066e09a40088d23076624b42018750819302f41c8894080230324010801f002206840c540118192243c039807100aa013c0f385950b6216cc2c98947122e0e748c19187094a00420c5d55f11fd032647f80c90b2a251c2d383451269032647f955f030e248c49e8595128e1c2c064818b122d032602980c90b321d44b7f891e868b24f4346807100ee01cc03a80bd128254cc48286ef06821cbc314831512510ae61d09164817b23fc15c89350e8a02f43a88783064102f605e890f124624d433a82b9128e014c064924f122d02f648589350572251c93288df0f2251a4483881311c6221433a8071003e0df431185d5251e24a448e824f0d06046c10391bd0c3202f4b3e834e857324d449e8d23125a0ae43a881fb12150ae649e8d23125a1a2c029804f0d4a095cb8a82b905760ebc4cd837d121d0c1e029804f0d4a258c18388fe864301c403a828b058617d2183c07300e2013c028807500ee21e4b5242f5867a0cdc0a740cf819e04a2179c37d07122b82174c46d05d10b5e16c837d0cea1ba425193cd26ae201c45f91db0c620b5a174c68905610a3633b859b25b6586212fc25f06be2c2212fc35f070e0df456741d189ca11a49a941bb8b4e168410c414f971a0edc56d413b8a3a12440a9410d86aa1d9c1838585013e1d9c086409f831e06245ed8bd90e161a3440c848f170500ae37f85830b0e16349a1802b081e04ec04f8c0517fe1bfc9a183f305e6489444388c5065234f204fc13b0b061bfc2c393430056103c1f9858d0b16027c5ed8bdf05e62f5a04fc14f0b1a160c04f8c25031235dc5dd409f82761a3c37f802b269a16cc2c185872686103c34295b5029e0fcc2c68e3d0b1613d439f81bb18260c843399625109215fc60d86a30e46027c03f828d05cd06ee09d86ff0056160c2c39343081e053c1f982f3031235dc5da413b8b06053c2c6813a8057160c2c6814f005604ee601858b18422f640c48d77177100ae2c1813b25ea16cc37f858726861cfc71e814f07e616342c584f504be1c8c03f84c709f60c1498d8d770772074417485f71c0206ec01583a884bf160c71e814f27621bfc2c3934307e616342c584f5241a15643848d7704bd09fe24282e684bf07442fb8e0112721db447188470166355c6e7810b1a2107461dc81d104be23047cf90e084bf52f447188df108e492c23991d9016612ea0e8c3b90902309419690e0827738f40a793b10b061bfc2c3934307e6163409d872304be09fc17a85f703a20bcc60242f585ea2304240818f05e62ed217ac63908de43c213fc63906de20445d1827f118e0ee408590e30f76139a0a7c14f04bf160c6bb41bd82162e8a0a7c58d060d034e069825f019904ee27a813a823b04742a4939c81af1c2c29240c7822206f40aa40118022419c056c07300ea0d42008c05300a2414c1a285fd018e02b482883ab0f861edc00880d7200e06c483a85a720b5035e06380ad20a2014482985fd00a60d141d590630f921f8ca0b905f04ee09bc17a40ad8bfa014c028834520a6058405687c9029d02b605680d7018e014c83187e3282e417c137831305eb145c1e6906881af17f40298051068a418c115905300aa41bc0059007006a132c27e82f501ae15444ab85fd00a601441a2905302c2170c839936d029d15460b0855081af00d42fe805300a20d14831822b20a6058400580d70aa3) (ReplayFast.packedGroup 6 0xe4c3b04031823e1d440188b68823f067c09281d3023e313c6268c4b09ce1884626870b0ece066c6158751051a021c62041258e46074c6268c4b0e16047c627873f03f6238c4708887110a1ff443e8c4704a631142c184f51c7a1bfc092954100fe3124168930109f631041bb83050cee586461591af06821ca417e425384a231320fdc1d31b5231320e9c58b1885047e626819f0ece312c1e086190c52312408f827309d1067e2c68c50823f1d1408d825e821b0edc1c2837b16fd021e23a8087037204341c88d7b156e02ac09b410d810e0d2c1db8801077223040ce8f9f21ad021e08683b7033e2adc043819d023d067e086819b076e11d409b819f13562e94a628b92833f0edc0a7818996fe043c5be410d831204141db8391156e0964382834b08ea067c0a7810d025e0e14242908c833f0624369969f020a0e5c37e8391156e096423a868727b204dc0f988e10ffa0edc2428b9f033e2e220e8cadb10322c1a0e7c587282506b6097907e823f00ac2cf40878e7e127c1c884570d0e11b405d85150d4209c413b84d70b0a15bc08f8755039e102c8d992292646021c0f381ac839f161422b839104e21cfc23685150d42127c1dd86390a1e462c1cf82c3074645120d6c3bb0811066e0dd848e83333564a628cb680fb1bac31486730e16238c4708887110a21f435892250bc656fc1a78ab90efa13ac22381f900f90636a628d92826f04340a08137013106261c895b4813302641db8bef02eb0d8c1a583b70f0235ec064819d0a9e436a04ccb330b2a026209bd661028104360a0858502ea04342478ad1076e2e12086c141031a04346be8379026e31c4162954b1c2e4a5c2c588e724da37a209bc73f093e37a40648189165d04360a0818d0e7e07cc473879509320edc09b82c3175e2db424f810c831b0e745d783b715f505d62c2868d0d0a23cc0ba8199033606341db8b8510d22e620d5c353165506861cb834c83372cbc1db8bea833305d42c2868511e60aec0cc814f101e490c59781f5070a3494932833b287d06662c2868511e6062c0c6c68504b20e44595850d27b1062e38582bb076e2f945c29243068210720bac585062905060a088e110fa343c0c6818b1b8605d46df8dc1065236f40dd8314831b343c0a088df1026354c0648131161d05066df8175028237120c5cd0f1b7e05d46e2926511be1e4433a9393161d05d62ca8bc282834994687412d8dd61c2c1ce837905aa0d040da81ad058a5384096816d103e22f40fc83d50b36039431687f281930324594413d8cea1ba43f88423111a48740c687911152264c1e68cf6825b0b541ce837908a612d2064c3b717c502366d28b4680ef05dc0384075955602645578077119a46a403a808d156102864708896813306e454b807515621a1c04c8aab155a02849cf876509f62a843698aa72dea53140f98a9b01730e5cb4f40a180ea2ac438581b9152e0e4454d831b298a0324550409980ea06ea046d265153101de03b808d153a19f404c94a1153502660468a9d07ea0bc4553408d8e8a4dec5538077237a0fd42768aa080ef1d1454b835b275501d60228075155e0d6c046800c808b01d4557804500ee023616f838d07ea5a6c54c8aa70ea22aacafa8aac80ef2ab4008876701562a5c046807705a62a62046c07527da2aba03bcaa1152e0d0403a8aaf0dea234c3fe887d05f607d455580a10c3218a41598aa6808b2a6c03b8751011a011403a8a97072a2a6c0088a9906961ddcaf0408d80ea2abc390854a808b2ab43a08105008a01fc2708075155e10d454c4045954a1a9403a8aaf0e8223e447e82d105c60b844818a99008a2a7433e8aad27da1ba4251843511a6192c9ab84ef09e2202443e809904a61e1c322817b2569011602284e280ef2a6c03a8aaf155a0cd454c40118b222aac54c808d0c3200444548075155e2ab437496348023163400c8a9f0d1e01d45578675155a2a8c03b808d0c3200443a086af025a131415d85810b92532c3a886a504ae138c2388a992dc6128c15a83af153502868ed8a98811b023403bca9d0b1a2a8c5568075155e1ba403b408d811a1634551408d955a14b403a8aaf00224bdc55386790de21cdc2c08aa509d6023494d9359155618a40508a97003204142c08523027a13dc212808509b5028603a8aaf0b961cdc3538a98811b1c3c2968aa70b962a7c554860b084615948cd888d112202fc44188b1118a04142898a9680ef4b34552401180222aaa03acaab0d0e52fc008caa10022164454f4011954a16345518aad2b0e2aa438f869f20450026008800880e7004405c407180221a4a00dc01100350056008801480ab00443d4405380221e72028c01124f9013e008875e808b00443a3402380221cd2010c0110119007e0c786752726233443891cb06c1004600f801100e601c403a8077004202844c088e912de2644691859112f225d44af825512aa008c0c5402180220edc00f804500aa013c4c0896f0d1a1c54010895f12ea01444b387691ab6238c4ac8885098611949388979129613fc4bb405192ea2604346801f12de01446ad895880a3007c4b78981008a015402784c3130a25e431086508043007c3b3862e803f01cc0388021003e01d403b858f130216344c8858b12be06840cd89750056259c8d5879311ca52f44c2404580a616bc022807100aa)) (q (ReplayFast.packedGroup 6 0x164223850500d620ac40e88670f7e159ca3d852d24ce3c9a00dc01b007f3f242df8fd0803700fc00d93b11de63c9c0268f44807f006c08c946f009d006e00d8f8b038a00fa025c5a91f8900fe7a281d907963eea00dc5d10b9a006c22c80fd007e3e740258f4502e603ec029896b044a090c7e68f751ebe170c7e2806d112622543f387df042a031c1918ef312623eea025c01b007e3e7402893b31de6012c0328fc500ee266411282431e4e3d7ca9f944f018d014600d803f1f3a116402880fd02ee01dc029896b044a090c7e68f7500c23d7a01fc249007d01962ad805183be013a025c1b1034a3ab479395a11f91006e00d804b009f07c47e4404d834a01d2025c01b1e8a4afc7ce8fc100b217442e7817708b6012c7e6824b135a014476880f5008e3ab401a80910a8626640aa93b301fe3bcc0db813309fa15d2025c17701ce01642e885cf047211340258f5f0486008445780f51da23ab402380352906024402683090f09012e11c8039009a26649d98f271de6031ca27829480374afc7ce85cd0b96012c7e2845b0036013c0328fcd049a090c7ba8f5f00c24e749d981c303823bcc7dd8ed105ee0a6ca314061807217342e58061009a08ec420404b81f205cc95f8f9d1f8201642e885cd089604744b580211eea0894125824300963f347af806d0072224c437882f00de1f9c10f80dd04263ab4768828b01360704065411d889605cc2e785cd08ba11447e68fbf00da224c41c9561085100fe22c80fd007d0416223806a818f17442e582f703fd01b62e685cb0e5608e4227863680d7173c2e585050801019611e804e809b151c7df804d00b20184221957480c3173c2e6852d0a8e3efc221842880b301647a2815f1e1a0594779811102d63e740b68fc500da056c74b85cf0b9a172c9d980c70aae14b427e85191f7e55b47de405980da01ac2e785cb00b20464786815d02c23bcc7ce95d304e613f43f2881d0501016602c8f9d02de059c0b08fc51de61f6478640599e4e09ac779834b02ba3c340b48fc502060194030805900d63a5c2e885cf0b960bac082811d038607047dd8ed1012e1e1c3c687ad0fc64024aa981ff05163dd4a2f8f5e84d701b474b85cf0b9a09ac41d82851e1a4ecc216852d020a0c0c214851b1f7d0a160b18fc50b8a3f42135c06d00d6173c2e587df105609ac21692b71e1a13f4140c16308023f1428c8fbc84d717442e582eb061a09aa139c5d10b961b2c44582eb04d707fc7af425387320b5a0dac70b0dde0d0416a81b5298a20643d582fc844f23348d4821980ea4994346923b15d2499426e8e5f0b322b92107c781044e2d8c107839123c506460c88b54840b1bbc1ce8341070107e62ca82be83ef165403a41938b7a08620c8c0951695041e676933519f5038e74193351d2902ce6cf93351b65025605985d9012a02f4071946911aa221408387512be62d8a083d46911aa22141db8c252be62dea05ecb5f076e308204ac56d076e308405e8094816702540598439017b021c2b640b3816602f458583b7177d02f613484e50bb622b405e80e30cf22ad459283b717bd038e18e8b64817b1d0c24f8094816709a405e83b7031e2e4416a837f01661fe419c84a8817b0d542f340b390e2472cafd9682812b02cc0a080951afe09cc1358d2905a605d471d867b08d228dc37c8387066e0dac44e88d511a6233446c88470ffa21c43ca82fb107e041c0fc847f08f611340718e350d5a0f6c0d8936481670a041fd84e5012a09ac0598b0b076e23ec460941f10ad02ce140846909ca09ac05983b7080902ce12c83fb0cf601d447d935f10ba309c1c8868704090256139826b050e177c0598857012a371458c80b189ca23ea04ac0b310ae211413982870bbe09ac0fc85dd00720b5437c846904d213949f188fb0a16094c283847b01c60be422789450f324aeca7680b1012a1aa2059c26904d60a1c14688710632064c0c882d50df2172c39d84e50f46456c476894510e20c64272846904e6177c13581f70bba00e437c8293017a141c226885d108e4f8c07194ed0f4e2d7c41487890c3602cc14242938e4a2d8a146d1cb10e2371458c8c390cae5a0a143c2870cae0a3443882931b8a5a0c58c42939b4209a2083c107020615f2099c78b02650a361358881051a4f1c1344287850e13941344287850e09ac440828d278e2ccc539881b18710a363fc82d51b8a2c641bf8752850f09ac8e58c39163209ac8e58c391b422cca108c2110fda087a142c42b07c909ce134827305032c641db8bce84e709ac8eb888910be0fec27288fb0ad909ae56f83b71721094e27283fb0a1605a4283415982b24e749d8947484130bd457882f506822b320c5c09917d105d604c8253165902661c8818b01321e048ea40998372062c04c8b2b076e05d42984137870a457a04cc1b903161d9c09b83b7013214c209bc5cb01921cec5688b2f15ce18a43888137051a1a9c58d84eb0b2e2c9a0c5c1bb0316176c13581b90d0e0e445ad8d770da65a7c0d083b7075a1d4459994fd165d068612c9629292a0a14104418b83720e440dd84fb16b633247158b2b1c4e1b4c1c283410342062c2b9426b88ea04da134cb33076e2fba132d3f70b4a0e3a12fc46d0819094e1db8be883f71bb437786eb1991074e0e794e303e1067e1db8b44824b169c2b0411f84f2) (ReplayFast.packedGroup 6 0xb479993b12166005c25f84c121d214cc01c84fd298d00e60a38411011251fc27c40178002001487390c700aa43b40198115005a407c06f8f33276242cc01a80cd002e0214040814709fa147c051806521d10016000957121d6431c02a90ed089600cc08b901f01be4ec4859803507e611e401c8005002e56b44284039894212fc874853300b5005e000928b019a0bb4a11823521b1001687590ed0896135426784a1251603340d180850106020432092ff028d00060198051134e40dc02882e70bd6269c02680330002016403582a505da00144be8061002e03542a0859e802f17ac0308235054a14fc9d8803b00920fb4025803f007214f43f680170779019619f95368097197c32d8266800b014402682a505da08d429f8033276200ec0b0810901e24a1c066828b055600a4025832700ca0fb4002806703aa565429685fb029a1fac10b400582e256c400293f280cb014401993b10076013494382ab00960c9c07880cd011e0094152853f05da05840848049134e05f409f83130292019401f406b8b1612fc02882e700b200cc9d8803b096e25f42c884a100ce01ac299805507d901ae0288033276200ec0b08109009a0e5c21f8bfd17e2052c3e3883d2ab610ac1f083e32bfe4962033d113034e410a000c0590001019611880390f861f1c95d92790876137c23a80b500c9005e14582ab12a6012a000c00100a217ac4d3804d006614e400b80618eee1dec06a85c8802f01442f5804d002e12c413e401780a20b9c000804d054a0bb401993b112fa01841f6844b046a00ec08482a50a7e24842f583bd05560ab402580d305620c9c0428067015a005c29684b880cf00d4032c3d32051005e0b08109015a005c3b8406180a20152000c0510bd6269c02680590b22000202cc1db009900060008369053101562d5818280a705f420a4051809a00cc0768179038d013e4638c02809b00cc02683b727610136026804f0066014c203805507da01641738051079240a202cc23f28590156027804d00660154185823f25c90156027805302721022028c04f009a014c17380510076042420384170f82058402480e112fa03c402a823d052d0156029840880a308c411a803f04da0bb2026c033009a269a027c033009e014402a84d304ca06a2028c03300aa269c18582e7062600fc118804b05d64ec401d848302120144338812107921f243f687e307a254d40ee85fb0bb618e488e405580a60d2c1db827e80a701340194051806641040d382b7221d013e0bc81c8809b05e407684cc809712bc87d403fa1ee069c816403ba032069c85c40378552301a019c02f0b660882011d42303cd006e092917e802f042402480e7092d002600b80230012005c7e2400980ca3d147e080091f7a006c786804900b217442e780371de63f249a2851d0276524c7938ead01fe00d4049878700761f0c7688033029500ee06e80091f7a006c786804900b217442e78787007e1f0c25084a502963efc2969358806f00247de801b1e1a012401b8101007614b429980331f7e3b442289359097a12e406e84a1007e024404b8ead1e4e558c0df80ea807f17442e780c48077006c7868101006e112c0048fbd009217442e785cd11560a7c3e18fbf0f0e023c7e495691d5a02440498ed10ad63c9a019c0091f7a006c786852d0a6654b47df40098b9e172c00480171f8a111c08283ff08023bcc23a84fd1f9200cc7e084791d5a054c0f84033802e008e7e485bd03e1005e7e485b71fa1002600484451f82111c0254009807e3d1441a87e3009e0024779803b103a01347e2801b1e1a012402c806f002e3e2c11a8229046e08bc7ce8f751f9a3d7c371830d2845005e00d8f0d0092016440e803b00de08940268fc500123bcc0be882b00e23f0400b8ed1115e118c7e692b104663dd47af82a328bd005e0268fc500123bcc0be803f1e8a20c43d3882d107200ec0118fbf002e03d475681971e4e1f147e440238b9e173403040098076207401f8f45009a3f1441587d7105a1f0441c801b1e1a012402c85d10b9e17340808785011e22ac296805300de01440118ed11f16024475680f500663e7400480551f8211547df8061894a109a019c01b1e1a08c411580331ebe3dd44958fba80a700fc7a288350fc6019c07280df01ce3e2c7568fc100123e74063826f1ebd014600d8f0d115614b4024805900de008c7c580511f7605441a48f2680a303bc00d8f0d19d2040420b832b1f3a3dd415186e328be3f341198f5e80473a5c11a8229046e08bc7ce8f751f9a3d7c14481ef05fe55943038301004601fa027c5d10b96019c07280df1f163ab413781fd1ebd01367e4803f0be1005e40e883500363c3402480590b9a172c22a8017044a01bc06e80e91da23e2c4d6896b00aa090c7e68f751f3a08ec7af401b809a05cc00d8fbd0b9a07140ab93b1280e0a447df8ef30a5a3f1422082cd2a9a01aa026c01b1f7a00ec2e885cf1e8a01340278ef303ae07640e68ed11f763c9c02380d9012e040c0d281950f0e1eb41cd9008809f01347a2801b1f7a3a5c2e785cd0b9604449d9852d0a86075c0ec81cd096615342a98fc51da23eec7938fbf088e036404b82cd107620a441587af080240243dc955309fa0a2c7c58f75239a050c13a404d9e8a4ec4779804f1f8a51bc0268f26809f4ec4779801b1f7a))) (q (q (ReplayFast.packedGroup 6 0x1e042d28009069611841ca915e81971e042ca8ba7016a16542c6837d018f19d42c88b9d173613645cb40b98b2a02e2062cba5026201d205cc781016a02e46028ba50732007e00f80748173165461140b58b2a00245dd8009177200242c680b50dd219d45d98bb1157e16445d640b5801258ea02ec7670012165421785950ece02ac5cc80b50b2a1d9c05580090f0214ec1cc82d90e220cf4374837d09461c1c9e68807104222fc322817b06660f541eb91db046e0394227805d26fe179451440b58ece16541fe40098b2a1ddc0048081a6ee1212014c3b7041100262d98081019a031c3bb85a50b2a1dd4014922300120dc413880b4801316342ca85ab019a002405c9267030902e604087770eea00a491185950e82044c05c880b04c502e606680c70b4a1e0405c81f68013031c8fa87670b2a03343bb80810b1a02ac3ba8029244616ac06385a50f02034498c926f17c2032c22f83fd018a03245cc8b85132e1cdc00484eb090e2332068c27101a500a606680c70eee16943c080d501a247d420481f700520a74138915e81ab1dcc06680c70eee16943a096ad03ee1b4c746852b01a34f9c2044081819a03442c892fb0102494c2ca80c70b4a034e03a91f50539034606680c70b4a165492980b4819b031c1a540cb8ece33ca063c77726ed03163b380ab0f02117c1c38b84817300a48af40b584fe01d2058c58303a502b60c784d0814f2ffc0c78bb4814b2e7c1db8aec8147272c1a5409f83562cb204dcb0106a62c12049c3a115dd024612e83a106e5020e9d889ce80b7016c1db802b0ece024c0418087177225ec4bf87d5009e14a409694c503ea30343ad8be8810700ac1db805b0b0a02442b783f301261a14385825f01062ddcb7088e10fee216c0588be88107020c02d4093876e1d9c049409180b600ac1db876701220d040494091876e016c2c287670122024e0438b8a812300ac1db86ef070a027c048869903c636a439788df249646ac5c9861903164bdc5d18629173d02461db8767010e2f6202dc3b70052016c0488b8f17ba078c5d3409180b600a401583b727da18f446691a906b22f6202dc3b70056162c02d81b30d6e122c5d88b6f0e86127a02dc02b076e2fec1ec8bbd0e86016c350825905d1016e5c786ef06821d9c3c18c1f00b60cc40918381093e126a015c3b70056308c35b8bf90c7a023e2c58bda80571d9c0dd814f076e00ac5f5836f13562e92044c6871aee0e4418a81a0810b0b6c18c402b876e0dbc34680851796356c5fc87f7033a00aa042c36f01071d9c043407f829e0edc879858303a606b45f54077876e2ed45c48c0f06ae2f92038d4af266501be1fa8028804705fc011406d876e011a035ce6d012a39fa033c5b3004612b4032c12522e90186210800516cd008e1db802280b701d4014801a80b30e2400d4055886e2d5c1b740538ad2139a028c1991ba901362e586f905a6236a025c1f10b9101261d382d90e2e212a023c04703ee06ea023c1f715be2b640238acf00922b74343831504b20e444898ad5029e1b4c05c93d880930124374814e80932b640fb8adf044e5c32023c1f70aed00fe1db81750192153c5db402d891e0edc99a873f08ea1a1c3b1875d07221bfc024804b0a1209c413b8047007e558c079929f194e06040f3841902e603242a7905521a6432c873907d21b243b485980db088e00b201fc03f223d011e3438763009609dc138873f076e1424024803f0eba1bfc23a9335009a421482c90fd07ce43dc095812f008e036c117805122225a9cb4b85c880a30fec1fb8200809b1a1c02580490eba1bfc23a83b7266a4a7c0c096d880971a1c3b18391076e067401780498d0e1d7437f8475091e538c024403f8d0e1d7437f8475091e077c01f80499c2a051c0a28081124d00fe343876307220edc0ce96d28077123c0e785c8807306742dc403387d2464421e9196803f0e0c00f402d82c204d200bc717002d00a61db822c804f16d40c9402583f6203a00bc3a70595004e1c48748800b096c1e74001800200141db85091fb21d0c3a08f9e800b00040ed91e90a1100061db8033056e004c0008033134e001418590d9218e0f4c86980ef0546032c013821c8027000401989a7000a0c2c86c831321960bac80f90c71e664ec4859815f219e004c87680d5002e00e4012843f088a43a4873854500a5009606f85e0802f07a485983270462431c06f815f009200948758017087e111487490e70a8a4d62012c5c121e5004e85990cf064e08c480f90c701be057c02480350026009487580f1250e0a2c30487e7101a1e3c1a3843b0ac603349438029014e0294025402583d208c422580178422140414591b521a5004e80f90c701be42cc2508013002d0016000901f218e037c4d38033276242cc01a80050052009405380a5263604fc0a290d9011205f427e90ed007600fc01693b12166057c02480d1009643ac1ba80a30a5a10c4874404b80923ccc05190e92aee10cc29697130c0a017415884470912439a01fc03300020014012931b21b2009c863821d07a60bb201dc231046a432c13690d2800b000480f90c701be00cc9d890b3006a001498d813f028a4364040817d09fa033406590ed005a08ac11a90cf0546434a01cc4b721d500b60518017897e43a2002c001000a439cab890eb00aa43b4225803301fe) (ReplayFast.packedGroup 6 0xedc6bd88c6804b0dbc02f8ba2800f00e403581b9008a013c003805b008e009402a836e804b06e4022806b000e009402d8047002e48e49a694c50722015a012c0070b0a00e403581b9008a013c00b8175007e0142003c04d037201740208027007201ac022804f002e01c4104801b008e009401d82f9225a022c8b680070e1601b2038c1b9069500ee0519098804f00e401381b9002e02c4a71803a80db3ed417782f92c1244b445f808b2d761cc202ec041002e0edc2af8041002e06e402e404d808200e403581b9008a013c00b817500ba0142020c03900d606e4022804f002e0e44026814100a200fc058802b076e25945c28baf12c22f94020812c80a3011c57d8b2b165e246448d812d00fa0862026c1b907221a1c1bb804f00720094035804509ca01340238051160e0e7416a8089160d01460dc804700d6005ca628057024a1d72026c04500a206e41c8803900d6013c01580770cf601b40264051872201ac0dc8045009e0144038802b03720edc5c0806b298a021a038c04715ee244458a8915013204b2035c045009e06e401c8191012a0edc6094039837201aa013c1b9008a013c00b8745004e01c437f803902ea021404a810701c60d04b5c819081335bd410c4085813206e40428047004e005c1a080a322e9026604280710dfe00e4013804f002e0234b5380072325023600b8d7a810b011403886ff007205d401381b9002e02140978311005502160228027002e00b40dc83b700b62e0201cc0710dfe009c0dc8045009e005c3a286870ec60ddc042803900ae00b4043c1b9076e011402d8baa8073005c02780450372009c03886870ec60ddc3a286ff010a021c2628039007e2cbc48c891b008e0e74a4d812c8073005c02780450372009c03886870ec60ddc3a286ff010a1b9c01c804705aa13941ce808989ba5b0a043c6ff0112021c03b8056811300fc595408780ee2b54a628b50810b025413480b3020e038c89d819080730edc01c4071802e009c1b6406d87f61bdc346870b0c525b74b1383c700e101ae00b85832a9e1fdc04e4045824a011202ec10d0035011600b805d057e005c247805d009e09e4064806b00da01140168bc6808b01145a5406d810e0232035c0c900d6337c0c6836e80bb01741db8b4a80bb013c1db8b41168a2bac0628b46808b01145694041876e1a341ce805d01922e142a7804080bb0edc02e8b8709ca010c5be405d876e0e7409783b9213d013e00b8125266901361db804f17d22f245dc8b8b010a300a022cb470192531457f4017802e083c02684d3002e013402280090925013600b80ab009a02642d287f6809b005c2d287f700b901161b7807f002e0edc1074017808a1694247814f06de002400b84fb273e01541db80870112013202ac73915e2086426e8b4716a22cbc16988e109ca0f1200bc0450b4a123c0a7836f0d1a00241bb8391009a2bc410c8209126e24ec26e809103a22c1c169954511c6005c18f82c50ffe0f0c15d82c9058e2134105807f02be1d44147824f0cae1cccab98b21099212aa026c3b7065a0ee423b819d21c101162d2848f069601b41a0804516b61b449cf809f09f61c2c39c8009016a2d3c5968b4515de17a42e584e5074209643828511009a1a9c2ad855d0416186402a8fad16720c3c30a40b58b4a123c1a5806d0682011409b406d8b4a123c04f800900da2e2a04fc09f0012042c2d2804509f6123c343839d014a53f431493d9040a095c614409f8b4a011427d8009091e1a1c5ad939f013e015c04380cc813f123c1a58b5b0dce1b4c36886cd273e1a1c34684fb1aee0964b4f8e15072e4f640f980a511c20cf405a87fd10fa0e042ad80d3013e034468c8fad077a2cdc187895c81a70cf4247939f1c2a1a1c27d80872c5207d404585d71f5a3322068c61909f610dc04f86a30c1e0c3c7d640cd8dce015c1db8bb50e1653f433986290062095c9ec80cd0cc60d0403840c5867a0e841a940458012066c3aa85a5001201141db80c502160e7403694c501ae2b9a062c045076e1d542d280c512262c12062c7550b4a244c02283b70eae1d541bb800915c201b493288e107420d041a985f3160101162d28009018a0d2c1dc804503122e4c1a082b8808b0314022875506ee1694004810b03120e740f988e10ffa1a341a08205298a035c2b986330c62278416481b4808b01145dc40cd873a2dfa062c75525bd001e0038b2e80bf2ee402f8be8817300243c1408f871201d203fc075011e308c03f8c25033602e2047c08f00fe46b2047c0c5029e01fc61289cb184601d41c48c050d6e12540478bf8818b0bac03f8c2500ea02e60158c0480ff02e4602801100fe308c33a80c5029e0e2c06640c581720044602807f184601645dd8477070601e446691cb018901661c68058819b16345fc859109b22f6a03fc0b900fe272c0a7407f8172004417582bf033a11dc03f40cba53e560431f40b587420cf423340798e961d3435d86bd0c9201e41b2406d833601b202ec00903d901160de80098f0202d4004836f0b2a0112001c37d0dd20b641cc833d0e22128c38393cd100e208445f832f07ae0f548ed80e5046e113c00140459746307c2519670801302d402e8767015600243c080b90b2a032c12980cd0b1a301c5fd800d008a13ac15480430a062f348de8c10819b02d405c80cb067a)) (q (ReplayFast.packedGroup 6 0x1aec01285788033067c6014001800201d40178075001e2fdc5d1836f2d1e07aa00bc075001e308435b8c028003003c27e80010b2a09042aa40018b1a02f427e800f00020dbc385800f005a4fb446c879511a621f43798933125e2bbc00b81e52786476c01880b70ac65a1a00ac0150b021d6c101807304f5005697b801508c6160400c40158eb6080c97b8247081e1c0c2c080730a4205f40108014801f00f41db805a801b1d9c0168007800e014a005c02d0035001e00580770066221401e80670d22017c0038f990089001e0058077004e145ca3580330fde00f403380070c3201f4a6a929b0d3e082c007805124420fac2124007807a002c0338033110a5814324805f00ee01d400683f5000e018c038801d019e0132006c00b007a019c02f8051001a1f2c031403390ee164400f80570b1a0f7c036400b8b22002c2c6806d003e015c02880630a5e01d200fcb9700662eb41cc806b17b2007c5ea403380d600cc5c18075006a2f7c0048058806b2f6403a806b0cea3e841ac4033972e2f6403583f928d22dac466800b235249945ef402b800201d200ec067009a013c0938062800300b400086e90e161d2c469887d005e090400e86b726d22f8200ec0c917e234645ce4001803a00b40008d95009234e2000c0010c7a06cc2c98d6c803b00cc31e802b007614dc9f281870b2600b46f48d1b24c6190c326801c8067032460293dd119a46a41208d3924c61a642cc8dfa8003008c0008767006606cc0f0403397662eec35b863d17622eb45dc806907810006013819d00461d9c01b90f3008200041ce8050800300dc0ce8f3921ca0eec24f80010b3d00c6880802d87120e1c016804727ca4ddc1fa8187072e00c426e803280630ddc047802d070e0e2402383f526421d440188b6316aa2bd4afa8b5e80671db49d788df16062d02018c38903ed00b61c48022804b484403c402383ee0224011802500621c2c3b3802d0f9a0efa018c025004607dc484402d804a00b42c891e2805b008c1be8025073a13a4011810f15dd00960fb841b16c5008e583805d004a008c5824025960a01d4486805d160e1ba41138992804302ec010402386fa0bcc3748023008e0cf40fb809100f60e04b21809a80470bac03740198e06103c05480730a4100461d8800480170ebc002c0810b2a002c002836f174613f401e800317710016004858d0b224a742ca808100fe00145fa896d00da2f4c4b48bb103960e0c03a4005800a00242ca800b0ba60494366858d0032164494e80bf0e820564435400b801202042ca929d0b1a1644005803507ba021c012813d00fd00162ca8011000a300a008c00500124a742c6859116ee30545ec8bf70a6a223415e8ba2800b1654004858d00320044002802303e200cc0c14023801216442c68019005a4a7400882a1006209849bb94070446008c03040318542002428b80110b22163494e82c300622dbc5ba8b71129209545b54005800a00242c8858d003200b4008819d00724ddc0114039854200242c6931d253a575c1118060806700242c680190066012c092929d0542032c4d140338b1a00642d880050012163494e95b301ee164406080330b6204940088083234643cc861886b00724dfa005c03917c100162c68019000a00242ca81f100222054b5a82711c090016004858d003216540f8929d2bee104c10682610022002c4c191f1044600140638062805b00b4a0281f08103024c09280090b2a02048ba4093a6ee0d2a046c0270035022e01f801a80df022c1c3805c800f001c0374037800e00da045c00708c102260038570810f001c29d400d800e0032042c0070bf101f600383f080f7001c16e4077800e582a038c0072c1d01b60038bfa80d7001c5ee4067800e2de2031c007174d017e0038c2280bb001c584405b800e2d7202bc007180d01560038bec80a7001c6134051800e2ef2027c007183101360038b8e808b001c6084041800e162201fc007072900f60038c1e807701fc1b74039800e1634ac98bf117ee11245fd403580a62e82017c00701720002016d287280a1722005c377093a2092000c58f000206742c6858b001630245ea8c05000e301c2ff8da90716237c5c3879107ea4dec5ff400b800e163c000819d030e16342c5800b184e2f746118d2f1b51002e2c6858b0b1e49a4005923f0f26235c9d6937b005a0fd45c18da9005500b62c5858f17ae36a4607400b97be11ac2bd879311ae4eb49bd8b9107ea304a000c007005a16342c5803d0b1e14b4879800120ea430c0058109005e00e42d680352346018c4b8898f12b64dfc128807a8073001c296858f007a00b486190f30212000483a80970b1a447c06c94e70f8e1ec4061828b077a46341d19610806b43cc084858f0a5a16c42d680f3233e468c06e844b02c601ec9c091ef068645d2017c007007a43cc08480010016060c017904d0b6216b40bc8035035e255c8cf91a322d6006c2258163298e145c9c084fd046a40948ba402d800e163c01e80830b1a05cc03383251f3e0ee48c64027800e02e200bc09316bd001e00b81f7000d005e0168027002e0edc2684017802e160c08f4027824a009c0038017091e0edc0168279033a00fc879858d031e120400c96db176100b600b81f9000d009e0138125002e00b41db8bc8804f005c2c283b7004e02345db4027802e) (q (ReplayFast.packedGroup 4 0xc00a800700562ea200ac007001a000c1cc82d924320d540568074800700340018683271a081c8de807507e6004c16c8399000e00b43a59219002a063c5e34003801a004c00382d9073213f41aa802d00ea005c33c9357000611da00bc355000e029c90c4013973a001c0168012801b001c37986e917d6001c37886bb06aa00b400680a517fe01d4053841e801b003400386e90d7646f403a8ba5180a010c5e5400d801a001a00ac02d119a472c947864911b21e5446691cb11aa211c1cc928f2caa093c32b847f015e069c9448282801f11f401d40078002003c0228063000e031402f400f801e018c1fa8683009a01d41c280150ffa0ed402a87030be6017a00ac0a1000d002e01f800a801b1ba4006401180521212006c6f5029d00160028591075e00340008015002e00440168675003e13642c68b6e802f00342ca8b70802b1d9c2ca8006801b009c00283970b2a00043b380070076003403a86e913260b0cb5988d900b22df43ca8128801f02140034001801e0edc0008b1f0b26003e000801f0b22000400f80170b162fda000c00100ea003c00080190c7a30842c68bf704360f7a000c595003200040078015165a18f471a401589420064007858f04822d7c1228b3924a248ec0168b1311be00543c891b7169d004e03a8013031e) (ReplayFast.packedGroup 3 0x8003004500061db80008007009c001834b00220192001c61d000300040038003001200140058b910dea00b4a3488d30ffa2ea4a1f81f510fa309427995d923b62fbc60986190565002e34680070cea00b4560807e8013009c003800b0007000c0048bbb0006002400380010cea1ba49db88d310fa2e4c8ed83290c32046c5da4009800e00b41c6808c8007001c016800d00060d54004400d8026001c006802d0c6a003a004c0090115000e0068007005a005400b874b119a21c45ce800317360f7c2c8801e8007000c00a8b99173a1394003802d001a005c3a588cd10e247942cb801e802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31080 : (runProg 6 (evenMask 217) (s31080,get4 s31080 0) p31080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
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
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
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
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h86 h91 h96 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R Z6710 u64 64),(R u1 Z4 1)⟩,⟨(R Z890 u22 22),Z4470,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1736,(R (R Z5031 u15 15) u109 109),Z1736,Z1736⟩,⟨Z2635,Z5741,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z168 68),Z3775,Z7068,(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),(R Z4696 u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1954,(R Z5286 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z5860 u124 124),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u78 78),Z7434,(R u1 Z389 1)⟩,⟨Z1316,(R Z4820 u78 78),Z1316,Z1316⟩,⟨Z2140,(R Z5422 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2979 121),(R Z6166 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4108 u15 15) u120 120),(R Z7768 u64 64),(R u68 Z590 68)⟩,⟨Z1507,(R Z4940 u15 15),Z1507,Z1507⟩,⟨(R u112 Z2385 112),(R Z5551 u109 109),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 Z3293 112),Z6430,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z6778 u64 64),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),Z4546,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1776,(R (R Z5053 u15 15) u120 120),Z1776,Z1776⟩,⟨Z2671,(R Z5767 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3809,Z7150,(R u65 Z208 65)⟩,⟨Z1160,(R (R Z4741 u15 15) u78 78),Z1160,Z1160⟩,⟨Z1977,(R Z5317 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z5970,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4018 u78 78) u109 109),(R Z7488 u64 64),(R u65 Z431 65)⟩,⟨Z1344,(R (R Z4856 u78 78) u124 124),Z1344,Z1344⟩,⟨Z2183,(R Z5467 u91 91),Z2183,Z2183⟩,⟨(R u121 Z3037 121),Z6246,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4214,(R Z7842 u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),(R (R Z4961 u15 15) u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z5577 u120 120),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3357,Z6495,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,(R Z6852 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4606 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5223,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z5793 u109 109) u124 124),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z291,Z3860,(R Z7264 u64 64),Z291⟩,⟨(R u32 Z1190 32),(R (R Z4776 u78 78) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2023 111),(R Z5369 u120 120),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2921 57),Z6030,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4044 u78 78),(R Z7642 u64 64),(R Z488 u78 78)⟩,⟨(R u32 Z1407 32),(R (R Z4877 u78 78) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 Z2221 111),(R (R Z5496 u91 91) u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6305,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z736,(R Z4282 u109 109),Z736,Z736⟩,⟨(R u32 Z1607 32),(R Z4991 u15 15),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u112 Z2497 112),(R Z5669 u124 124),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3422,Z6545,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3716,Z6965,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R Z4643 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R Z5260 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z5827 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R Z7366 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R Z4799 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R Z5394 u109 109) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z6100 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4081 u15 15),Z7695,(R u4 Z554 4)⟩,⟨Z1470,(R (R Z4901 u78 78) u124 124),Z1470,Z1470⟩,⟨Z2252,Z5532,Z2252,Z2252⟩,⟨Z3207,Z6362,Z3207,Z3207⟩⟩,⟨⟨(R u32 Z770 32),(R Z4331 u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1672 1),(R Z5012 u15 15),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z5706 u124 124),Z2581,Z2581⟩,⟨Z3493,Z6630,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6732,(R u1 Z8 1)⟩,⟨Z914,Z4489,Z914,Z914⟩,⟨Z1749,(R (R Z5035 u15 15) u109 109),Z1749,Z1749⟩,⟨Z2649,(R Z5749 u120 120),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3782,Z7112,(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),(R Z4714 u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1962,(R Z5291 u109 109),Z1962,Z1962⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z5865 u120 120),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3990 u78 78) u91 91),(R Z7443 u64 64),(R u1 Z398 1)⟩,⟨Z1325,(R Z4824 u78 78),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R (R Z5428 u91 91) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z6182,Z2999,Z2999⟩⟩,⟨⟨Z605,(R Z4114 u15 15),(R Z7787 u46 46),Z605⟩,⟨(R u32 Z1516 32),(R Z4946 u15 15),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z5556 u124 124),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3321,Z6450,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z6789 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4573 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5193 u91 91),Z1789,Z1789⟩,⟨Z2677,Z5777,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3828,(R Z7168 u46 46),(R u65 Z218 65)⟩,⟨Z1169,(R (R Z4746 u15 15) u78 78),Z1169,Z1169⟩,⟨Z2000,(R Z5326 u91 91),Z2000,Z2000⟩,⟨Z2869,Z5985,Z2869,Z2869⟩⟩,⟨⟨Z452,(R Z4028 u78 78),(R Z7518 u46 46),Z452⟩,⟨Z1353,(R (R Z4860 u78 78) u109 109),Z1353,Z1353⟩,⟨Z2187,(R Z5472 u91 91),Z2187,Z2187⟩,⟨Z3066,Z6254,Z3066,Z3066⟩⟩,⟨⟨Z655,(R Z4223 u109 109),Z655,Z655⟩,⟨Z1568,(R (R Z4965 u15 15) u91 91),Z1568,Z1568⟩,⟨(R u112 (R u111 Z2485 111) 112),(R (R Z5581 u120 120) u124 124),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3376,Z6513,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3677,(R Z6877 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4617,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5229,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z5803 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,Z3866,(R Z7306 u64 64),Z327⟩,⟨(R u32 Z1202 32),(R Z4782 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2036,Z5376,Z2036,Z2036⟩,⟨(R u57 Z2928 57),Z6046,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4053 u15 15),(R Z7666 u64 64),(R Z514 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4881 u78 78) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2225,(R (R Z5505 u91 91) u120 120),Z2225,Z2225⟩,⟨(R Z3180 u64 64),Z6314,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u111 Z740 111),Z4296,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1612 32),(R (R Z4998 u15 15) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2506 112),Z5675,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3428,(R Z6553 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R Z7000 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),(R Z4679 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1879 53),Z5267,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3898 u15 15),(R Z7379 u46 46),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),(R (R Z4804 u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2093 57),(R Z5404 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z6114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4085 u15 15),(R Z7704 u64 64),(R u4 Z561 4)⟩,⟨Z1475,(R Z4923 u15 15),Z1475,Z1475⟩,⟨Z2266,Z5537,Z2266,Z2266⟩,⟨(R (R Z3232 u47 47) u64 64),Z6379,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4358 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5017 u15 15) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,(R Z5714 u124 124),Z2600,Z2600⟩,⟨Z3500,(R Z6650 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z6744 u46 46),(R u1 Z14 1)⟩,⟨Z938,Z4506,Z938,Z938⟩,⟨Z1760,(R Z5045 u15 15),Z1760,Z1760⟩,⟨Z2661,(R Z5753 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3789,Z7120,(R u1 Z176 1)⟩,⟨Z1132,Z4730,Z1132,Z1132⟩,⟨Z1968,Z5302,Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R (R Z5870 u120 120) u124 124),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4001 u78 78),(R Z7464 u46 46),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z4841 u78 78) u109 109),Z1330,Z1330⟩,⟨Z2173,(R (R Z5446 u91 91) u109 109),Z2173,Z2173⟩,⟨(R u57 Z3003 57),Z6210,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z618,(R Z4118 u15 15),(R Z7811 u64 64),Z618⟩,⟨(R u86 Z1535 86),(R Z4951 u15 15),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z5561 u109 109),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3331,Z6470,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6814 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4582,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,(R Z5205 u124 124),Z1813,Z1813⟩,⟨Z2683,(R (R Z5783 u120 120) u124 124),Z2683,Z2683⟩⟩,⟨⟨(R Z249 u22 22),Z3835,Z7179,(R Z249 u22 22)⟩,⟨Z1177,(R (R Z4750 u15 15) u78 78),Z1177,Z1177⟩,⟨Z2007,Z5338,Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z5994,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4034 u78 78) u120 120),Z7576,Z461⟩,⟨Z1366,(R Z4866 u78 78),Z1366,Z1366⟩,⟨Z2197,(R Z5479 u91 91),Z2197,Z2197⟩,⟨(R Z3075 u64 64),(R Z6278 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,(R Z4242 u124 124),Z663,Z663⟩,⟨Z1595,(R Z4970 u15 15),Z1595,Z1595⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z5585 u124 124),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3386,(R Z6518 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R Z6900 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4634 u109 109) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z5234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R (R Z5811 u120 120) u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z332,Z3875,Z7334,Z332⟩,⟨Z1235,(R Z4789 u78 78),Z1235,Z1235⟩,⟨Z2053,(R Z5382 u109 109),Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z6061,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4064 u15 15) u91 91),(R Z7683 u46 46),(R Z540 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4891 u78 78) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2232 111),Z5521,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3195,Z6330,Z3195,Z3195⟩⟩,⟨⟨(R u111 Z746 111),(R Z4303 u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1620 32),(R Z5002 u15 15),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5686 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,(R Z6565 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,(R Z7026 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),(R Z4683 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1907 117),(R Z5274 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R (R Z5836 u109 109) u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3950,(R Z7393 u46 46),(R u68 Z367 68)⟩,⟨Z1296,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1296,Z1296⟩,⟨(R u57 Z2102 57),(R Z5409 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),Z6126,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4089 u15 15) u109 109),(R Z7723 u46 46),(R u68 Z574 68)⟩,⟨Z1497,(R (R Z4929 u15 15) u109 109),Z1497,Z1497⟩,⟨(R u112 Z2279 112),Z5541,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3237 u47 47),Z6402,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z845 65),Z4382,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5021 u15 15) u109 109),Z1706,Z1706⟩,⟨Z2607,(R Z5721 u120 120),Z2607,Z2607⟩,⟨Z3548,(R Z6670 u64 64),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z6760 u46 46),(R u65 Z21 65)⟩,⟨Z950,Z4529,Z950,Z950⟩,⟨Z1764,(R Z5049 u15 15),Z1764,Z1764⟩,⟨Z2666,Z5760,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z192 1),Z3799,(R Z7127 u64 64),(R u1 Z192 1)⟩,⟨Z1143,(R (R (R Z4736 u15 15) u78 78) u91 91),Z1143,Z1143⟩,⟨Z1973,(R Z5309 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z5954,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4009 u78 78),(R Z7479 u46 46),(R u65 Z424 65)⟩,⟨Z1337,(R Z4848 u78 78),Z1337,Z1337⟩,⟨Z2177,(R (R Z5460 u91 91) u120 120),Z2177,Z2177⟩,⟨(R u57 Z3013 57),(R Z6230 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z639,(R Z4194 u91 91),(R (R Z7829 u46 46) u64 64),Z639⟩,⟨(R u32 Z1554 32),(R (R Z4956 u15 15) u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2445 111),(R Z5565 u109 109),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3351,(R Z6489 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z6830,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4590 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5214 u91 91) u109 109),Z1817,Z1817⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5787 u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u86 Z264 86),Z3841,(R Z7198 u46 46),(R u86 Z264 86)⟩,⟨Z1181,(R Z4772 u78 78),Z1181,Z1181⟩,⟨(R u111 Z2014 111),Z5362,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2916 57),(R Z6014 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z469,(R (R Z4038 u78 78) u124 124),(R Z7604 u64 64),Z469⟩,⟨Z1398,(R (R Z4872 u78 78) u120 120),Z1398,Z1398⟩,⟨Z2213,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6292 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4258,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z4975 u15 15) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 Z2493 112),Z5662,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3415,(R Z6531 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3708,(R Z6942 u46 46),(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4639 u109 109) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1857 68),(R Z5254 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z5816,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R Z7349 u46 46),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R (R Z4795 u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2061 112),Z5389,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2938 121),Z6082,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4076 u15 15),Z7689,(R Z545 u91 91)⟩,⟨Z1453,(R (R Z4895 u78 78) u124 124),Z1453,Z1453⟩,⟨Z2239,Z5526,Z2239,Z2239⟩,⟨Z3200,(R Z6346 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u111 Z750 111),(R Z4314 u91 91),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5008 u15 15) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5698 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R Z6588 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,Z7053,(R u68 Z164 68)⟩,⟨(R u86 Z1120 86),Z4690,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1937,(R Z5281 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z5856,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3973 u15 15) u78 78),Z7414,(R u68 Z377 68)⟩,⟨Z1305,(R Z4815 u78 78),Z1305,Z1305⟩,⟨(R u121 Z2119 121),(R Z5416 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z6146,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4104 u15 15),Z7739,(R u68 Z583 68)⟩,⟨(R u32 Z1501 32),(R Z4935 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5546,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u111 Z3254 111),Z6418,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z879,(R Z4406 u120 120),Z879,Z879⟩,⟨Z1726,(R (R Z5026 u15 15) u124 124),Z1726,Z1726⟩,⟨Z2611,(R (R Z5728 u109 109) u120 120),Z2611,Z2611⟩,⟨Z3563,(R Z6686 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6716,(R u1 Z5 1)⟩,⟨(R u86 Z897 86),Z4474,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1738,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1738,Z1738⟩,⟨Z2639,Z5742,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z169 68),Z3776,Z7072,(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),(R Z4697 u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1957,(R (R Z5288 u109 109) u120 120),Z1957,Z1957⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z5861 u124 124),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3984 u78 78),Z7435,(R u1 Z392 1)⟩,⟨Z1317,(R Z4821 u78 78),Z1317,Z1317⟩,⟨Z2145,(R (R Z5423 u91 91) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2980 121),Z6170,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4110 u15 15) u124 124),(R Z7781 u64 64),(R u68 Z592 68)⟩,⟨Z1510,(R Z4941 u15 15),Z1510,Z1510⟩,⟨(R u112 Z2386 112),Z5553,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6434 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,Z6782,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z4565,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1782,(R (R Z5054 u15 15) u124 124),Z1782,Z1782⟩,⟨Z2672,Z5774,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3823,(R Z7151 u64 64),(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4742 u15 15) u78 78),Z1161,Z1161⟩,⟨Z1978,(R (R Z5319 u91 91) u109 109),Z1978,Z1978⟩,⟨(R u117 Z2845 117),Z5974,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R (R Z4020 u78 78) u109 109),Z7495,Z436⟩,⟨Z1346,(R Z4857 u78 78),Z1346,Z1346⟩,⟨Z2184,(R (R Z5469 u91 91) u120 120),Z2184,Z2184⟩,⟨(R u121 Z3039 121),Z6249,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4218,(R (R Z7845 u46 46) u64 64),(R Z651 u109 109)⟩,⟨(R u32 Z1562 32),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z5578 u124 124),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3359,Z6497,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R Z6865 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4608 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5224,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z5794 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3861,(R (R Z7289 u46 46) u64 64),(R Z302 u15 15)⟩,⟨(R u32 Z1191 32),(R Z4778 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,Z5371,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z6034,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z490,(R Z4045 u78 78),(R Z7651 u64 64),Z490⟩,⟨(R u32 Z1412 32),(R (R Z4878 u78 78) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u111 Z2222 111),(R Z5498 u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6306,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z737,(R Z4284 u109 109),Z737,Z737⟩,⟨(R u32 Z1608 32),(R Z4992 u15 15),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u112 Z2498 112),Z5670,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3424,Z6546,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3719,(R Z6970 u64 64),(R u4 Z151 4)⟩,⟨(R u86 Z1104 86),Z4674,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1864 68),(R Z5264 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R (R Z5829 u109 109) u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,Z7368,(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z4801 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z5395 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6102,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4082 u15 15),(R Z7696 u64 64),(R u4 Z555 4)⟩,⟨Z1471,(R (R Z4902 u78 78) u124 124),Z1471,Z1471⟩,⟨Z2256,Z5533,Z2256,Z2256⟩,⟨Z3208,Z6374,Z3208,Z3208⟩⟩,⟨⟨(R u32 Z772 32),(R Z4334 u91 91),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u1 Z1674 1),(R (R Z5013 u15 15) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,Z5707,Z2582,Z2582⟩,⟨Z3495,Z6634,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,Z6733,(R u1 Z9 1)⟩,⟨Z917,Z4490,Z917,Z917⟩,⟨Z1750,(R Z5042 u15 15),Z1750,Z1750⟩,⟨Z2658,(R Z5750 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3784,(R Z7114 u46 46),(R u68 Z173 68)⟩,⟨Z1129,(R Z4718 u120 120),Z1129,Z1129⟩,⟨Z1963,Z5298,Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R Z5866 u124 124),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3992 u78 78) u91 91),(R Z7449 u46 46),(R u1 Z402 1)⟩,⟨Z1326,(R Z4825 u78 78),Z1326,Z1326⟩,⟨(R Z2161 u46 46),(R Z5429 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),Z6190,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z606,(R Z4115 u15 15),(R Z7792 u46 46),Z606⟩,⟨Z1519,(R (R Z4948 u15 15) u120 120),Z1519,Z1519⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5557,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3323,Z6453,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3621,(R Z6792 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4574 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z5194,Z1790,Z1790⟩,⟨Z2678,Z5778,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3829,(R (R Z7169 u46 46) u64 64),(R u65 Z219 65)⟩,⟨Z1172,(R (R (R Z4747 u15 15) u78 78) u120 120),Z1172,Z1172⟩,⟨(R Z2001 u47 47),Z5329,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2871,Z5986,Z2871,Z2871⟩⟩,⟨⟨Z453,(R Z4031 u78 78),Z7520,Z453⟩,⟨Z1358,(R Z4862 u78 78),Z1358,Z1358⟩,⟨Z2188,(R (R Z5473 u91 91) u109 109),Z2188,Z2188⟩,⟨Z3072,Z6266,Z3072,Z3072⟩⟩,⟨⟨Z657,Z4230,Z657,Z657⟩,⟨Z1571,(R Z4967 u15 15),Z1571,Z1571⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z5582 u120 120),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3382,Z6514,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R Z6879 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4619,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5231 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z5805,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,Z3868,(R Z7316 u46 46),Z328⟩,⟨(R Z1205 u22 22),(R Z4783 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2040,(R Z5378 u120 120),Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z6050,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4056 u15 15),(R Z7674 u46 46),(R Z515 u15 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4882 u78 78) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2226 111),(R (R Z5506 u91 91) u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6318,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4297 u120 120),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1614 32),(R (R Z4999 u15 15) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5679,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z6554 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R Z7008 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1110 86),(R Z4680 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1885 53),Z5268,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R (R Z5833 u109 109) u120 120),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3919,(R Z7384 u46 46),(R u68 Z361 68)⟩,⟨Z1288,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z5405 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z6118,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4086 u15 15),(R Z7708 u46 46),(R u4 Z563 4)⟩,⟨Z1476,(R Z4926 u15 15),Z1476,Z1476⟩,⟨(R Z2267 u48 48),(R Z5538 u120 120),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3233 u64 64),(R Z6386 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4362 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5018 u15 15) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z5715,Z2601,Z2601⟩,⟨Z3503,Z6654,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z6747 u64 64),(R u1 Z16 1)⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨Z1761,(R Z5046 u15 15),Z1761,Z1761⟩,⟨Z2662,Z5755,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3793,Z7122,(R u1 Z180 1)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z1970,(R Z5303 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z5871 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4002 u78 78),(R Z7470 u46 46),(R u65 Z418 65)⟩,⟨Z1331,(R (R Z4845 u78 78) u120 120),Z1331,Z1331⟩,⟨Z2174,(R Z5455 u91 91),Z2174,Z2174⟩,⟨(R u57 Z3010 57),Z6214,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z619,(R Z4119 u15 15),(R (R Z7814 u46 46) u64 64),Z619⟩,⟨(R u86 Z1544 86),(R (R Z4952 u15 15) u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z5562 u109 109) u120 120),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3337,Z6474,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z6825 u46 46),Z35⟩,⟨(R u4 Z986 4),Z4585,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5207,Z1814,Z1814⟩,⟨Z2684,(R Z5784 u120 120),Z2684,Z2684⟩⟩,⟨⟨Z250,Z3837,(R Z7184 u46 46),Z250⟩,⟨Z1178,(R Z4768 u78 78),Z1178,Z1178⟩,⟨(R u111 Z2008 111),Z5339,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2882,Z6002,Z2882,Z2882⟩⟩,⟨⟨Z462,(R (R Z4035 u78 78) u120 120),(R Z7577 u64 64),Z462⟩,⟨Z1367,(R Z4867 u78 78),Z1367,Z1367⟩,⟨Z2198,(R Z5480 u91 91),Z2198,Z2198⟩,⟨(R Z3077 u64 64),(R Z6280 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z664,Z4246,Z664,Z664⟩,⟨Z1599,(R (R Z4971 u15 15) u109 109),Z1599,Z1599⟩,⟨(R u112 (R u111 Z2490 111) 112),Z5586,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3388,Z6526,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R Z6916 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4635 u109 109) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),Z5247,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z5812 u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,Z3876,(R Z7339 u46 46),Z333⟩,⟨(R u57 Z1239 57),(R (R Z4791 u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u48 48),(R Z5386 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2934 121),Z6074,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z541,(R Z4066 u15 15),(R (R Z7684 u46 46) u64 64),Z541⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4892 u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2233 111),Z5522,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3196,(R Z6334 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u111 Z747 111),Z4305,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1623 32),(R Z5003 u15 15),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5693,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z6566 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,(R Z7030 u64 64),(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),Z4685,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1919 u109 109),Z5275,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2754 53),(R Z5837 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3954,(R (R Z7394 u46 46) u64 64),(R u68 Z371 68)⟩,⟨Z1299,(R (R Z4811 u78 78) u91 91),Z1299,Z1299⟩,⟨Z2105,(R (R Z5412 u120 120) u124 124),Z2105,Z2105⟩,⟨(R u57 Z2952 57),Z6129,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4090 u15 15) u109 109),(R Z7728 u46 46),(R u68 Z577 68)⟩,⟨Z1498,(R Z4931 u15 15),Z1498,Z1498⟩,⟨(R u112 Z2281 112),Z5542,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u111 Z3243 111),Z6406,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4390 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5023 u15 15),Z1712,Z1712⟩,⟨Z2608,(R Z5722 u124 124),Z2608,Z2608⟩,⟨Z3550,(R Z6674 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6764,(R u65 Z22 65)⟩,⟨Z956,Z4530,Z956,Z956⟩,⟨Z1765,(R Z5050 u15 15),Z1765,Z1765⟩,⟨Z2667,(R Z5762 u109 109),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3800,(R Z7133 u46 46),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4737 u15 15) u78 78),Z1146,Z1146⟩,⟨Z1974,(R Z5311 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2821 53),Z5958,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4011 u78 78),(R Z7482 u64 64),(R u65 Z427 65)⟩,⟨Z1338,(R Z4849 u78 78),Z1338,Z1338⟩,⟨Z2178,(R (R Z5461 u91 91) u124 124),Z2178,Z2178⟩,⟨(R u57 Z3014 57),Z6234,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4198,(R Z7832 u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R (R Z4957 u15 15) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2446 111),Z5572,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3352,(R Z6490 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z6831,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4598,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5216 u91 91),Z1818,Z1818⟩,⟨(R (R Z2714 u120 120) u124 124),Z5788,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u86 Z270 86),Z3854,(R Z7226 u64 64),(R u86 Z270 86)⟩,⟨Z1182,(R Z4773 u78 78),Z1182,Z1182⟩,⟨(R u111 Z2018 111),Z5363,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2917 57),(R Z6016 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z470,(R (R Z4039 u78 78) u124 124),Z7633,Z470⟩,⟨(R u32 Z1400 32),(R (R Z4873 u78 78) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2215 u47 47),(R (R Z5486 u91 91) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6294,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4266,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1603 u96 96),(R (R Z4976 u15 15) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u112 Z2494 112),(R Z5664 u109 109),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3417,Z6533,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3710,(R Z6945 u64 64),(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4640 u109 109) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1859 68),Z5257,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z5823 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R Z7352 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R (R Z4796 u78 78) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2067 112),(R Z5391 u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2939 121),(R Z6086 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,(R Z4077 u15 15),Z7691,Z546⟩,⟨Z1459,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1459,Z1459⟩,⟨Z2242,Z5527,Z2242,Z2242⟩,⟨Z3201,Z6350,Z3201,Z3201⟩⟩,⟨⟨(R u111 Z751 111),(R Z4322 u91 91),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5009 u15 15) u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2560,(R Z5699 u124 124),Z2560,Z2560⟩,⟨Z3472,Z6594,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,Z7058,(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),Z4691,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1945 u46 46),(R Z5282 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z5857 u120 120) u124 124),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3974 u15 15) u78 78),(R Z7419 u46 46),(R u68 Z378 68)⟩,⟨Z1310,(R Z4816 u78 78),Z1310,Z1310⟩,⟨(R Z2131 u109 109),Z5417,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2956 57),Z6150,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4105 u15 15) u120 120),(R Z7740 u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1503 32),(R Z4936 u15 15),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5547 u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u111 Z3256 111),Z6422,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4410 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1729,(R Z5027 u15 15),Z1729,Z1729⟩,⟨Z2613,(R (R Z5729 u109 109) u124 124),Z2613,Z2613⟩,⟨Z3564,(R Z6694 u46 46),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z6725,(R u1 Z6 1)⟩,⟨(R u86 Z901 86),Z4478,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1743,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1743,Z1743⟩,⟨Z2645,(R (R Z5747 u120 120) u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z170 68),Z3778,(R Z7078 u46 46),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),(R Z4699 u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1959,(R (R Z5289 u109 109) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2787 117),Z5862,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3986 u78 78),(R Z7440 u46 46),(R u1 Z395 1)⟩,⟨Z1320,(R (R Z4822 u78 78) u120 120),Z1320,Z1320⟩,⟨Z2151,(R Z5426 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z6174,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z595,(R (R Z4112 u15 15) u124 124),(R Z7783 u46 46),Z595⟩,⟨(R u32 Z1512 32),(R Z4942 u15 15),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 Z2388 112),Z5554,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3317,Z6442,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z6783,(R u65 Z28 65)⟩,⟨Z970,Z4566,Z970,Z970⟩,⟨Z1787,(R (R Z5055 u15 15) u124 124),Z1787,Z1787⟩,⟨Z2673,(R Z5775 u120 120),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3826,(R Z7159 u46 46),(R u65 Z213 65)⟩,⟨Z1163,(R (R (R Z4743 u15 15) u78 78) u109 109),Z1163,Z1163⟩,⟨Z1984,(R (R Z5323 u91 91) u120 120),Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z5978,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,(R Z4026 u78 78),Z7506,Z440⟩,⟨Z1347,(R Z4858 u78 78),Z1347,Z1347⟩,⟨Z2185,(R (R Z5470 u91 91) u124 124),Z2185,Z2185⟩,⟨Z3060,Z6250,Z3060,Z3060⟩⟩,⟨⟨Z653,(R Z4221 u109 109),(R (R Z7851 u46 46) u64 64),Z653⟩,⟨Z1564,(R (R (R Z4963 u15 15) u91 91) u124 124),Z1564,Z1564⟩,⟨(R u112 (R u111 Z2483 111) 112),Z5579,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3373,Z6506,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R Z6870 u46 46),Z88⟩,⟨(R u68 Z1010 68),(R Z4609 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5225,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z5795 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3862,Z7297,(R Z303 u15 15)⟩,⟨Z1192,(R (R Z4780 u78 78) u120 120),Z1192,Z1192⟩,⟨Z2030,Z5372,Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z6038,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4047 u78 78),(R Z7656 u46 46),(R Z491 u78 78)⟩,⟨(R u32 Z1413 32),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2223,(R (R (R Z5503 u91 91) u120 120) u124 124),Z2223,Z2223⟩,⟨Z3158,Z6309,Z3158,Z3158⟩⟩,⟨⟨(R u111 Z738 111),Z4290,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1609 32),(R Z4993 u15 15),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 Z2499 112),Z5671,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3425,Z6549,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z6981 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1105 86),Z4676,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1871,(R Z5265 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z5830 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R Z7369 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R Z4802 u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5396 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),Z6106,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4083 u15 15),(R Z7701 u46 46),(R u4 Z557 4)⟩,⟨Z1472,(R Z4903 u78 78),Z1472,Z1472⟩,⟨Z2258,(R Z5534 u109 109),Z2258,Z2258⟩,⟨Z3209,Z6377,Z3209,Z3209⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4346 u91 91),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1680,(R Z5015 u15 15),Z1680,Z1680⟩,⟨Z2585,Z5708,Z2585,Z2585⟩,⟨Z3496,(R Z6638 u46 46),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z6737,(R u1 Z11 1)⟩,⟨Z928,(R Z4498 u120 120),Z928,Z928⟩,⟨Z1752,(R (R Z5043 u15 15) u120 120),Z1752,Z1752⟩,⟨Z2659,(R Z5751 u124 124),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3786,Z7118,(R u68 Z174 68)⟩,⟨Z1130,(R Z4722 u124 124),Z1130,Z1130⟩,⟨Z1965,(R Z5299 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z5868,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3994 u78 78),(R Z7452 u64 64),(R u1 Z404 1)⟩,⟨Z1328,(R Z4838 u78 78),Z1328,Z1328⟩,⟨Z2164,(R Z5430 u91 91),Z2164,Z2164⟩,⟨(R u57 Z3001 57),Z6193,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z607,(R Z4116 u15 15),(R (R Z7793 u46 46) u64 64),Z607⟩,⟨(R u86 Z1531 86),(R (R Z4949 u15 15) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5558,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3325,Z6454,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z6802 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4578 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z5199,Z1799,Z1799⟩,⟨Z2680,(R Z5779 u120 120),Z2680,Z2680⟩⟩,⟨⟨Z225,Z3830,(R Z7172 u64 64),Z225⟩,⟨Z1175,(R (R (R Z4748 u15 15) u78 78) u124 124),Z1175,Z1175⟩,⟨(R Z2002 u47 47),Z5331,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2878,Z5989,Z2878,Z2878⟩⟩,⟨⟨Z456,(R Z4032 u78 78),(R Z7521 u64 64),Z456⟩,⟨Z1363,(R (R Z4864 u78 78) u120 120),Z1363,Z1363⟩,⟨Z2189,(R Z5475 u91 91),Z2189,Z2189⟩,⟨(R Z3073 u64 64),Z6270,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,Z4234,Z658,Z658⟩,⟨Z1593,(R Z4968 u15 15),Z1593,Z1593⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z5583 u120 120),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3384,Z6515,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R (R Z6880 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4626 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R Z5232 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z5806,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z3873,Z7323,Z329⟩,⟨(R u86 Z1209 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2042,(R Z5379 u124 124),Z2042,Z2042⟩,⟨(R u121 Z2930 121),Z6054,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4060 u15 15),(R Z7677 u64 64),Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4889 u78 78),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2228 111),(R (R Z5507 u91 91) u124 124),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6322,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4298 u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1617 32),(R Z5000 u15 15),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5683 u109 109) u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,Z6561,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3730,(R Z7015 u64 64),(R u4 Z156 4)⟩,⟨(R u86 Z1113 86),(R Z4681 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1900 117),(R Z5269 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R (R Z5834 u109 109) u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3930,(R Z7388 u46 46),(R u68 Z365 68)⟩,⟨Z1290,(R (R Z4807 u78 78) u91 91),Z1290,Z1290⟩,⟨(R u57 Z2097 57),Z5407,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2949 57),Z6122,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4087 u15 15),(R Z7711 u64 64),(R u4 Z564 4)⟩,⟨Z1495,(R Z4927 u15 15),Z1495,Z1495⟩,⟨(R Z2268 u48 48),(R Z5539 u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6394,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4366 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5019 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z5716,Z2602,Z2602⟩,⟨Z3505,(R Z6658 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z6751,(R u1 Z18 1)⟩,⟨Z941,Z4514,Z941,Z941⟩,⟨Z1762,(R (R Z5047 u15 15) u120 120),Z1762,Z1762⟩,⟨Z2663,Z5756,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z181 1),Z3794,(R Z7124 u46 46),(R u1 Z181 1)⟩,⟨Z1135,(R (R Z4734 u15 15) u78 78),Z1135,Z1135⟩,⟨Z1971,(R Z5304 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R Z5872 u124 124),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4003 u78 78),(R Z7475 u46 46),(R u65 Z421 65)⟩,⟨Z1335,(R (R Z4846 u78 78) u124 124),Z1335,Z1335⟩,⟨Z2175,(R (R Z5456 u91 91) u109 109),Z2175,Z2175⟩,⟨(R u57 Z3011 57),(R Z6218 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4120 u15 15),(R Z7817 u64 64),(R Z620 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z4954 u15 15) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z5563 u109 109) u124 124),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3339,(R Z6478 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R Z6828 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4586,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5208 u91 91),Z1815,Z1815⟩,⟨Z2689,(R Z5785 u120 120),Z2689,Z2689⟩⟩,⟨⟨(R Z251 u22 22),Z3839,Z7189,(R Z251 u22 22)⟩,⟨Z1179,(R (R Z4769 u78 78) u91 91),Z1179,Z1179⟩,⟨Z2010,(R Z5355 u109 109),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z6006,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4036 u78 78) u120 120),(R Z7587 u64 64),Z464⟩,⟨Z1394,(R (R Z4868 u78 78) u109 109),Z1394,Z1394⟩,⟨(R Z2210 u47 47),(R (R Z5482 u91 91) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3078 u64 64),Z6286,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z666,Z4250,Z666,Z666⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z4973 u15 15),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2491 112),(R Z5655 u109 109),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3390,(R Z6529 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3697,(R Z6928 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4637 u109 109) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),Z5249,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2734 53),(R Z5813 u120 120),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z334,Z3877,Z7343,Z334⟩,⟨(R u57 Z1242 57),(R Z4793 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u48 48),(R Z5387 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2936 121),Z6077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4068 u15 15),(R Z7687 u64 64),(R Z543 u91 91)⟩,⟨Z1447,(R Z4893 u78 78),Z1447,Z1447⟩,⟨(R u111 Z2234 111),Z5523,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3197,(R Z6336 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z748,Z4306,Z748,Z748⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5004 u15 15) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5695 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,Z6578,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,(R (R Z7033 u46 46) u64 64),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),Z4686,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1924,Z5276,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z5854 u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3958 u120 120),(R Z7397 u64 64),(R u68 Z372 68)⟩,⟨Z1300,(R (R Z4812 u78 78) u91 91),Z1300,Z1300⟩,⟨(R u121 Z2112 121),(R Z5414 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2953 57),Z6130,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4092 u15 15) u109 109),(R (R Z7729 u46 46) u64 64),(R u68 Z580 68)⟩,⟨Z1499,(R Z4932 u15 15),Z1499,Z1499⟩,⟨(R Z2292 u124 124),(R Z5543 u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u111 Z3245 111),Z6409,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z864,(R Z4392 u109 109),Z864,Z864⟩,⟨Z1720,(R Z5024 u15 15),Z1720,Z1720⟩,⟨Z2609,Z5723,Z2609,Z2609⟩,⟨Z3553,Z6682,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z6769,(R u65 Z23 65)⟩,⟨(R Z964 u91 91),(R Z4538 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1770,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1770,Z1770⟩,⟨Z2668,(R (R Z5764 u109 109) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R Z7141 u46 46),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z4739 u15 15) u78 78),Z1151,Z1151⟩,⟨Z1975,Z5312,Z1975,Z1975⟩,⟨(R u53 Z2822 53),Z5962,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4012 u78 78),(R Z7484 u46 46),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z4851 u78 78) u109 109),Z1339,Z1339⟩,⟨Z2180,(R Z5462 u91 91),Z2180,Z2180⟩,⟨(R u57 Z3015 57),Z6238,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4206,(R Z7836 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R (R (R Z4958 u15 15) u91 91) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2447 111),(R Z5573 u120 120),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3353,Z6493,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R Z6835 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4599,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5219 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u124 124),(R Z5790 u109 109),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3858,(R Z7247 u64 64),(R Z276 u78 78)⟩,⟨(R u32 Z1187 32),(R Z4774 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2020 111),Z5364,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2918 57),Z6022,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z482,(R (R Z4040 u78 78) u124 124),Z7637,Z482⟩,⟨(R u32 Z1401 32),(R Z4874 u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,(R (R Z5487 u91 91) u109 109),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6298,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z732,Z4272,Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z4977 u15 15),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 Z2495 112),Z5666,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3418,Z6537,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3712,Z6953,(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4641 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),Z5258,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R (R Z5825 u109 109) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R Z7358 u46 46),(R u4 Z341 4)⟩,⟨Z1256,(R Z4797 u78 78),Z1256,Z1256⟩,⟨(R u112 Z2071 112),(R Z5392 u109 109),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2941 121),Z6094,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4078 u15 15),Z7692,(R u4 Z548 4)⟩,⟨Z1464,(R (R Z4899 u78 78) u120 120),Z1464,Z1464⟩,⟨Z2245,(R Z5529 u124 124),Z2245,Z2245⟩,⟨Z3205,Z6358,Z3205,Z3205⟩⟩,⟨⟨Z752,(R Z4326 u91 91),Z752,Z752⟩,⟨(R u1 Z1663 1),(R Z5010 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R (R Z5702 u120 120) u124 124),Z2573,Z2573⟩,⟨Z3488,(R Z6614 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R Z7064 u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1122 86),Z4692,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1948 u46 46),Z5283,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),(R Z5858 u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3975 u15 15) u78 78),(R Z7430 u46 46),(R u68 Z379 68)⟩,⟨Z1311,(R Z4817 u78 78),Z1311,Z1311⟩,⟨Z2136,(R Z5419 u91 91),Z2136,Z2136⟩,⟨(R u121 Z2977 121),(R Z6154 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4106 u15 15) u120 120),(R Z7764 u46 46),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),(R (R Z4937 u15 15) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2320 u46 46),(R Z5548 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u111 Z3257 111),Z6425,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z887 u22 22),Z4414,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1734,(R Z5028 u15 15),Z1734,Z1734⟩,⟨Z2623,(R Z5730 u109 109),Z2623,Z2623⟩,⟨Z3566,(R (R Z6698 u46 46) u64 64),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R Z6730 u64 64),(R u1 Z7 1)⟩,⟨(R u86 Z908 86),(R Z4482 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1746,(R (R Z5034 u15 15) u109 109),Z1746,Z1746⟩,⟨Z2648,(R Z5748 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z171 68),Z3780,(R Z7081 u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),Z4702,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1961,(R Z5290 u109 109),Z1961,Z1961⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z5864 u120 120),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3988 u78 78),Z7442,(R u1 Z396 1)⟩,⟨Z1322,(R (R Z4823 u78 78) u124 124),Z1322,Z1322⟩,⟨(R Z2157 u46 46),(R (R Z5427 u91 91) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),Z6178,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z599,(R Z4113 u15 15),(R Z7786 u64 64),Z599⟩,⟨(R u32 Z1513 32),(R (R Z4944 u15 15) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2391,(R Z5555 u120 120),Z2391,Z2391⟩,⟨Z3319,(R Z6446 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z6787,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4567,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5056 u15 15),Z1788,Z1788⟩,⟨Z2675,(R Z5776 u124 124),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3827,(R Z7166 u64 64),(R u65 Z214 65)⟩,⟨Z1164,(R (R Z4745 u15 15) u78 78),Z1164,Z1164⟩,⟨(R Z1998 u47 47),(R Z5325 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),Z5982,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z446,(R Z4027 u78 78),Z7513,Z446⟩,⟨Z1349,(R Z4859 u78 78),Z1349,Z1349⟩,⟨Z2186,(R Z5471 u91 91),Z2186,Z2186⟩,⟨Z3062,Z6253,Z3062,Z3062⟩⟩,⟨⟨Z654,(R Z4222 u109 109),Z654,Z654⟩,⟨Z1566,(R (R Z4964 u15 15) u91 91),Z1566,Z1566⟩,⟨(R u112 (R u111 Z2484 111) 112),Z5580,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3375,Z6510,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3675,(R Z6874 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4610 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5227 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z5802,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z321,Z3864,(R Z7303 u46 46),Z321⟩,⟨(R u32 Z1200 32),(R (R Z4781 u78 78) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2033,(R Z5374 u109 109),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z6042,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4048 u78 78),(R Z7659 u64 64),(R Z492 u78 78)⟩,⟨Z1418,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1418,Z1418⟩,⟨Z2224,(R (R Z5504 u91 91) u120 120),Z2224,Z2224⟩,⟨(R (R Z3179 u46 46) u64 64),Z6310,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z739,Z4291,Z739,Z739⟩,⟨(R u32 Z1611 32),(R (R Z4994 u15 15) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2500 112),(R Z5672 u109 109),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3427,Z6550,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R Z6991 u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1107 86),(R Z4678 u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u53 Z1874 53),Z5266,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z5831 u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R Z7373 u46 46),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R Z4803 u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z5403,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2946,Z6110,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R Z4084 u15 15),Z7703,(R u4 Z560 4)⟩,⟨Z1473,(R (R Z4922 u15 15) u91 91),Z1473,Z1473⟩,⟨(R Z2264 u48 48),Z5536,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3211,Z6378,Z3211,Z3211⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4354 u91 91) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5016 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z5709 u109 109),Z2598,Z2598⟩,⟨Z3498,Z6646,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,Z6738,(R u1 Z12 1)⟩,⟨Z935,(R Z4502 u124 124),Z935,Z935⟩,⟨Z1755,(R (R Z5044 u15 15) u124 124),Z1755,Z1755⟩,⟨Z2660,Z5752,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3787,Z7119,Z175⟩,⟨Z1131,(R Z4726 u124 124),Z1131,Z1131⟩,⟨Z1966,(R Z5300 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R (R Z5869 u120 120) u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3996 u78 78),(R Z7457 u46 46),(R u1 Z405 1)⟩,⟨Z1329,(R Z4839 u78 78),Z1329,Z1329⟩,⟨Z2166,(R Z5444 u91 91),Z2166,Z2166⟩,⟨(R u57 Z3002 57),Z6206,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z609,(R Z4117 u15 15),(R Z7802 u64 64),Z609⟩,⟨Z1533,(R Z4950 u15 15),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z5560 u109 109),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3327,Z6466,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z6809,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4579 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5200 u109 109),Z1808,Z1808⟩,⟨Z2681,(R Z5780 u124 124),Z2681,Z2681⟩⟩,⟨⟨Z228,Z3833,Z7175,Z228⟩,⟨Z1176,(R (R Z4749 u15 15) u78 78),Z1176,Z1176⟩,⟨(R Z2003 u47 47),(R Z5332 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2880 u64 64),Z5990,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4033 u78 78) u120 120),Z7533,Z459⟩,⟨Z1364,(R (R Z4865 u78 78) u124 124),Z1364,Z1364⟩,⟨Z2193,(R (R Z5477 u91 91) u120 120),Z2193,Z2193⟩,⟨(R Z3074 u64 64),Z6274,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,(R Z4238 u120 120),Z660,Z660⟩,⟨Z1594,(R Z4969 u15 15),Z1594,Z1594⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z5584 u124 124),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3385,(R Z6517 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,(R Z6883 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4633 u109 109) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5233,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z5807 u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z3874,(R Z7328 u46 46),Z330⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4785 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2052 u48 48),Z5381,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),Z6058,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4062 u15 15) u91 91),(R Z7681 u64 64),(R Z518 u15 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4890 u78 78) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2230,(R Z5508 u91 91),Z2230,Z2230⟩,⟨(R Z3183 u46 46),Z6326,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z745,(R Z4302 u124 124),Z745,Z745⟩,⟨(R u32 Z1618 32),(R Z5001 u15 15),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5684 u109 109) u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,Z6562,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R Z7021 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1114 86),(R Z4682 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1903 117),Z5271,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R (R Z5835 u109 109) u124 124),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3943 u109 109),(R Z7391 u64 64),(R u68 Z366 68)⟩,⟨Z1294,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1294,Z1294⟩,⟨(R u57 Z2100 57),(R Z5408 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),Z6125,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4088 u15 15),(R Z7719 u46 46),(R u4 Z566 4)⟩,⟨Z1496,(R Z4928 u15 15),Z1496,Z1496⟩,⟨(R u112 Z2269 112),Z5540,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6398 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4367 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5020 u15 15),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2606,(R Z5717 u109 109),Z2606,Z2606⟩,⟨Z3540,Z6666,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z6755,(R u65 Z20 65)⟩,⟨Z942,Z4520,Z942,Z942⟩,⟨Z1763,(R (R Z5048 u15 15) u124 124),Z1763,Z1763⟩,⟨Z2665,(R Z5758 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3797,Z7126,(R u1 Z186 1)⟩,⟨Z1137,(R (R Z4735 u15 15) u78 78),Z1137,Z1137⟩,⟨Z1972,(R (R Z5307 u120 120) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2819 53),Z5914,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4008 u78 78),(R Z7478 u64 64),(R u65 Z422 65)⟩,⟨Z1336,(R Z4847 u78 78),Z1336,Z1336⟩,⟨Z2176,(R Z5458 u91 91),Z2176,Z2176⟩,⟨(R u57 Z3012 57),Z6226,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4190,(R Z7826 u64 64),(R Z621 u15 15)⟩,⟨Z1553,(R (R Z4955 u15 15) u91 91),Z1553,Z1553⟩,⟨(R u111 Z2444 111),(R Z5564 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3341,Z6486,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z6829,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4587,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z5212 u91 91),Z1816,Z1816⟩,⟨Z2690,(R Z5786 u124 124),Z2690,Z2690⟩⟩,⟨⟨(R Z254 u22 22),Z3840,Z7193,(R Z254 u22 22)⟩,⟨Z1180,(R Z4770 u78 78),Z1180,Z1180⟩,⟨(R u111 Z2012 111),Z5357,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2914 57),Z6010,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z466,(R (R Z4037 u78 78) u124 124),Z7595,Z466⟩,⟨(R u32 Z1395 32),(R Z4870 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2212 u47 47),(R (R (R Z5484 u91 91) u109 109) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6290 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,(R Z4254 u91 91),Z669,Z669⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z4974 u15 15),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2492 112),Z5661,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3413,(R Z6530 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3707,Z6940,(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4638 u109 109) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1854 68),(R Z5250 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z5815 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,Z7344,(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R Z4794 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2058 112),Z5388,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2937 121),Z6078,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4074 u15 15),Z7688,(R Z544 u91 91)⟩,⟨Z1450,(R (R Z4894 u78 78) u120 120),Z1450,Z1450⟩,⟨Z2235,(R Z5524 u109 109),Z2235,Z2235⟩,⟨Z3199,Z6342,Z3199,Z3199⟩⟩,⟨⟨(R u111 Z749 111),Z4310,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5006 u15 15),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5697,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z6586 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,(R Z7036 u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),Z4689,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1925,(R Z5277 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2756 53),Z5855,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3963 u124 124),(R Z7407 u46 46),(R u68 Z373 68)⟩,⟨Z1302,(R Z4814 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2117 121),(R Z5415 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),Z6142,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4100 u15 15),(R Z7732 u64 64),(R u68 Z581 68)⟩,⟨Z1500,(R (R Z4933 u15 15) u120 120),Z1500,Z1500⟩,⟨(R (R Z2316 u46 46) u47 47),Z5545,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u111 Z3247 111),Z6410,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z873,Z4398,Z873,Z873⟩,⟨Z1723,(R (R Z5025 u15 15) u120 120),Z1723,Z1723⟩,⟨Z2610,Z5724,Z2610,Z2610⟩,⟨Z3557,(R Z6685 u64 64),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z6775 u46 46),(R u65 Z24 65)⟩,⟨Z966,(R Z4542 u124 124),Z966,Z966⟩,⟨Z1771,(R (R Z5052 u15 15) u120 120),Z1771,Z1771⟩,⟨Z2670,(R (R Z5765 u109 109) u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3806,(R Z7144 u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z4740 u15 15) u78 78),Z1158,Z1158⟩,⟨Z1976,(R Z5313 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z5966,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4016 u78 78),(R (R Z7485 u46 46) u64 64),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z4855 u78 78) u120 120),Z1340,Z1340⟩,⟨Z2182,(R Z5463 u91 91),Z2182,Z2182⟩,⟨(R u121 Z3036 121),Z6242,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4210,(R (R Z7839 u46 46) u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),(R (R Z4960 u15 15) u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z5576,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3355,Z6494,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,(R Z6844 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4604,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5221 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z5792 u109 109) u120 120),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z3859,Z7255,Z281⟩,⟨Z1189,(R Z4775 u78 78),Z1189,Z1189⟩,⟨(R u111 Z2021 111),(R Z5365 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2920 57),(R Z6026 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4042 u78 78),(R Z7639 u46 46),(R Z487 u78 78)⟩,⟨Z1404,(R Z4875 u78 78),Z1404,Z1404⟩,⟨(R u111 Z2220 111),(R Z5494 u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6302,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 Z735 111),Z4274,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R Z1605 u91 91),(R Z4978 u15 15),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u112 Z2496 112),(R Z5668 u120 120),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3420,Z6541,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3713,(R Z6958 u64 64),(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),(R Z4642 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),Z5259,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z5826 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,Z7360,(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R Z4798 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u120 120),(R (R Z5393 u109 109) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2942 121),(R Z6098 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4080 u15 15),(R Z7693 u46 46),(R u4 Z551 4)⟩,⟨Z1469,(R (R Z4900 u78 78) u120 120),Z1469,Z1469⟩,⟨Z2250,Z5531,Z2250,Z2250⟩,⟨Z3206,Z6361,Z3206,Z3206⟩⟩,⟨⟨Z758,(R Z4330 u91 91),Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5011 u15 15),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,(R Z5704 u120 120),Z2576,Z2576⟩,⟨Z3489,(R Z6626 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R Z7067 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1123 86),(R Z4694 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1949 u46 46),Z5284,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R Z5859 u120 120),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,(R (R Z3976 u15 15) u78 78),(R Z7433 u64 64),Z387⟩,⟨Z1313,(R (R Z4818 u78 78) u109 109),Z1313,Z1313⟩,⟨Z2138,(R Z5421 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2978 121),Z6162,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4107 u15 15) u120 120),(R (R Z7765 u46 46) u64 64),(R u68 Z589 68)⟩,⟨Z1506,(R Z4938 u15 15),Z1506,Z1506⟩,⟨(R Z2321 u47 47),Z5550,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3259,Z6426,Z3259,Z3259⟩⟩,⟨⟨Z888,Z4418,Z888,Z888⟩,⟨Z1735,(R (R Z5030 u15 15) u109 109),Z1735,Z1735⟩,⟨Z2634,(R Z5731 u109 109),Z2634,Z2634⟩,⟨Z3568,(R Z6709 u64 64),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31080 ok31080)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s41344 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 990900780007997466) (lf 155653)) (node (lf 30239724199971) (lf 125351037190151) (lf 30239724199971) (lf 30239724199971)) (node (lf 139650796044462) (lf 1035923578652377134) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 1022421579353014298) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 3408183) (lf 990896383974686776) (lf 13624369291)) (node (lf 103915728511147) (lf 963869282075574300) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 1026922976333217846) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 140754334187576) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 139646433230876) (lf 3557187619) (lf 3557187619)) (node (lf 122609439694991) (lf 9371900864724097204300) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153052362061512880) (lf 140754334449752) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 2080595983) (lf 126452897726492) (lf 2080595983) (lf 2080595983)) (node (lf 105015911276699) (lf 8486457123895660675102) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 9372081021903331885156) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798329) (lf 990888684574605326) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1044956070835716132) (lf 1597579)) (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 9371909855430677545006) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022431475628900388) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112161729937549) (lf 3547567) (lf 1153029269363392572) (lf 112161729937549)) (node (lf 8707655931444491223180) (lf 138546787041308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521091) (lf 1135024762163740726) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 138003474776124) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363716799950764785700) (lf 7822203200455068467230) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12396644407632368042000) (lf 9298122896727891165262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007267) (lf 7010438364923710062604) (lf 2007267) (lf 2007267))) (node (node (lf 855771350710796430) (lf 1134993976576671774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064438813) (lf 9298194927933650157598) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153056760108089528) (lf 1153040261392826382) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1630343) (lf 3178785) (lf 999900284157624368) (lf 1630343)) (node (lf 15637815465) (lf 783720896249823260) (lf 15637815465) (lf 15637815465)) (node (lf 117111747322053) (lf 7822257255745224917044) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1022435873809694758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6420178585566483398790) (lf 3359055) (lf 990906279982137406) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 1026932871938015260) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 7822347331036307374138) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 124809469476926) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253527) (lf 3506557) (lf 1253527) (lf 1253527)) (node (lf 31339772796951) (lf 954849988058726430) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 1144030862041104468) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 990896381021896716) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422855203) (lf 98965106982964) (lf 3422855203) (lf 3422855203)) (node (lf 139100905971885) (lf 1135001672419295276) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564368537) (lf 1022421578547707918) (lf 14564368537) (lf 14564368537)) (node (lf 141304224719069) (lf 1153018271696814102) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1646745) (lf 3440941) (lf 999907980739133488) (lf 1646745)) (node (lf 11611234443) (lf 837765192095219740) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 9371909858729212428340) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 1044959919931719728) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3211609) (lf 140752388145222) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 1135023662652096540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1135009369000984634) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 1044959921408114758) (lf 17248936113) (lf 17248936113))) (node (node (lf 85232590957989897477251082) (lf 9060139036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 14832836821) (lf 125351037239386) (lf 14832836821) (lf 14832836821)) (node (lf 8523800679) (lf 7231799294908138962958) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517145063587) (lf 1135019265344110668) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 963864884700430380) (lf 8523341871) (lf 8523341871)) (node (lf 140202699514015) (lf 1022421579084578838) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358953151) (lf 122060555862038) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 140752253567002) (lf 155659)) (node (lf 88859811120682653817520134) (lf 125351037239303) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358201) (lf 837765194645454894) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 138003474497562) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 3178809) (lf 999907981276004408) (lf 42334217805837)) (node (lf 103915460059277) (lf 1035926877187244060) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 1144026463994478646) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1022424880169648188) (lf 1859787) (lf 1859787))) (node (node (lf 14295441555) (lf 3424615) (lf 14295441555) (lf 14295441555)) (node (lf 3691405331) (lf 1144040757645852700) (lf 3691405331) (lf 3691405331)) (node (lf 131406606491791) (lf 1035940071327088716) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 138004280344680) (lf 958547) (lf 958547))) (node (node (lf 4228112399) (lf 139646432673797) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029082) (lf 86867861782558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985273) (lf 7674692289463813898254) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 873787397950750854) (lf 3326223) (lf 1153018272770555942) (lf 873787397950750854)) (node (lf 7046766629) (lf 86865042718748) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 1026916379263762478) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81604190059559036492267526) (lf 3260741) (lf 999913479102660668) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 954865381221548060) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 125351037239350) (lf 13758980235) (lf 13758980235)) (node (lf 1941677) (lf 1044959920737026108) (lf 1941677) (lf 1941677))) (node (node (lf 118208171532435) (lf 3473779) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 810734797969588254) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 1135020364117262414) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 1153006176397639692) (lf 2023651) (lf 2023651))) (node (node (lf 999903581552427150) (lf 94567060471852) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094074909) (lf 783720899605282860) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 124809469067276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 6125012669280108625942) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598033) (lf 3326241) (lf 990895283926171696) (lf 598033)) (node (lf 3154485291) (lf 918828887084204060) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404162) (lf 8412553066105004310580) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257893) (lf 140752723427366) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 122060556189758) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 954876376337989660) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 1022425980218163268) (lf 1958095) (lf 1958095))) (node (node (lf 1777817) (lf 3408255) (lf 1777817) (lf 1777817)) (node (lf 34638307581975) (lf 1035914782559354910) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1144030862041153620) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 990900779068473356) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013838499) (lf 9060433974) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 837764094731173932) (lf 138551150198956) (lf 138551150198956)) (node (lf 1558312547386998810) (lf 138003474399246) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 139104664395965) (lf 7674692293861860409366) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006739467) (lf 3440943) (lf 1153035865627951152) (lf 1006739467)) (node (lf 12550758563) (lf 963865983540641820) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 1135006070466150452) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007727) (lf 1022420481854636088) (lf 1007727) (lf 1007727))) (node (node (lf 14026940557) (lf 3359067) (lf 140752388227152) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1026938369496236060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12322920481182758518798) (lf 1135009369001033786) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906709681) (lf 124809335406672) (lf 15906709681) (lf 15906709681))) (node (node (lf 86871821664394) (lf 113258757996572) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550665770) (lf 8486421095098641645598) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443482325) (lf 1035953265466703962) (lf 16443482325) (lf 16443482325)) (node (lf 7986798647) (lf 1153003977508569102) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517413531813) (lf 113258758144078) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705591) (lf 1026915279752134700) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943691934) (lf 1022435872735952918) (lf 139652943691934) (lf 139652943691934)) (node (lf 140203773386943) (lf 990882088310046746) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 990893084097576996) (lf 548883)) (node (lf 783718705347707014) (lf 139646433230853) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 516145) (lf 9371864819434403758126) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280612) (lf 1022413883442593828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95117487743115) (lf 3440955) (lf 122060556140600) (lf 95117487743115)) (node (lf 130304812916909) (lf 112155286749212) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 1135020364117164086) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 936852083230507068) (lf 1663147) (lf 1663147))) (node (node (lf 14228324498) (lf 3228009) (lf 14228324498) (lf 14228324498)) (node (lf 12148170899) (lf 6862963501421172195358) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297806) (lf 1144026463994642508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 127558584352872) (lf 974931) (lf 974931))) (node (node (lf 122606218076311) (lf 810734803405406238) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 1144001175227154462) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 1022408384273760268) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248887001) (lf 1153024868229808142) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1153024869840420902) (lf 1105927)) (node (lf 11342766245) (lf 954849988058529820) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 8486529190285791756334) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 846767996055027750) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 96216999387275) (lf 3211591) (lf 1153040264479834172) (lf 96216999387275)) (node (lf 34637770711055) (lf 1026922976333217820) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 1144039658134208566) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 140754334220348) (lf 16980484301) (lf 16980484301))) (node (node (lf 963857191877664902) (lf 3449251) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685090997) (lf 810734800385507358) (lf 12685090997) (lf 12685090997)) (node (lf 1728595) (lf 1135020364117311566) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7010510422517748121612) (lf 2056403) (lf 2056403))) (node (node (lf 794655) (lf 1144008872412823596) (lf 794655) (lf 794655)) (node (lf 8389107741) (lf 837764092583657516) (lf 8389107741) (lf 8389107741)) (node (lf 12691760790363645214744) (lf 1022399588314824718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 990876590483390486) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3309861) (lf 999903582692556848) (lf 1187975)) (node (lf 3154468899) (lf 94564040146972) (lf 3154468899) (lf 3154468899)) (node (lf 47834058006599) (lf 9371864822732938641460) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1022420481317765168) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 3424597) (lf 990910678431367236) (lf 3288473615)) (node (lf 105015105872015) (lf 1026933971449659420) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 9298113878533520130106) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 124809469526084) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 7600896314765679738910) (lf 1515577) (lf 1515577)) (node (lf 1531287650886656082) (lf 117654187360342) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2007221) (lf 122060555780108) (lf 2007221) (lf 2007221))) (node (node (lf 8338730055520019054755) (lf 139647037456438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 9371783753541599313964) (lf 4228341815) (lf 4228341815)) (node (lf 138553297895628) (lf 140754333843470) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445872513900345000124) (lf 1153024868766679062) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597722763) (lf 3244337) (lf 140752253747248) (lf 9597722763)) (node (lf 33538393350181) (lf 1035923578652311580) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 9298194940028278063156) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1022431476971077688) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3490139) (lf 140752388292696) (lf 1812127763)) (node (lf 11879702697) (lf 6443188252) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 9371972912422530613306) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248886993) (lf 140752723771472) (lf 17248886993) (lf 17248886993))) (node (node (lf 837756402512576650) (lf 117656804573212) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 927828390697353246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106488855) (lf 1144052852273938522) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 990876589946519566) (lf 2023639) (lf 2023639))) (node (node (lf 810742502202319010) (lf 116557293027412) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216672815) (lf 9371972904725949218860) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556769360) (lf 1044959918186889238) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445881521099197104318) (lf 1153018271965249562) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 990899681167441956) (lf 1204359)) (node (lf 1035923583015338118) (lf 1144039658134208519) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 466993) (lf 954858784957300782) (lf 466993) (lf 466993)) (node (lf 130307497435301) (lf 1130506871569350692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 94567664820362) (lf 3350935) (lf 7969849227131725791292) (lf 94567664820362)) (node (lf 130303739076749) (lf 6040240156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1135023662652096566) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1022435875286089788) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 774706003769131038) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 954876377143345230) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 140754334580840) (lf 679987) (lf 679987))) (node (node (lf 105014031999119) (lf 86870479028254) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 1144001175227203614) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 1022420478901846028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913527000) (lf 990900779202691086) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 581639) (lf 3195163) (lf 990910676418101286) (lf 581639)) (node (lf 11879653541) (lf 1026907583170199580) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943860034904068) (lf 963869282075590708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 1130507971215212582) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 96217938911371) (lf 3375437) (lf 140752388063292) (lf 96217938911371)) (node (lf 97318524510375) (lf 954875276826345500) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124496039062568972) (lf 7822338323837052616762) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1022435875420307518) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 3391869) (lf 3825410071) (lf 3825410071)) (node (lf 12685058213) (lf 9297969747952281223198) (lf 12685058213) (lf 12685058213)) (node (lf 6107586627) (lf 9372081009808703979598) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 990893082486964236) (lf 1728691) (lf 1728691))) (node (node (lf 794641) (lf 95666572099630) (lf 794641) (lf 794641)) (node (lf 68723570745373) (lf 963864884029079596) (lf 68723570745373) (lf 68723570745373)) (node (lf 14564384981) (lf 1022413881966198798) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347516) (lf 999889287296352278) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253521) (lf 3260711) (lf 990899681972748336) (lf 1253521)) (node (lf 3959775243) (lf 1135001672419213340) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821732469624815622) (lf 8412670159695316156468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 1022431476434206768) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 3424599) (lf 990906280519008326) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 963886874261880860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 8412679170193105797178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936169) (lf 1022431477910601798) (lf 17248936169) (lf 17248936169))) (node (node (lf 50031738707979) (lf 95666571690012) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511025036863824265240) (lf 8412553054010376405022) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510330785989) (lf 1144031961552781398) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 5682272792713718054926) (lf 16443547861) (lf 16443547861))) (node (node (lf 88253503491431971867082756) (lf 1135009369739460666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 954857685043019820) (lf 4228309039) (lf 4228309039)) (node (lf 138553297895628) (lf 1022413882503069718) (lf 138553297895628) (lf 138553297895628)) (node (lf 14093884496544902529086) (lf 999907978994302998) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10403045515) (lf 3424565) (lf 7969840217733447778360) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 837768490630152220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 954865381221548086) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 124809469427768) (lf 1941731) (lf 1941731))) (node (node (lf 1466515) (lf 3408225) (lf 1466515) (lf 1466515)) (node (lf 797232803100295312) (lf 139646433181724) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945487) (lf 927853679867445324) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153052362330144976) (lf 138003609223256) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 4093878285) (lf 9060483100) (lf 4093878285) (lf 4093878285)) (node (lf 103916399648939) (lf 9371873817837565493278) (lf 103916399648939) (lf 103916399648939)) (node (lf 12618104419007622332438) (lf 1135033558256894048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001705) (lf 990883187016384526) (lf 17249001705) (lf 17249001705))) (node (node (lf 1026919682631073957) (lf 117656804655190) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551866543) (lf 810743596881182766) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1022413882771505178) (lf 811075) (lf 811075)) (node (lf 2105599) (lf 7969849208440028119066) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 990906277566218266) (lf 548869)) (node (lf 56628540203047) (lf 126452897726554) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796044446) (lf 1135002771930923054) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 1022431474957811738) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 999903583229427768) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 98962086723612) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 1135009369000722486) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 855787289937690684) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 1135032458745249820) (lf 3557187603) (lf 3557187603)) (node (lf 131406606491847) (lf 963882476886474828) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153051262549885104) (lf 15235530972) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 4228112411) (lf 138546786828293) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 9298113863140357341214) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653084887) (lf 9372081023002843512934) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577667257) (lf 999895883829346318) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335443) (lf 3244303) (lf 140752387866660) (lf 1335443)) (node (lf 7046766631) (lf 774706000279355420) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 95663954804782) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3178821) (lf 990900782289698876) (lf 1171471)) (node (lf 8707709976289488486540) (lf 139646432886812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521035) (lf 1144031961552699446) (lf 6107521035) (lf 6107521035)) (node (lf 1941733) (lf 122058407960636) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546408279848181766) (lf 3359091) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447603) (lf 783713202621235230) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448525) (lf 9371909873022863589454) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 990874390789013516) (lf 2007251) (lf 2007251))) (node (node (lf 999886538786652302) (lf 1144001175831429150) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860077) (lf 9371981904228622581790) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061472918) (lf 1022435872064864268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153055660596461752) (lf 122060555796494) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 139271) (lf 3211553) (lf 1153022671488221232) (lf 139271)) (node (lf 15637881001) (lf 810742494416699420) (lf 15637881001) (lf 15637881001)) (node (lf 125908377247941) (lf 7896044232040197341236) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 124809335062566) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 3440975) (lf 1153035866567475262) (lf 7600770206283894702214)) (node (lf 131403519221927) (lf 1035940071326973980) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 7896134307331279798330) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1044959920871243838) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 3539325) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 963857187447685150) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 1026937269984690260) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 1153025967607234572) (lf 8389566517) (lf 8389566517))) (node (node (lf 3422871587) (lf 1135006071204577332) (lf 3422871587) (lf 3422871587)) (node (lf 103916332548268) (lf 1144008871808253996) (lf 103916332548268) (lf 103916332548268)) (node (lf 977398781112287384) (lf 1022431474152505358) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304224719037) (lf 7969822184643240591382) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1646761) (lf 3457325) (lf 1153030368069730352) (lf 1646761)) (node (lf 11745452195) (lf 918829986595848220) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 98962489688116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 140752723509296) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3227993) (lf 122060556337232) (lf 11879456911)) (node (lf 1450033) (lf 1144030862041055260) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1144016568389943354) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040730801) (lf 140752723689542) (lf 16040730801) (lf 16040730801))) (node (node (lf 102815008776339) (lf 102263641554972) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 918821191442595870) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368581) (lf 126450683084890) (lf 14564368581) (lf 14564368581)) (node (lf 8523800663) (lf 7305586271203111387150) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499043) (lf 1144026464598868044) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 9298122878036193493036) (lf 8523341855) (lf 8523341855)) (node (lf 139652943757518) (lf 1022424877619511318) (lf 139652943757518) (lf 139652943757518)) (node (lf 141304358887615) (lf 140752253534230) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 140752387784730) (lf 286731)) (node (lf 88859811120685952419553286) (lf 126450683084805) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 516157) (lf 9297996778346138517550) (lf 516157) (lf 516157)) (node (lf 59930162274341) (lf 124809469181978) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 80999653353768227677749252) (lf 3309881) (lf 990906279579484216) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 1135006070465789980) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 963883575726948406) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 891816086956720188) (lf 1859755) (lf 1859755))) (node (node (lf 14295670931) (lf 3457383) (lf 14295670931) (lf 14295670931)) (node (lf 3959840803) (lf 1144052852273938460) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092566125297862) (lf 1135019264605634636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 17181671523) (lf 958515) (lf 958515))) (node (node (lf 17044242358287) (lf 139646432673799) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 1026907583170691102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804250415255) (lf 1022399588180606988) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443580633) (lf 7969840194643703595022) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 106501) (lf 3162391) (lf 7674692302657953431590) (lf 106501)) (node (lf 3825606697) (lf 837756396002066460) (lf 3825606697) (lf 3825606697)) (node (lf 14161633475) (lf 1035923578652721198) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 140752723410980) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 3293509) (lf 1153035866433257532) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 963872580610506780) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198019) (lf 126450683084854) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 1130531062436134972) (lf 16980484325) (lf 16980484325))) (node (node (lf 711652314142883974) (lf 3506547) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685058227) (lf 6862999530218191224862) (lf 12685058227) (lf 12685058227)) (node (lf 14027432137) (lf 1144027563506221134) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 7231862344203410636812) (lf 2023635) (lf 2023635))) (node (node (lf 253981) (lf 1026915279751708679) (lf 253981) (lf 253981)) (node (lf 8389107765) (lf 6862999537914772619308) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348809) (lf 1044959917515800588) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 6789095455934860443670) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3178789) (lf 999902483180912688) (lf 598041)) (node (lf 3020251171) (lf 927836086473162780) (lf 3020251171) (lf 3020251171)) (node (lf 1026937276964839618) (lf 9297996781644673400884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908967) (lf 140754334040102) (lf 1908967) (lf 1908967))) (node (node (lf 1187857) (lf 3244369) (lf 140752253861950) (lf 1187857)) (node (lf 105015105904807) (lf 963883575726948380) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301325) (lf 9371873833230728282170) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 1022431477776384068) (lf 1958063) (lf 1958063))) (node (node (lf 14564139161) (lf 3441023) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 1134993975837900830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 9371972926716181774420) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072821) (lf 999907978323214348) (lf 2072821) (lf 2072821))) (node (node (lf 11476983971) (lf 9060483126) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 837764095133827116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12765696388194831515674) (lf 124809469083662) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104127525053) (lf 7969840199041750106134) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1812045835) (lf 3457327) (lf 990910677089189936) (lf 1812045835)) (node (lf 12550758539) (lf 95663551791132) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 1144013269855109172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1022421581366280248) (lf 909387) (lf 909387))) (node (node (lf 14027202705) (lf 3391835) (lf 122060556402776) (lf 14027202705)) (node (lf 97318524526761) (lf 1035945568885194780) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920480632667160590) (lf 1144016568389992506) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248919761) (lf 124809469624400) (lf 17248919761) (lf 17248919761))) (node (node (lf 102265185853586) (lf 116557292929052) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178124558541550665754) (lf 9298077834343338311710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443416773) (lf 1135032458745249882) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 6789095451536813932558) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692598437) (lf 1135020364855738446) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576082975) (lf 1135001672419639340) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144036915261587614) (lf 124809334931478) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9445881521099734106334) (lf 7010510430214329516058) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 990895283120865316) (lf 548899)) (node (lf 8486285992611741450374) (lf 139647037456480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094107697) (lf 927837187193028654) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112709673787531) (lf 3473723) (lf 1044956072177893432) (lf 112709673787531)) (node (lf 130304007577741) (lf 113254932594716) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1144027563506122806) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 1022431477239513148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 116560313385106) (lf 3309929) (lf 116560313385106) (lf 116560313385106)) (node (lf 12550824099) (lf 7600833264370896437278) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125265038) (lf 9371981929517390020684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 17181728990) (lf 974899) (lf 974899))) (node (node (lf 105014032031887) (lf 86865042718725) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124085) (lf 1026907583170740254) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 1022413881831981068) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248886969) (lf 990896381156114446) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 122887) (lf 3293463) (lf 990896382766727206) (lf 122887)) (node (lf 11879653543) (lf 963857187447488540) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 9371972905825460846638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1022420480646676518) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96217938927759) (lf 3227975) (lf 122060556173372) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 1035930175722176540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 1135033558256894006) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1022424880303865918) (lf 16980484269) (lf 16980484269))) (node (node (lf 963857191810515078) (lf 3187075) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622757) (lf 810734800788160542) (lf 12416622757) (lf 12416622757)) (node (lf 5839167571) (lf 1144027563506270286) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 990883186882166796) (lf 2056371) (lf 2056371))) (node (node (lf 6509797401) (lf 954858787574546478) (lf 6509797401) (lf 6509797401)) (node (lf 33538661785629) (lf 918828887084285996) (lf 33538661785629) (lf 33538661785629)) (node (lf 12691792317210438467608) (lf 1022401787338113038) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 999883789738131478) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3162407) (lf 1153025970023153712) (lf 1253511)) (node (lf 3959808043) (lf 94564442800156) (lf 3959808043) (lf 3959808043)) (node (lf 56630687948871) (lf 927840485727911988) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 1022421580829409328) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957263) (lf 3473749) (lf 122060556238916) (lf 5435957263)) (node (lf 131403384938639) (lf 1035941170838618140) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 9371900854828492554298) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 1044959921273897028) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738724379) (lf 86870478536732) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655861) (lf 7822257243650597011486) (lf 3825655861) (lf 3825655861)) (node (lf 1531287650685304900) (lf 1026938369496318038) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549861) (lf 1044956069225103372) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 102263641866298) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 918828888426643500) (lf 4228341807) (lf 4228341807)) (node (lf 14832795852) (lf 1022401787874983958) (lf 14832795852) (lf 14832795852)) (node (lf 9335178535360133824700) (lf 990896381692985366) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10403029131) (lf 3309873) (lf 140752387964976) (lf 10403029131)) (node (lf 26941055082509) (lf 1135002771930857500) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 9371981916323250487348) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443))) (node (node (lf 5570256915) (lf 3539291) (lf 127558248792168) (lf 5570256915)) (node (lf 11879702673) (lf 125351037190172) (lf 11879702673) (lf 11879702673)) (node (lf 122609573945543) (lf 9298194943326812946490) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248886961) (lf 140754334384208) (lf 17248886961) (lf 17248886961))) (node (node (lf 1946378253) (lf 9060433948) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559987) (lf 927828391100006430) (lf 105016045559987) (lf 105016045559987)) (node (lf 12618104419557713788998) (lf 1035953265466703968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 999883789201260558) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284316102818) (lf 1026937269984591879) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 9298194935630231552044) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 140754333909014) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 990893083426488346) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 990900780679086116) (lf 1335431)) (node (lf 1384489) (lf 1144039658738401380) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010416) (lf 9298113871936450363438) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229124) (lf 1022421580024102948) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112159850864778) (lf 3375425) (lf 990896384243122236) (lf 112159850864778)) (node (lf 130304812884109) (lf 6442893340) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 1144030862041055286) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1130522266342981692) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 3506539) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 8486276979910565527582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 8486457150283939741774) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 6493893502061884063756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218043535) (lf 86870479077406) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 8486529181489698734110) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571270) (lf 1022421578413490188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913526968) (lf 1153030365788028942) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1171591) (lf 3244315) (lf 122060555993126) (lf 1171591)) (node (lf 12416524453) (lf 1035914782559158300) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289283) (lf 98962489393204) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 1022424878693253158) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124955787) (lf 3440973) (lf 1153049060572987452) (lf 113810124955787)) (node (lf 105015240155307) (lf 963882476215304220) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082885) (lf 918836584605384762) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1130522266477199422) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 3416479) (lf 5972893719) (lf 5972893719)) (node (lf 16443154597) (lf 9371756724247253647390) (lf 16443154597) (lf 16443154597)) (node (lf 6107586579) (lf 963886874932985940) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 990895281510252556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756948515482959888) (lf 1135002772669693998) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 103916399665325) (lf 94564040228908) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564384969) (lf 1022418280012775438) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 999890386807996438) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1384593) (lf 3309863) (lf 8560172052492199690288) (lf 1384593)) (node (lf 11745468587) (lf 1144008871808172060) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908937) (lf 1022435874480783408) (lf 1908937) (lf 1908937))) (node (node (lf 401425) (lf 3473751) (lf 990910678565584966) (lf 401425)) (node (lf 8781442908838841073806) (lf 116554273030172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927441) (lf 1022435875957178438) (lf 16040927441) (lf 16040927441))) (node (node (lf 85231410240267290920763402) (lf 98959536390149) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 9297996769550045495326) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 9298194958719975735382) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 6789077437138304417806) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 1144016568994218042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 954857685445673004) (lf 4228309023) (lf 4228309023)) (node (lf 140202699579599) (lf 1022418280549646358) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884832141374) (lf 990906277297782806) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 11476787339) (lf 3473717) (lf 990895284463042616) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 918833285130780700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 963872580610506806) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1044959920468590648) (lf 2056429) (lf 2056429))) (node (node (lf 1728659) (lf 3490145) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 125351037239324) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 9298086866831360507980) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144944) (lf 1044959922616074328) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1279055281468424204) (lf 125353386082332) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 103916399648923) (lf 954849988461625374) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110882003) (lf 1144040757645852768) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249001689) (lf 999890386271125518) (lf 17249001689) (lf 17249001689))) (node (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 9371756733043346669614) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 1022418280818081818) (lf 811043) (lf 811043)) (node (lf 2105597) (lf 990896381961420826) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 990910675612794906) (lf 90119)) (node (lf 88858040197222780681601030) (lf 138547525812314) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019321196232862) (lf 1144009971319881774) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 1022435873004388378) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3473719) (lf 1153025970560024632) (lf 1155085)) (node (lf 103915460059301) (lf 98962489376796) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 1144016568389681206) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 1022421581634715708) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 3506533) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1144039658134208540) (lf 3959873587) (lf 3959873587)) (node (lf 122609439662223) (lf 9298122895628379537484) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 16846143708) (lf 974965) (lf 974965))) (node (node (lf 2080563215) (lf 138546786828295) (lf 2080563215) (lf 2080563215)) (node (lf 102816351084699) (lf 9371900839435329765406) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881943) (lf 138001326563388) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985321) (lf 1153018271159943182) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597587) (lf 3260687) (lf 990888686185218086) (lf 1597587)) (node (lf 3288670245) (lf 783713199668314140) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 1135002771931217966) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 124809335046180) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863536651) (lf 3195205) (lf 1153030368875036732) (lf 43433863536651)) (node (lf 8707709974640019669132) (lf 918836583665713180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 6443188278) (lf 13893214411) (lf 13893214411)) (node (lf 2072813) (lf 124809469460540) (lf 2072813) (lf 2072813))) (node (node (lf 118207768879251) (lf 3391859) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 783713203023888414) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858316945) (lf 113256140849230) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 999881590043754508) (lf 2007219) (lf 2007219))) (node (node (lf 999903581552459926) (lf 837764097751072812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860061) (lf 9372080983420424912926) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076798001593970114710) (lf 124809334849548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 140752253468686) (lf 2056315) (lf 2056315)))) (node (node (node (lf 204817) (lf 3244321) (lf 7674692308155511570480) (lf 204817)) (node (lf 8560118009301034123428) (lf 94561624227868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 954875284611965122) (lf 837768492777685044) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621353596925313064) (lf 124809469280294) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 990910678028714046) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 1135019264605519900) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849485) (lf 927843783860142138) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 140752723623998) (lf 1958119) (lf 1958119))) (node (node (lf 14563877015) (lf 3359103) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 86867458834462) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1035944469373648980) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 7305793435686459179020) (lf 7852564565) (lf 7852564565))) (node (node (lf 11208532131) (lf 1144013270459334708) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 7822257251347178405932) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1558312547387064394) (lf 1022435872199081998) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304224653501) (lf 990893083158052886) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 900812294652559494) (lf 3522861) (lf 990906279042613296) (lf 900812294652559494)) (node (lf 12550791339) (lf 927837185984806940) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 1144013269855060020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 140754334122032) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3277145) (lf 1044956073788506192) (lf 14026940559)) (node (lf 3288719405) (lf 117653784674332) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551622) (lf 1026922976333529146) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248919785) (lf 140754334302278) (lf 17248919785) (lf 17248919785))) (node (node (lf 102815008776331) (lf 112155286536199) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064487963) (lf 918821191845249054) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443449557) (lf 138546787385434) (lf 16443449557) (lf 16443449557)) (node (lf 8523800631) (lf 990874390923231246) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692565667) (lf 954876379760590926) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576148527) (lf 94564443177004) (lf 34638576148527) (lf 34638576148527)) (node (lf 122609909481630) (lf 1022425977131155478) (lf 122609909481630) (lf 122609909481630)) (node (lf 141304358756543) (lf 1044957169407819798) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 990888686051000356) (lf 548875)) (node (lf 127005338443943) (lf 126452897726560) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228325425) (lf 9371783754641110941742) (lf 4228325425) (lf 4228325425)) (node (lf 64328208785445) (lf 140752723329050) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 990910677626060856) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1144013269854748700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 113255738097718) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1022425979681292348) (lf 2056395) (lf 2056395))) (node (node (lf 14295670937) (lf 3539303) (lf 14295670937) (lf 14295670937)) (node (lf 12550840499) (lf 6641602572536254922782) (lf 12550840499) (lf 12550840499)) (node (lf 8191291231262545068174) (lf 1035940071327137868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007735) (lf 17181728988) (lf 1007735) (lf 1007735))) (node (node (lf 34636696838159) (lf 139647037456412) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224218816401005428890) (lf 1035914782559649822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631495) (lf 1022401787203895308) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443580601) (lf 990895281644470286) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 303109) (lf 3211543) (lf 7969840207837843128358) (lf 303109)) (node (lf 7046832169) (lf 918821190502694940) (lf 7046832169) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 1135002771931267118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1022413883576811558) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590043142) (lf 3342661) (lf 990910677894496316) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 102260621656092) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 138546787385398) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 140750105632828) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170917) (lf 7600869293167915466782) (lf 12148170917) (lf 12148170917)) (node (lf 14027432081) (lf 1026933971449806926) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 990882087370522636) (lf 2023603) (lf 2023603))) (node (node (lf 6509813789) (lf 1035922481355735084) (lf 6509813789) (lf 6509813789)) (node (lf 4094009373) (lf 810742497369554988) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348761) (lf 140752723214348) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 7010456384819777716246) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3195173) (lf 1153024870511509552) (lf 598057)) (node (lf 3959791659) (lf 954857684640038940) (lf 3959791659) (lf 3959791659)) (node (lf 1026937276964864197) (lf 9371783757939645825076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638257865) (lf 1022418282294476848) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140973581) (lf 3342673) (lf 140752388079678) (lf 1140973581)) (node (lf 96218744414351) (lf 113255738097692) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 954865381624414266) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1022435875822960708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 1144001175226859550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 9371981933915436531796) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007269) (lf 990906276626694156) (lf 2007269) (lf 2007269))) (node (node (lf 12013854883) (lf 126452897726518) (lf 12013854883) (lf 12013854883)) (node (lf 138551150149804) (lf 8412553061706957799468) (lf 138551150149804) (lf 138551150149804)) (node (lf 12765696388194831515674) (lf 1044959917650018318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131228) (lf 990895282181341206) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1812062219) (lf 3522863) (lf 1153040263674527792) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 95663954444316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 9298185932829023305780) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1022424879901212728) (lf 909355) (lf 909355))) (node (node (lf 936845489248256140) (lf 3440987) (lf 1044956074325377112) (lf 936845489248256140)) (node (lf 97318524526737) (lf 1135024762163740700) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858300615) (lf 8486529196882861523002) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248919729) (lf 138003609157712) (lf 17248919729) (lf 17248919729))) (node (node (lf 102265185853578) (lf 117653515763717) (lf 102265185853578) (lf 102265185853578)) (node (lf 94905178124558541550600218) (lf 9371864810638310735902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406084) (lf 1135033558256894042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089207) (lf 7010456380421731205134) (lf 2089207) (lf 2089207))) (node (node (lf 125906229469349) (lf 1144027564110495822) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705583) (lf 1144008871808598060) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915261587614) (lf 124809469149206) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9445881521099734106302) (lf 990883187821690906) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1153024869706203172) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 499769) (lf 9371873826633658515502) (lf 499769) (lf 499769)) (node (lf 134705812644005) (lf 846766896543399972) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 112711552835723) (lf 3506491) (lf 140752253812792) (lf 112711552835723)) (node (lf 103915460010125) (lf 116553870131228) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 116554273030198) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1130517868296405052) (lf 1941613) (lf 1941613))) (node (node (lf 14228553874) (lf 3359083) (lf 14228553874) (lf 14228553874)) (node (lf 12550824083) (lf 7822194193255813709854) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 9372081008709192351820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 17181925598) (lf 811091) (lf 811091))) (node (node (lf 122606218076303) (lf 927828393717252126) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094124077) (lf 1035914782559698974) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 1022418279878557708) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248755897) (lf 999903580410855438) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 188423) (lf 3326231) (lf 999903582021468198) (lf 188423)) (node (lf 12416524455) (lf 86867458637852) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1130506871703568422) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113810124972175) (lf 3260743) (lf 1044956072446328892) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 1135009369000722460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 1144040757645852726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 1022431477373730878) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 8412526032412612132894) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107603027) (lf 9371972923417646891086) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 990888684440387596) (lf 1859795) (lf 1859795))) (node (node (lf 794653) (lf 963865986829303854) (lf 794653) (lf 794653)) (node (lf 68723570810925) (lf 927836086473244716) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691792317210304249880) (lf 1022407284896333838) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072701) (lf 1153006177068728342) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384583) (lf 3211559) (lf 7674728336952530599984) (lf 1384583)) (node (lf 3154468875) (lf 1026915279751708700) (lf 3154468875) (lf 3154468875)) (node (lf 98530627489893313900199942) (lf 9371873829932193398836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908965) (lf 1022424879364341808) (lf 1908965) (lf 1908965))) (node (node (lf 139277) (lf 3490133) (lf 140752253911108) (lf 139277)) (node (lf 131404458745999) (lf 1135020364117164060) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 963872580879171642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 140752723673156) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738740763) (lf 94560953008133) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655849) (lf 837756398149779486) (lf 3825655849) (lf 3825655849)) (node (lf 121510599237843) (lf 1035945568885276758) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549845) (lf 140752253452300) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528357437477) (lf 1026922978682372154) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 927836087681400876) (lf 4228341791) (lf 4228341791)) (node (lf 16913244372) (lf 1022407285433204758) (lf 16913244372) (lf 16913244372)) (node (lf 2089087) (lf 999903580947726358) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11476770955) (lf 3375413) (lf 1153049059767681072) (lf 11476770955)) (node (lf 33538393350157) (lf 1144009971319816220) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 9372080995515052818484) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 124809335210040) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237139) (lf 3318163) (lf 17181688028) (lf 1237139)) (node (lf 11879686313) (lf 126450683035676) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 9372080998813587701818) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638077617) (lf 124809335472216) (lf 15638077617) (lf 15638077617))) (node (node (lf 4093878299) (lf 6442680325) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559979) (lf 8486430102297896402974) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104419557713788950) (lf 1135032458745249888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 1153006176531857422) (lf 17114783959) (lf 17114783959))) (node (node (lf 1026919682362613922) (lf 1135023663390621780) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216607263) (lf 9371981911925203976236) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022407285701640218) (lf 827491) (lf 827491)) (node (lf 17249067261) (lf 990895282449776666) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 990910676283883556) (lf 1204363)) (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 9371900848231422787630) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1022424878559035428) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918828891648401546) (lf 3408193) (lf 1153025970828460092) (lf 918828891648401546)) (node (lf 6936768500368374268044) (lf 125351036895260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 117654187327542) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 120958896332860) (lf 8389501005) (lf 8389501005))) (node (node (lf 84022336846697872777953286) (lf 3539307) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363716799950966136882) (lf 6641611579735509680158) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 101553310987325458780586000) (lf 9298113889528636407886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592727) (lf 1026907585519583262) (lf 122608365592727) (lf 122608365592727)) (node (lf 33539064504349) (lf 9298185920734395400222) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191327264458147414166) (lf 1022424876948422668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760913395896) (lf 990906276760911886) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1237127) (lf 3277083) (lf 140752387883046) (lf 1237127)) (node (lf 15637749925) (lf 1134993975837704220) (lf 15637749925) (lf 15637749925)) (node (lf 125907840311491) (lf 1144013269854765108) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198697611) (lf 3457357) (lf 1153029269497610302) (lf 113811198697611)) (node (lf 97318524510351) (lf 112156226453532) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301387) (lf 918836585008037946) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 124809335259198) (lf 7449927727) (lf 7449927727))) (node (node (lf 466969) (lf 3441021) (lf 466969) (lf 466969)) (node (lf 9002857885867424759972) (lf 918821190502891550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 116554675732564) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 999902480764993548) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 1144009971924451374) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 94564442882092) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384921) (lf 846754801915494414) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065690684) (lf 990888685111476246) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1646737) (lf 3375405) (lf 1153029268558086192) (lf 1646737)) (node (lf 11611234467) (lf 810743593928343580) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 963869282746941492) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908905) (lf 124809335144496) (lf 1908905) (lf 1908905))) (node (node (lf 663569) (lf 3490135) (lf 122060556255302) (lf 663569)) (node (lf 8781505959783715651726) (lf 116554675683356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 102261024571450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927409) (lf 124809335324742) (lf 16040927409) (lf 16040927409))) (node (node (lf 85232590831888008332066826) (lf 98959536390151) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 9371783745845017919518) (lf 12416622745) (lf 12416622745)) (node (lf 14295916741) (lf 9371981935014948159574) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 6936651389728249266190) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414891845003001860) (lf 112159246516300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 9298113870836938735660) (lf 8523341879) (lf 8523341879)) (node (lf 122609976598687) (lf 846759199962005526) (lf 122609976598687) (lf 122609976598687)) (node (lf 1720444884832075838) (lf 999913476552523798) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 13624270987) (lf 3522869) (lf 999902483717783608) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 927840484519739420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 102260621656118) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 140749837197368) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 126450683084828) (lf 3691421747) (lf 3691421747)) (node (lf 122609439695047) (lf 954875277631717452) (lf 122609439695047) (lf 122609439695047)) (node (lf 1071986469257216176) (lf 140751984681048) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1302559) (lf 126450682527749) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 954849988864278558) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748167) (lf 1144052852273938528) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001657) (lf 1153012773601722382) (lf 17249001657) (lf 17249001657))) (node (node (lf 30239724216359) (lf 1144031962157006934) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551768223) (lf 837765192095285294) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 846761398985261082) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 999903581216161818) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 122060555894810) (lf 548871)) (node (lf 88859811084653856798556166) (lf 139647037456474) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650795946142) (lf 7822257252446690033710) (lf 139650795946142) (lf 139650795946142)) (node (lf 64328477483045) (lf 124809334964250) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 24740957921293) (lf 3522871) (lf 990899682509619256) (lf 24740957921293)) (node (lf 95119232770189) (lf 1026919677798285340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 112156629106742) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 882808887701962812) (lf 1958059) (lf 1958059))) (node (node (lf 12147957907) (lf 3408231) (lf 12147957907) (lf 12147957907)) (node (lf 3691405347) (lf 1135033558256893980) (lf 3691405347) (lf 3691405347)) (node (lf 131405532684431) (lf 112156629221452) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 127558584336488) (lf 958563) (lf 958563))) (node (node (lf 4228112407) (lf 138547525812252) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029098) (lf 963857188119035934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415303) (lf 124807187226684) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248985305) (lf 1153022669206519822) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1597603) (lf 3293455) (lf 999895885439959078) (lf 1597603)) (node (lf 3825541157) (lf 810734797835190300) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1144009971320176686) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 124809469263908) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863667727) (lf 3227973) (lf 990906279847919676) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 927843783054671900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 139646433181750) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 1044938474623098940) (lf 1941709) (lf 1941709))) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622771) (lf 9371729702649489375262) (lf 12416622771) (lf 12416622771)) (node (lf 14027448521) (lf 1026933971449757774) (lf 14027448521) (lf 14027448521)) (node (lf 2056439) (lf 990876589812301836) (lf 2056439) (lf 2056439))) (node (node (lf 999903581552459918) (lf 918828887084204039) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 783720896786710572) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 138003474382860) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 140752387686414) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335889) (lf 3277089) (lf 7969840213335401267248) (lf 335889)) (node (lf 1400875) (lf 837764092583575580) (lf 1400875) (lf 1400875)) (node (lf 1026932878649893058) (lf 837768493180338228) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257893) (lf 1044959919260631078) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581174406) (lf 3490127) (lf 1153040264614051902) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 1144026463994478620) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 927843784262795322) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 140754334236734) (lf 2089199) (lf 2089199))) (node (node (lf 1515673) (lf 3383707) (lf 1515673) (lf 1515673)) (node (lf 31339772698647) (lf 86867861487646) (lf 31339772698647) (lf 31339772698647)) (node (lf 963886882651390098) (lf 1135023662652194900) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852564533) (lf 990899679556829196) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476967587) (lf 113258757996598) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198964) (lf 7896044227642150830124) (lf 138551150198964) (lf 138551150198964)) (node (lf 1558312547387064346) (lf 124809334865934) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304224522429) (lf 999900282412793878) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1138699) (lf 3408175) (lf 8560226095687728234544) (lf 1138699)) (node (lf 11745452171) (lf 954858784151683100) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1035926877187604532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 846777891659677752) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3342681) (lf 140752254009424) (lf 11879456909)) (node (lf 3288703017) (lf 117654187327516) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758551566) (lf 1035930175722487866) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906709713) (lf 1022435876628267088) (lf 15906709713) (lf 15906709713))) (node (node (lf 837756402512576650) (lf 112159246352412) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 8412634118803669221406) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804037) (lf 139646433230938) (lf 14832804037) (lf 14832804037)) (node (lf 7986798679) (lf 999881590177972238) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229436579) (lf 963883579015348302) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148511) (lf 1144008871808548908) (lf 34638576148511) (lf 34638576148511)) (node (lf 139652943757470) (lf 1022431474689376278) (lf 139652943757470) (lf 139652943757470)) (node (lf 140204310257855) (lf 140752387751958) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 1153018272636338212) (lf 286739)) (node (lf 127005338427555) (lf 138547525812320) (lf 127005338427555) (lf 127005338427555)) (node (lf 516153) (lf 918829987938271278) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280644) (lf 1022408385884373028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 999917876880801848) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 102258474139676) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 113256140750902) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1130512370738184252) (lf 2056363) (lf 2056363))) (node (node (lf 12080840850) (lf 3211625) (lf 12080840850) (lf 12080840850)) (node (lf 12148170915) (lf 774706000950558750) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 1135019264605683788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 17181925596) (lf 974947) (lf 974947))) (node (node (lf 105014032031895) (lf 774706006386376734) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227823600260169882) (lf 1134993975838195742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631447) (lf 1022407284762116108) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443449529) (lf 999902480899211278) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 565253) (lf 3227927) (lf 990895283255083046) (lf 565253)) (node (lf 7046897705) (lf 927828389891653660) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 1144009971320225838) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1022418281623388198) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 87420906365067) (lf 3162439) (lf 999917877149237308) (lf 87420906365067)) (node (lf 34637904994319) (lf 102261024309276) (lf 34637904994319) (lf 34637904994319)) (node (lf 927853687049044106) (lf 139646433230902) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 140752723607612) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 3252619) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 7822230222052832739358) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 1035941170838765646) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056419) (lf 1153011673955860492) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 1135001673158066220) (lf 253969) (lf 253969)) (node (lf 8389107757) (lf 9371756731943835041836) (lf 8389107757) (lf 8389107757)) (node (lf 103971162662587912732344344) (lf 140754333827084) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 7231817313704694988822) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3227941) (lf 990896383437815856) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 963864884028997660) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 918833286473154612) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 846773493613166640) (lf 15638257833) (lf 15638257833))) (node (node (lf 139279) (lf 3375445) (lf 7674737355146901635140) (lf 139279)) (node (lf 105015105904783) (lf 113256140750876) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 954865382027067450) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 124809335308356) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730988573316399126) (lf 7527109338470707314718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308436063486623812) (lf 9372081013107238862932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007253) (lf 990910674673270796) (lf 2007253) (lf 2007253))) (node (node (lf 12013887651) (lf 138547525812278) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 9297996777246626889772) (lf 1564735) (lf 1564735)) (node (lf 139103053717709) (lf 140752723230734) (lf 139103053717709) (lf 139103053717709)) (node (lf 9445872513900345131196) (lf 999902481436082198) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2885902347) (lf 3178801) (lf 122060556075056) (lf 2885902347)) (node (lf 1417261) (lf 1026916379263352860) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 9371972909123995729972) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 1022425979412856888) (lf 811083) (lf 811083))) (node (node (lf 1204243) (lf 3473755) (lf 140752254074968) (lf 1204243)) (node (lf 11879702701) (lf 1144031961552699420) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945547) (lf 9298185936127558189114) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906513073) (lf 1044959922079203408) (lf 15906513073) (lf 15906513073))) (node (node (lf 102264984453258) (lf 117653515763719) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 7822347315643144585246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1761367) (lf 1144040757645852762) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7231817309306648477710) (lf 2023655) (lf 2023655))) (node (node (lf 125906229502117) (lf 116557292978260) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705567) (lf 9298185928430976794668) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288977) (lf 138003608682518) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099733975230) (lf 990888685379911706) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1153025969217847332) (lf 1138823)) (node (lf 1035923583082487942) (lf 1135032459483644004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 499761) (lf 954858784554647598) (lf 499761) (lf 499761)) (node (lf 128108474179749) (lf 1022420480512458788) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3522875) (lf 140752388030520) (lf 112711552868493)) (node (lf 130304812884133) (lf 117653515976732) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 116554675683382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 972880880249536572) (lf 8389501029) (lf 8389501029))) (node (node (lf 14228553880) (lf 3391851) (lf 14228553880) (lf 14228553880)) (node (lf 837768498751226002) (lf 774706003366477854) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1712209) (lf 954876376740692046) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 140753059471464) (lf 811059) (lf 811059))) (node (node (lf 122608365592731) (lf 954849991481524254) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094124061) (lf 1134993975838244894) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068439) (lf 846753702403866636) (lf 135804653068439) (lf 135804653068439)) (node (lf 15638143161) (lf 1153025967741452302) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 319495) (lf 3162395) (lf 990906278371524646) (lf 319495)) (node (lf 15637749927) (lf 86867861291036) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 954862082686631988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 1022421580158320678) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113811198713999) (lf 3342663) (lf 140752253845564) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 1144016568389681180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124497688531386380) (lf 1144052852273938486) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1130517868430622782) (lf 1957999) (lf 1957999))) (node (node (lf 204823) (lf 3375485) (lf 204823) (lf 204823)) (node (lf 16443187381) (lf 8486313008707584557086) (lf 16443187381) (lf 16443187381)) (node (lf 6107619411) (lf 9371981930616901648462) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1153018271025725452) (lf 1859763) (lf 1859763))) (node (node (lf 794649) (lf 95666572050478) (lf 794649) (lf 794649)) (node (lf 68723570810909) (lf 954857684640120876) (lf 68723570810909) (lf 68723570810909)) (node (lf 119311441764553) (lf 1022408384407977998) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756268) (lf 990882088041611286) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1646727) (lf 3227943) (lf 7969876242132420296752) (lf 1646727)) (node (lf 3959775267) (lf 1035922479140667420) (lf 3959775267) (lf 3959775267)) (node (lf 98531217785703672605851654) (lf 954862083492184116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 1022425978875985968) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3408215) (lf 7969930297422576746566) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1144027563506122780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 963872581281824826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 140754334285892) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738707987) (lf 94567060045852) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655833) (lf 837756398552432670) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 1135024762163822678) (lf 14564368595) (lf 14564368595)) (node (lf 16980549813) (lf 140752387670028) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 1035930177937129530) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 9298086849239174463532) (lf 8523341883) (lf 8523341883)) (node (lf 16913244364) (lf 1022408384944848918) (lf 16913244364) (lf 16913244364)) (node (lf 1720444884832141422) (lf 999906879482658838) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 13624254603) (lf 3391797) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 33538124849165) (lf 98959670804508) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 918836583665713206) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 138003474743352) (lf 1958125) (lf 1958125))) (node (node (lf 1269907) (lf 3375457) (lf 140753059430504) (lf 1269907)) (node (lf 11879686289) (lf 138546787336220) (lf 11879686289) (lf 11879686289)) (node (lf 131406606508239) (lf 927853679464792140) (lf 131406606508239) (lf 131406606508239)) (node (lf 17248690353) (lf 124809469689944) (lf 17248690353) (lf 17248690353))) (node (node (lf 33537051025421) (lf 6442680327) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 9298086841542593069086) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511405016791359471638) (lf 1144039658134208608) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 6936723447322287325198) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026919682631049378) (lf 1144030862645379156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911243935) (lf 9372080991117006307372) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1022408385213284378) (lf 843875) (lf 843875)) (node (lf 17249067261) (lf 1153024869035114522) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 122060555976740) (lf 1335435)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 963865984212058158) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1022425978070679588) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112161729912970) (lf 3522881) (lf 990899682778054716) (lf 112161729912970)) (node (lf 8707709976289488486564) (lf 126450682740764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 1035945568885194806) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 124809335242812) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716797751741530148) (lf 7600842271570151194654) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12396644407632502259728) (lf 963883576398102606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056437) (lf 6124994649384040972300) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592719) (lf 1035914784774340638) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 9371972897029367824414) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061571222) (lf 1022425976460066828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019664322756792) (lf 990910674807488526) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1368199) (lf 3522845) (lf 990893084902883376) (lf 1368199)) (node (lf 12416589993) (lf 1144001175226662940) (lf 12416589993) (lf 12416589993)) (node (lf 125908377182403) (lf 7527109350565335220276) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1022431475763118118) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3490125) (lf 990900782423916606) (lf 113811198828687)) (node (lf 105015240155303) (lf 112156629106716) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082829) (lf 9298077849736501100602) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 138003474792510) (lf 8523735119) (lf 8523735119))) (node (node (lf 729113) (lf 3473789) (lf 729113) (lf 729113)) (node (lf 31339772796967) (lf 927828389891850270) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916739) (lf 1135023662652145748) (lf 14295916739) (lf 14295916739)) (node (lf 8389566565) (lf 1153024868095590412) (lf 8389566565) (lf 8389566565))) (node (node (lf 2885984291) (lf 837768495797583924) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021037) (lf 1035922479140749356) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564368585) (lf 1022420479036063758) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347516) (lf 999895884366217238) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384601) (lf 3391789) (lf 990900781484392496) (lf 1384601)) (node (lf 12550774955) (lf 95661135872028) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 9298122882434240004148) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 138003474677808) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3178841) (lf 140752253927494) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1035944469373550620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1026922976333479994) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936145) (lf 124809469542470) (lf 17248936145) (lf 17248936145))) (node (node (lf 85232590957989897477251090) (lf 98965106622492) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 101716906541208) (lf 7600977379558972555294) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510599237829) (lf 9372081014206750490710) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 7010438366023221690382) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044227608580) (lf 1026932871938015239) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 1022420479572934678) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093884496544902529086) (lf 990910675344359446) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11476885643) (lf 3359031) (lf 1153024871048380472) (lf 11476885643)) (node (lf 97318390292645) (lf 954862082686615580) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 102261024309302) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 138546787385372) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 9298113888429124780108) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362329948336) (lf 140752723837016) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 2080595991) (lf 126450682527751) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 8412670147600688250910) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441748119) (lf 9371981942711529554020) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798361) (lf 7674638246268285353998) (lf 16577798361) (lf 16577798361))) (node (node (lf 56628003282983) (lf 9060483162) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015844126878) (lf 95663954509870) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 1022420479841370138) (lf 1892579) (lf 1892579)) (node (lf 3195139) (lf 990899680496353306) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p41344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c8fd52098f621b54904527b8f560c140aa91370b8e49e644b88a111e549de3d887730d9a1fb293ac7ad07d248b2939c24d04ae076246cc93111b149c647e88c6a4df1244936c14b047e49ae0758064a2df1eb40a9916ea4d3228444b5267910a4996490890aa39b19d48e68892a38f1eb41f491c6a4c70b9415a526188c218da92fc945111a1f663d487d90e260da292ed155126d495e3d683d1238d45b63d683d502aa495c1b5867322d9496e29b85c4a4b31eb40aa85c8a4af0f5488348c1926e251c46051d18bee474292ac7610d721f5a929c4530c4d47c647d91f0a4a3148c287524f891e019241bc933106d4936409804ea49725243eb488b91ea222a924c5370ae9491e35386f8a48b202c3eb52438d961bfa48cc9190ce9490636387eaa47f1b2c16c51c98eea1faa49cc7a70ec61f6a401c8031271202e3d589451292202c401893711d6472433187bca3cb1eac24e869d23c948f61328692a47723ec4a0920723e148e605f8510a46f110c26a52358f5623ec8f888e90fae202c38289370f6d48ce4a388e8a3e31eac2e485c70cd647c23eec7a90fb948c635f87dca28b1ecc8a2522f927224ec44e522d8eca1f6a47dc7a7128a25244058803126e23ac9164807900e23ea916c5c90b8e198c38487b6a45703f40b4522981fa04ca913c7c7219948962d48574a41b1a7c90687d6a44714fc2a08028a4431ecc1fd87f2a43f090417c45a38d3a485a2cec5a30e56167290ec6c10f521d941f887d8a4371b243495219895a12ac01452178f521edc90ac86d24271ea43b086b90fb118ae2fb862aa42317fc36784610eee18f2907c4a523cd483643687bca4171fdc3f6520987f21fb28e1c2370462187245cc5ff0c06084a25bc4b7238622e438a89159016245433a49178cea0acc48b893b10cd481e40388f0a40b1a74901c7a923fe1edc900c937101623a44a2913ca3ff127c35f87a90e0a1c243eb91530b8947f649d88eaa3f712a42538028a3f31f5c8a9d15311d547de39d842b810210ac0828028a3eb0efc359829ea3e747544a551f18e221f5a8f7c6010c0600a28f6c7630fad22f649088bca3d7058c8f4c1650051479e35a9196a3cb252440188eb128a202c49b87b70e1217128f1c7a90fb147862fe87530d5618728efc0bf04ca0fdc16e51dd84ca0b728edc5fd0d5e465a436d1bd12892026404886ca3b3104c1a551d790d247564988908a3a7094c159510da21a19d28e8c4530c55473e33a88ef239b248448c51cb8f56094c1f68153229f453c3ef51c98f56171438487baa38f0c141b451c58a6615ca3ebc7a90fad470e2e284b7238323a44a388b8a37f23a48dec947126d21ae490886aa37721ac490894ca373084436882149027247c409462d88421192161c03f0c5a0b0c10951b7846207140fa51b5807e08cc15f8210a3670a3c04c4161926a210a0afc1610012057a8d8c0fb01f21cea8d7c30d070d46b63a78751022d46ae2bd85830e7546a60a38064a34f18c4244918aa34b17fc3198692a34707140f951a18082109c2528462a33f17f43008446a33b08cc118829ea33746648cd846908ce13cc21084d4a337120c24284d4a33313f487d51978f66097c34951958d9e1294349518b807e462a8c9c03f046a01928c8c0f7021d463e07b918d828e043a8c5c215004e119a8c4c5930b1a1cea8c3c041091201928c2c7b30805460e2ff87b10ee61cea8c0c295013145fe07b8333021d45f604c809b0d6a0a7a8bdc37702cd213649a884ca2f308c401f81c5042945de15f9175807e08cc10b48af926622ba8b9c7a722e217241b588e90e161efe40589370f7d45c63d3888d112a202c403893711e2171c2e487090cc61efa8b7c36f22db1c642e5516b81ce026a402c1d7076620128b4c7af0d561d4c3e751678f521d941f987dea2cb124c0325161a2c21efc49b91639016223449183690ce21c6a8b0c6610cca1c6c1b4915f924e24c4448513b81ea045245dc7a907de44ec89287de900b10c43a280890bea184c480880510c222ec8aed11f0ce612e28adc0590b85456629985a90ae5455e36b8514a2ab251c4465135a26a17c28a9c8031291454628c849b096d447e350911ea29f44941b6511b8bea1d1c34d911aa29b23a429a84311016233c2a7514b834a0b140d151498b5217c28a3c5fd0c3545161c4838b0e4a19fc3e95143905e24bc411514183a60b8c13c513f85c609ea89ec7a90d7e127c3eb87110b8944ee3d483ef029e0e84126836c913f202444f5139891a1e6289bc15506e144d688088f6a2671ef43328368a26310f4014512f83de44b62fe84430c4144ae3a1869f076a1ee2894c7a9225144863d49120a2531f6c3ee87050cbe1ee288bc36b0e16445a893c7a9029e4486890880b126e1eec382870b0fb60dac892c949224724ec44751218f5222344a2836b0e261f6a88fc08904f9447617f8368a237075c30951198a3217c288bc36d0cca1ee288ac7a911d223ac4058803126e25243db865f0fad444e40f8933119144463d487db1292200c475849d0d42444438a85c4a2231ea436082490fb2443e33a8949221b24ec48b510b8f5614d42e251098842120c3a6874f0891441e3d5815506d9441617286c107c2106c3ec9103913644064a38944a1ff1d543e950fd900e253a87dc42708d543e624d845309c9) (q (ReplayFast.packedGroup 6 0x26ee4dd804e9c330af4162838e9be7013c4dd808e979b1b1c3f64a1d8d0e0a824eac6c50c7126fe2ef9240936b455444d49a584920aca474c8e9128e23dc2f849098bfa2692461c9091262230a4d2c74d0caa186a485c5b90b35238e490890290931ec43d982c50809189e35c8626902324bc408804e8f4b23340dd88991091147e28f929d009d17b650e8bcd137e1974341890b0dfe26943d289b50c9627542f648c9809e4aac0ec481f920224c449e45ed9de61c7c39380dd0f3a3c0423e813f0bde147c46588c9125e24cc471881f0b6a16cc2a4856f0bda119c0128daf828e04422f6c56f0f621a343418ee5007215c46f98f150286019407380e31b5e374428780690bda05f40554a1d8e3e1c9c5e689bf0cba1a0c48586ff134a1e944da864b09c23bcc06e8e190f3a3c0409f85ef1c6a11a450e80e3235138d67798f0108fa138439887270ade16cc471892f1196148471a8a1d0b42038c71cc14300c938d625884650c5a008476b84b322d636ba70cce190b7a01940718a1d0b023c5270cc4e10f624ab266dc2bf042527264e185b291bf237c415c9331055271e93288ee936b1a0c34b868d0076010428789b50f2e271c50e89c8924b24ec492871a943b3bcc77284e31ba12726398803d00821c9c2d089e71e0215c477249c7807a37ca4dac68d00761a0c020850f007a1ec44da8df3138e0d1c74049c7807e392a4dac9c9138e480c4e8490b937e2f3450e87270e3e242c3ce86f50cba26d48d448458376211441749b59e02399439887270d1e1a0c01e803b007e01046f98dd11c960b6c77285a1055a15c44da4a1d8a5a175c78749bb98da203a413c87311ea209a485c7970dea3a0420c8e64911f358c69284531aa11e964df864b0cba18fc4d28bcd0f621e94393868f0d061c7c44786ff12161e7470c89bb143a01942de85c1251a4ac250ec7270e3e1e743d885290a5a4abc958481b8f6246120b0c1611035273e2338514937717d401d803f1442287416d86b90ec226ec4e7820319b618a2485c90b1c331ec43d989fb19ea0f4465b49af869a252c441c9311105242e4df888f0c9619745e6890b028e26ba485c683111e1bfc29480e500a226fc3cb864b0cba2f3476387b10d1e1a0c3d9890b08060b6c10a802708ca3c543d887310e4e06742d085e2935f1ec4347868300ca464c01d8a2105b626ba679c747124f24c4493871a90ef24ec43b4c71925e238a605c84113af24cc40f49c391c62116497884492171ec43d9890a911f26fc325865d0c7e26945e687b10e4e1ecc38f86f513ae1e7471c89c300b20d740a189fb111e0bbc485c4011d8d223e3d989fb0c0a0be40fc888f121527ee1eb83dd1905223e76382c5111d242e3d983c517e633cc4858c70911f17d43d287310e4e1a3434187b31816317c44789fa98171d8435c8c0b0b41336e8f987de98bf1d8435c850f1817113c3ef91f30c4d27ee3d983c519b6317c5f1890b87263862447c7610d721f7c4a68949124224ec485888f24a633245eb8c91049a0e548e349c38cba192c393871f0f3a38e437a863f0bea1e94398868d0d06270c179929900ca461c1e782c5007a28742d0850f0d721d8471a89fa9387197432587270e3e1e7471c87b322ea26bc4e18cf31816320c1f092a893871ec43d98401138526be3d887b3080228744dd89cf07c226ba71cce390f621ecc67a8c3507a6360c51092a9196d38e63d88a210f6633d430282f305de01945fb835d072a0f140fc8c751c33075c70c4e358fbe4a444f54c6d926a206a4ecc0e300c9275e4df89d58f2e4ada4e1c3d71d8d26fe4d28bcd0e5e1c9c341871f0df61be43cd92b9047e03ac4e180652326010431c89bf1439270e075871f0e4e1e6c11f82e3257201948c986830e5e1c9c31c80410e7e1a5c38f879b06a21ec43d287b3137e275c50f839907ae106c91787b8937f3c6472586251dc926be1018e38934b2f3439787270d061c7c9528c6d13aa195437d86f90f36187411f80eb00ca464c4d787b31d620ebc1d58399134a07bc4df49af8d061cbc393863900821ecc50e89d91c6a0e541c989af03de270a71aceab1c6a189474749d5979a1a0c95b89d5047e2fbe32e86fa979b1c9c341871f0cb61be450bc4910f31275695289d51d62105c73249d598da4a943d98a171d620ebc1cc8bcd13aa4a6a50bcc6d254a1ecc6778a1700ca0bdc5f783951d6131b695287b325723ac463684151d0131b632a835d257633bc1c98c6ca5770d7432a83ab0732312295cc7270e3e1e640a5879aa51b4a3478a52a5a54a4ade38f87270f3a3c3c95ac5610ba94ace40d893510594ac62e88f0ea55f16e4956c5e31e294aa610187b10f66100495452ab909a203a954c2171c714a963d992a4a54f16d4409c04f10262392952c331078d4a8e09f85ef2543013c290929da53a204294fc47d027e17bc2da852111c64a7649788caa5370bdc03252998d1e1a0c8c98065252f00ec170484f925e213a94aca1b00c94a4e0728064a207440c20d5291929a4994929528f82960192478c5b90ba905b63b185370b8e23c447e8895129e0db433687de82d705b400e816aa3971b043b191caa51b148c2f1528b851e0f22944c2ef250f1b2c16e5285a2161d0433187b68b9b0db493c85cca50708940ec5281885210842b6527f8d3e0ebc3de527d862a) (ReplayFast.packedGroup 6 0x44163d39284a1f31e9c88b4f198f52441230dc5fd0c35386606e929e99b71d9c92949bf8082466a4a3c3a5224d24ee3d69136926b1aec87c48c7897a231a3efc5f70fbd24ce09292c892631ecc70c492f8f5a4472313c5f70c4d24b63d889be925700fc66d49298f523c62491c02d24e524863d5925a923f00b494149198f4e49fa489c14306bd24463d8920a91fb1ea4916436d8f5a0db2307c5f50c1d076e01681da83bb00b40ee41d9805a076221ac02f086910ce0178432886f00bc21b408b8056022a046c02b0119023e015808e824300d4090411f806a047a091c0350245047601a811c815300cc05440ab806602aa056c0330159081e01b8206841300dc1044205806e081221cc02f0871077e01681de841700dc10544578072115a22cc03908b1115601c84548fb71ea43ed46298bee18a242fc93b10bd205e4a3881690ff251c43f4015923e0052454c91f1151216648f8858904b247c41248b5923e22d2459c92f1221229e49788a690af24bc42b482f925e20ba450c92f1165221e450888690fb228443e48659142219241fc8a1107d237647e88dc91ab23f446a48bf91fa22fa468c921123121e64988878915b24c44684899913222b2473c89911cd233644c88cc916f226445b48f591ea244a439c8f510e5216e47a885a90a323d442847ff926a1ffa452c935114920e649a88388ffb24cc3fe48539266214a38dc92d0e352476495871a923724a438d481792461c6a33ac91d0ce9205648d8674809f205c027480f902a013a406c80f009d2006406804e802b200400a47ff8ffe00528a7c3ed0d821ea40a98253229d225e44b88a112a2478a97ec3ef02aa0dac38c87a906da19cc389866d23c623ae4a4893b11d6172a918c7a924610da63d6836886e31eb41b8436b8f5a0daa1b7c7ad06dd1ede3d387b68f7b1e9c3de45c98f5617222e2c7ab0b89171e3d585c68b971eac2e546118bea1842309c5f50c2520163508804a5c3010497052e380824b8a96ec03b25b94b4e35492d2a5571ec49554bcd8f622f324eac5ff13a94b1629192c4a57f1a9c95f45ed8f5e17b2944c25b251149063d89240a3931ec48e442c384660b0a8dcc03f237146ce07391b2a1ff1ebc87f51c38bfa470a316c0410c5947d612f91f4a3bf1b5c8ef5229807a48a2974c6bf23d946be3d991aea33301048cc51a38462468a8d3c237234d45fe0a3917e842300fc1084213807e084a10ac03f0429086601f821888cf0104233446b808211aa232c04108c9118e020846288d3010423450fb808243ea3f7c7b10fdd1fb63d887ec8fe31ec43f847eb8f621faa3f9c7b10fe5085e01f8216871f1ecc1c747d18f5e1f420e8c60303a110b6300842c818b00ec06240c98076032231ec5ff0c7904b601e812c825f00f40974133807a04ca098c03d0261031e01d80c6818300ec06040c38076030a095c03d025518762fe861c8c3f17f430f463b8bfe18ea31cc5ff0c7118de2ff8636870f1ecc1c343898f660e221c5c7b307150e363d9838ca2571e9c89546218bfa18823e9c7af0fa51f3e3d787ce8f9b1ebc3e64f2f80764ba26b8c7a71ae124263518908917300fc45c4275874605548b8910684e309d41388f2ea42f1a5c39f92168ffb1ff400a52fb818201ec97cc07d0d254bde233860108521cea97ac68b04d609a439d92f38a86151401452f1a15617bc85852ef8d161a2404191eea5db41fc20c904ca5d7009400e84aea1fb428c312902e918f13bc29747df8d7218a2273c7a90d7e139c3ef90fd118d4ba607284f125b94b9e12d80e501d24b9616d917905414b8e27692e1884e119296fc7210e521e6296ec07d01854b6e01d803f05b54b662fe861d0f3608ec96352d78e9a19543cc42798d36075c13c4d718f561ea46b852618ee21b242ff864b24c11e8e3d180410b394b5624d851909cd4b4e17b92baa5a3106484b4d5b8ec21d8c6ad51398eca1b043d483e104063b1c44388a112a21f7a30dc74d2272186a967cff102e63cda966c7710e9e16e43ce49cf804212b44e747a38ee216742cf842908c91e863d0871d0f454b262a292c8a59705140a1879ca59316f42d052c78f321e6c0a5835e8ab31d3c2ac873aa58b1b242528510a587005c00c8168a5834b040d581b115fd4b065cb81b514794afe36485230dfd4af63a785bf0f314aee36485290dfd4ae6364865b0a4e1be2772c89711423b923dfc7a70f7d4ade88088fea56317dc35e8769040618a278ac7a71e2925164a3894524254abe2fa88ff10ea184418d863f06a21e6a956c73f0d2e1ee63d387b8a45f17fc91752ab8eda2f32954c76d24114a961f18f0090f721ec431c92110c54a76441893ca533127c885529188a63b7a946c76b22c1497e12992568f771e9c3dd511d84a64472917c64b0ede275290ac2810d2546f68c281fb05c60aca8c2c64b22bf1b1437d4f198a6e171a78ac7b9118b46f492f488d924223123dfc7bf11193c3e4a1889f08353c063d392150f7115f62be873a9207075c481486183ae2182779c3170e753b964a892129daf499c76349038d3617d43a383a705fa0d4c308831b1206248443d4901849a0e5492b48618e8e17d434d82e504920e9c3088279120224c443049a585ca2692763c2fd06a60d2a755c6870dfd3a3e43588929d03457c38d4e4b83ae385a71ac21d1c8d))) (q (ReplayFast.packedGroup 6 0x26aa5ec23903e952ee17e8353063552e60c28137294e03c4411882f023d52de926804f106222dc090801108a952d620080bf080552ce48c925d120152c63608c22a95f2f2c1d78ce8a95b1c4c1b454ab860a32a2a54c0f10239529e03680aaa0af11f423b9056a94b11f477754a39db639043128efa9093038c1628849226d5286428880ea93f203c47a8644a93b14dc2998d40a93741ac2f79064a9334bcc2cf46278ec2484c8f98626a4a7120c9295497837a0762a4ac28d03e5524e1c983a70752291aa48c2c501c60be2a47c3af07320eac5d5548d9d323864749548b87561eeaa44c3b9290f1a7c3de548584be51fca2654838292045aa40c25f071551fe392838ca8fb21b43de547b862a0e32a3cc86d0f7551de0398168a8eb01e40b4547381c20282a38c6c123c551be43c831ca8db1d5c1de830d0f9e19fc1c6546b8e9251a61a982fd063951561ed9454a8cf0bf49f2546584524932a31c3f904ca4824396838ea8c30ee4996c7412659503634c940ca8bf0bfc1c9836aa8bb13f42d0545b84ca0e3aa2cc4290a8d12e624e84b8a8a74934a29545791be16c2a2ac11b0ed65102a29c8e50b6151463a58798a89f4bd41c3544d8d660efc3e7544b8e961f3aa24c7630fb5511e34e87bca88b03f409654438e2219ac2e2544186a60bf41a6543f87be09249ea543d929e25043ee87db0cbe50ee38287b6a8730ffc3f654378d661f3aa1ac75d0e7550ae479920724d2253ca1554338d9e1ddc2308636a863075c3a38610a85f0fcc47e542d8ce60dc2a15c3ef0fba1f6c336871306e150a61fa9424a84f1a5c3db54258d821f72a11c7850c6d50863a087baa83f1d5c3e7541d8c7e1842a0dc6650f71506612d82a2a82f096c16e541584b61a4aa09c15506dd50460eb831aa81f14d42e3540d8862184aa05c30d25ea46baa04c37b0e75501e24e9258a80b486434942b7814e126c15b88090ce94cce3ad9332a8071edc43687daa8030e940a993c8a7ff4bd41c653fd8d5a4fee3ad91468c771d3431d53f98cde17129fbc07100514fd60a9816ca6a71d0c9a953f38d3a4cba9f8c743222b44548f853ef828204aa9f6c75b27d707bc30e53e984060aca9f3d1f32561499e3b482032562499c1a553e58bee1da449353e3861a0e229f0c8fb0fb5496e361925aa7bf09ac1c553dd87ce0c149edc15506e219cc92c512f8eb244ba9ecc3b727af1d0c3dd53d5814e1b0c15a53d3902e24da9e8c14d0b9148962999224a79f49e42e453cd82361dac92453cb860a0daa9e4d17106d54f1e0a28130a78b21f438d53c3894a17928fbc235042d1f8e3f187e123ee465a9e0c57121b94efe21d856ca77b0ec43de53bb829e0daa9dcc37702d50a5e14b8692a76f07bc3578620a76b1d0498d91bf24194ece33187b6a7630bfc1b753af872a09341b653ad8dae1a4a9d5c5330a9d251e1f78946a753097c1c353a7861a1cea9d2d207129e1f6a9d1c8030f6d4e8634b873f0f6d4e7e03d80c8a73b097c8d7539b84d24e661359222a72f01d404c539583c60a7a9bfc53526fd18ee3b7863aa62f192498b539387c648c29c8c42508894e3e3b986cd0fd54e360a6838ea7171a7c1d787b8a71344542e286630cd61edc43687d6a70f1d24493537f8e82441488a85c512924dfa9c2d1250fb54e0e49e844f24f5232e45088caa70344042e2937f8cd61f5a9bec01f062d4dee35586490f9a1e642af91468c77192431d5379a40e171a31dc6370c7619dc3689371a3864dc4108537790da1ee29bac1c903e14dce46a8940a6e3071430e536f8842118a982d30512814db63dc925d06d54dae21893698a9e12d445e88d2a6cf1dcc32887990d9a1dcc24384950c6d4d9629e856ca6c7111c2b65361846e08429afc9410f6d4d760a3835ea6b7051c9acd1b126af0c9c0875355a3fa17129a9c3b70f714d463a0931aa68f10cc44c804e8caf1aac3a987cc8c37195c30d52bd8ee216ec031806100ba14f495e9187268d4d3e4928948a69b099417052c988624b229a5c07901814d263a592fb092a1e729a3c5a101ea04aa9a2c3bd07fd4d0e0a1812aa68308fc1af426385ba0b7c1318214a67f15cc46c88eca67b00948c6533b84ca0e1a99cc3ef112e4bf2905c1d724154cde03c80c8a62f1ab498b5335a362043a968d2d120e54a1634c9284a5934b24906533383de0cf2998c94923fa4832997d1bf0f714cb634f87b8a20b47f44019104a65710c42d485330e8a153a994c7ff10414c9e09093259056200291bc6ad246d4c8e03c80c2a6431db43f5531f8b4e1e82307c60f0a9e2354482531d8ba61f3298dc69d0f6d4c663568759262f110c8a35315a37e1eea49ac51912694c4e34e9303262346fc3db530fa4ba0db2986c0e5018d4c2e35887cea6131b4c8e453078d62173c3e65305900e17c2981c537260312742e252ff847207e297dc74b0f354b9e24f85c4a593153c957c8ad11d94a7e24e85c8a50b10c430752838eda49fe36987eaa4f723642b9527381c6031a92dc24911a11436342850ca4a71084233522da40e1712906c49d2215482e3a392ae98bf1ea462f44b78f5612da8cdc19702d137ce0158df28b9b1eb42e6516f8f4e48328b0c7a722c144ce3d3913284eb093413a513780764bea893c2ed25cd273e00b89cea23b12748b7511787ce49ea0b6c7ad02d9) (q (ReplayFast.packedGroup 6 0x562c4ac87b30776502cacc93feaa635514ac58a750f661c0c5349531061a565c53892551292200c9b8956b2716290412f91af2b370e34accc197080d565e2ff8777286954c652e870314d2562c53a93710ff629cc53683ab036228942ee8a650d7e51e4a985595904a20f2ac8c63f1205562e3818a690bbe55d6ac58a24aaab1a94a9cc3bd283d50d629e94348e07562c512870314ea4aae1fd8efd8ff24aaa381d3710e0639f6ac88a728e071c0c29b8a6a8e075604352876314da1c0c3eb89490e961f348fe8efd14ce16a473e4efdaa7229aa73ed5812b260ef452e95750ec61c0c3eb894b26e25604ac983bd14ba1d2c1df8a410d4a0e4443c87a92aaa249c18d8e7d1dfa1e5cab05555ab02564c1de955514b9564eac98a730d4a512aac9d3712b2329acac7c7630a6e4e229f9d3f3260556369bb87d6ab031d8c9b8958c8e07562c51293710cbe1c0cac08a750ec65636535853727125512ac0d3710bc21fdc5358a6514e654f629b95888e07562c512870314ea0fec2f0927714ca1aec538470394d6560429b866b2a791c0638186770e01336e2fb8cdaab1706c453655898f6e46fc973558791d24b9aac2d46711d9560e0118210ab031dac52f557f90061ee2a98d5310fad55f624d84e4a1ff173c87f557b80e60e2a8cac5ff232955e694c8a6aa25b1d6489655778ea20c3419e557586a6297aaa0c74b0ff61a943e78a5f06a6495452e8949077a0f048919540aae71fdc3e7557187ba478aab7c23905f155b612f8407070d55ae9b883bb27162902ab4c0eb05f1559e8f1866d06d1559643c94bb14bd558e25a85170df155860e981d70c3a29baaafc6470d8a1be2aaec6c72391241647188ee917f22fc482555b847a07e2aacc48f0899555e8c6879caaab0bf452f5371a6e229b2aa9c3d7049a530aaa8c6490f3d553e22992e9129a2234272537b82320d329b8d37114ea1fe49bd554da5ce552690389410f794f768df85c6a6f74dc453a876d24824dec539874314ba1cfc537937114ea1c2439e93dd0bc229ac53292e7240e2504aa453dd836228929bdc6a526e229d43b687f524821cf49b88a750fea1f343e78a5f27ba299438481b1144a177c5358a69093e171447788f3111a49a49bd8a5d077a0f04aa0d54114c14dee9b88a750fea1db439e87490e8e299c537930726f6298c49a8a70a7bb4dc453a87f50eda1c24369927f0bc2176c3f68a2514d20f3c535811b2a9a2244476953927ba299c5308749077a2972aa6c70b0e0a1c2439e888311b20d342ba954386a2169c3ce49b5936a106aaa0c90114814dc6aa08a6f0e8e29749b88a730e7a1fec35287cf2a9a0f04aa78a40aa834dc453995410e121cf4355955114ba1d2453395530f9a29ac9809207129e24242af92d70ede550aaa9d3712a8955469b88a730d565534aa78a4107821fec8b4554da6e229cc382873d0ff65532aa7c94922464dc453987fb0e161cf43e78391077a29841eb954b849a0da29b8c73d0e7e1d0c5378a5d26e2252440195498d46195430e81ef123229029b8c73f14de1cf492a8a710c921a8c9b8922eaa831cf453195411292552c53987410e7e5522aa5c7fb2a96297453186b12a822524382873d2a9b1f6c3e783d7077a2982aa5d5411292298c39e87490e8e55265338a6f262e550e92a8a70aa83298caa1954114cd550eaa18a6aaa8f093452055438e8a29bc3a08a730e92297489191fd0e161c242e285c70ce60534aa3916928da0e44aa155478e8255163fd8a72aa8729841eb8368aa835504539873d0ff64c1aaa0c73f14de54fe2218908aa7b1714903894f0fb654ee1ee8a5eaa7317142e7849d14c54e6639c951927320e32897c6b5225d54de396833c9b5f0c346d7833caa6b44048f15533854e0a8c0f18261005154c63b28a5ea56f4adc308552f8e860e7c3dc552d87321ef29f5c6af27d5502e3d9940aaa571d043db434fa562080c4868887069d54a632e8064aa4f192c23454e18f165382092c023003a0494a4c552585620812a91c1430f1e1e0ca90c12f0203040407f873aaa3f01c4070809901365324060951d894a1b5ca804829916e20a226fc6770d0a136226bc4df0cfa135aa8dc4d3098a1a4a3d2c0dd0f4a1472a8cc31304d20e32a8bc625040d54564158853023a08140be82a90181544e01580d91001544633f869109b5543e011801f02dd543637386db0d25542e19981128a2722dc41a450d8a1a144a7ecc039006a3f62439c80f10e60ba2642c3e107a60f6464255098bde43c2a83c7510f31541608e800f0409540e1c9815a8fe31b541fe87f0aa031ad4a0a54ff8ac253f6a4181110ea246c2a7dc475102153e61d587b8a9ef19f4348829ea9eb12fc2668692a9e7089c016803502724932a78c5c30e9e1dbc39d54ef89ea0312081c10300e60dec0b7491ba4ca246a30bc617089153b6081873aa9d707240fa4615865a043a19dc23d004646c419d861503e953a61188210a9cf158c08854e58b1204baa71c74d0c3953863bf873aa9bf15bc2e154dd81ee0442a6bd4d7088d536e039809aa9b301fc0b454d78c8e1192a6ac42124a6192422454d380d202ac04694d198da2082a67c0590a5d53362b08110a99703c40ae811f105e20eaa64c07101c2030aa63d10122aa1f62a62c70f0e2e530e8f194c1a24a0da2a5fc07501d2) (ReplayFast.packedGroup 6 0x51c08b4439809e226421c4ee5899215b25f7c3ed1dca24ba2f9c5f30ff62fbaae5c3d72b61572673d84191cc1571670986091cd956e673a84191cb9567e6d28173256e381a5f7d59f17de56e2ae0c2031c6d56e61eb8ec497df0f0434585fd0c061acc5f795c52b7207d417782a097df1f541df8401051e570435986810d1617fc30195c9017e0b6c5f78214ab931f541df8402ab83570478987d507821ca439a85ff0c0211942f485e3033a1684ae3c5b9290556e634586b32b720bac11d82a0ab8b1f541df8400ab8703a429755c187821ca4030806306be4d22adfc65b0df1285e39487210926285aadec4870f314a4639486810d121cd42ff803d0076010450685a50a2a27e494889e8ab7708ec0fa55b98e524bec12095b79cfe106473155b585de1002ad9cedf1dee15c46f6559f877e567c76295b187ba31faad7c2ef0df5567e1df83c10bfe339c35c8761188e0f3c8f1894b10f217f46728747072251a463f488f86a60c722f9c3bf0e521a042f98aaf19d61fd43f687eb111e564e0d58b569c1b054466e488f8bfe339c301860107fa17842ef8c7f04323024663846b19ae080c2298e3c8be70f041c887290d0217cc2fe85ff111e2bf457d8a8516021d1c3fa87ed0fd60f3c5788e0d28be225490385c90b8e127429a8abf260e2b72706c3cf05fe1eb40aa8a3707fa177c54d8a6d15ce1da449785371d01223e7068153029e223c3fa8d66911f1ca434085ff0c0618044478d670fda1fac5c483fd0bc2177c65282191846358c23582031c79223e6b387290d0217fc3f58b890bc2177c4474e0d8e521a04ac9959f0fea1fb43f581971c1956b6121835eab3f1c84359959f2b571fec3e655a981ee568e03991eeab3f1f1c70687c7078231ac17f83912b3e517c207918f1cfd567e2fe8d7718d61d1c3948721112221e418e83510f3a56762b09482ab27564caccc1ab1731564e1df87f502d63832ac0c8f324d20daaa91c49f0b9153960a9945ea7d71fdc9204f9b8ea61f4a7bec75b27d5164601a85911ed1374640985ae9197232c28e45998b6222d447245919ba2373c01c80371f363df42c886310c6a16643cc879b0b12548a7d0c6af228d164601b8f7d00723e6c6e88dcf1f42085401181cd0b321644ac0812e8b331d3c2cc531f828a53927d0c0391f36018c02f931f1f4216242338025025d4c7e01b8f7d046a08dc98f558b81ea043aabcc327259916662cc875122753e1e2108448915322a44724599806e3df401c8f9b1ba2373c2cc81450b12121c0978025020218d42334599806e3df401c8f9b1ba2373c7c385912af218d408094590e7516462c885990e753e1e01b8f7d1f0e00e47cd81cd2ac208527c3c233046a3e1420c8f86aaf300dc7be80392af23e6aac0c06100be462aabcd1a72af2050c3d05579825e469c01187a12ad708d410a556581ea050409755618c6218d43cc555b838a07c2983c755260d55060738098aa630c4c1348386a91718f49b08636a84f188411e9146887b1ab421e8620a8471ad415252b78292464273ec76f28461cea520c0e701d61362460c77d0f121cea381c6ef0dc61a4a18dd2b714ea1c0ca13831b2a76433218dd2b714ea509c18d8a690ec64dc41e787db14be252c43c95931cfa0e4438193710d4a0ef41df874b14ba230452095612975509e18d958114d14e8e29b85caa56f1c0c36395750eda488218dd2b714ea567c9d18a5d0636522c53953ed875650829d1d2b714ea0c6c53993a314ce4fb449b92332202495453892612af229929f6d371284e54ac53786950caa4fb29d1c771061a4adc53a831b14e64dc43d99597286a29c42fe925514de252434b93a2a7db4dc4a9594270d3e29bc9f68a40a56f1c0c3fc955c86371c0c18d8a750fee557218dc6a50e061dc43fd874b2b4e1f3c1c883bd2ad229c492a894b115a21e446087992a8216e418d8a669183297452086552ab629bc0eb9022863729745209371212e2304484865525ae10bcab085a70a9e1c6418d48c194ba290453781d7204608ec0fc4703ab1629d43d9870314d223041868751256e29c43b086b912b21dc497a8a5f07ba478c4a488032a62566ca05553191820ef4ab58a72a56f1dc4ace48c194ba54c4ac58a750e0629a49b895a314de230452081d7256e29cc352874b0f9e0e44ab48a7124aa55944a55569a45e4614ad282332ad14ade34d81d70ee24dc489583b5127e24f449b88e310f2440430892550c7e29c436292610c6e29942c086bf0f4256341a88713063523063818a690ee254c4ac58a7526e21aa4ad38a730d2e566453885ff0d8a498432595a50c6e465c5328517256e113c24c86bf0722139446087b8ab3354c4ad38a732b1629d492a894910065662ad3c74b28995696362864b0df14ade12f958b256e1c94acd8386a56f145c354825f0e0629a43b895312b1629d49b8944d14e61a5cad287990c7e192c37a8a71053e49540e992b6ab4b169c2dc8a6714da4c14a9555a38ee2568635192d98e9a195496c541d83a65072accc3ab2559522e9b8948aaa63562c53a870314d254c4533959914ba1fec53983ab2842567e49b923322024954538926114ca44f45355599ab1629d43818a690f660c343fd8a730ee21d44acc8a41123224dc880925514e256762ff86c50c96462431b55998ea21c0c5348771061a)))) (q (q (ReplayFast.packedGroup 6 0x5c3635384a5258a5c2e15e80e3226d12d624d84b4ae134d4c17e93d2ae0f1c8c395879cae0b18042ff87350e52166c8a1c48508c90b7eb3a80f122850b5e16f868705ad1c36387870d0ce95c0e3a587d09f372dcc2ef8d1e8d571aac7cd57018cfe1f4ab7fc9510fb95bceb7984d4adfb47bc88484210e760c4c0144613927e238c30956fb8c0217f422456f980c21122b7bc57121495bd60398098a49f1a9c12086f5249e1352b79c6b50132135ab78c6c50df95abe1ac96af02395a06231968108cd53b608294ecaddf01a4b77512d8d5a44b2b77c0cd01195bb6356861cadd70a1c34956e98026076ab5ac41f2d695b9e0de8204adcb53d404d56e3805e11dc92656e180320524248806482c3058404656df890e0192b3bc06d2ced5b760b9806b0056037409b817f006a2004406882b106e31b408e811f02ba056cb0f808d0a6e5b6e480927926015b663c1878f2361467e0cd919eadaf17bc92688e50b655b563b78636ada7493442381baac2b03a4b0a56d189f2039406156cf8f0e1dec08042a7a9f6208ca53429d853a19fc15356cd8f021cea8a1d14302395b2e3b78214ad93007404c56c7915216bab33c4592cce10dab62c48f08915b0e2448466ad83133c04d56bf8842120c22256bd899214bab5dc48d0b855ae606c84b301195ade035808caccb1dd42ed9664ad6b11c422a4845826e05fc422811ead67090c03256b18c122e4ab57c88b10655ab611a835ead5701a406680aaad531954b53c6a30df55a96080812cad47121c23156a181fa04bab4fc07101c2026ab4ed4c907ee5802b4dc0f5263d5a6607a812ead2f268c032569581ee5332a7dc03929f55a4e3a8830d23555a4600c8064ad1f005c0325689ad12044219ad1b102210c9619a83250e7551160c89444ad1b108c223568b821e5a268d691b0ad0f1dc43b78466ad0b00e420f9346ad07044c19383370e755a063678638acff0cc48c6567d8662463ab3dc07500ee1a4aa22c5852889185e2478616acf30ac4054555b8462556ab3bc4e3015559d60c594a6ace7107c3128456ace3064c9a554e781ee539a538c6a914e159be3aa87d0a88b0514a22566d81c20262b35c4f109f61a4ab34c46f083e11542199667914a22c2b32c6d30fe5598e1c983d3125d59861fe8210a613176c98451038eca0f741a9910323c5597e27f85070d250af615e82c90d2559762b8811eacb7122431892e0938706ec4e185aeacb305142c2812cacaf06f401b880d101e213442d81d905ca0812b2ac05d00b6112401381f4aca700b409d803509025192b28c13701e205fc422811ca5bb140496e564f88d211ac02e8021018953360a494ccac9b1414231515b80ba456a45ac21d037a0772001c8b5249a000c22a564b8a5e1a9c26e564980f60af40625647890614149b7516581d64592b22c2c10426007c0625643805e11e4926564180da02a2b1fc7570ea607d2b12d62502f205d46c6516b853e45ac15256298d1617f430196290136016c07381f5053d58f62b88df0ac7736842f78da29d733ae42f78eb4ac7305243cf563780f247bab1ac5712973033ca5c56339c0a17bc7015631ac12568ab14c68b2c51561e29a9586ac5f06c4595562d819e370a2f9c6b30e4217ccb15c7fb0f9d58a615294bd0545584e2b09618811f12cc06c808eac1f583c76984771ddd38d6b098e351c51589e0708071018158966ff81731b31588e20a8d94ac431a2cad482a2ac3f0354b0ec06b0115586eb0d8e69082e3932b0dc41508323942a5ec5fd0c0652f2b0cc14101ea0442b0bce930bde3a62b0ac4cb0135584e11482231c1d5286a5081deac2300bc0168e1cac1f11fc23d8eca919306f44644e8d8c4a3a32b06c0d501ba3682b05c567099e112ab04c01700a2026ab03c3332b75581677785ef1df5580e01b80331b6d580603880c4abff57fc730821f1c8d57fe11682231c5929762438a5cabfb3bac2f78ef6abe7035403595f2abf704dcac58de891bf047c46f85aeabf303dc08a55f791ca16d2afad19100a656a2ac5c1412b1557ce045816182c206eaaddc5fd0c0656eaaf8d15510e957be09b811eabdb0314af5c401034157a601c80351bc9579e04d95e5803a043aaf1c7290e6a17fc30085a10b3e13cc23240b5816a1442af0c5ff0c060852aefc4191cb1577677485ef1de9576e1b786730b9557662fe8603047a07d2ae7d2af0aa1183e34c84310c1d467e27c94c89cdf14dc2e34a7185ee1bfa44dc5fd0c021124983919e8be7573c3e385f3077e0f04359889a94bb17fc300858108cd226e0da83910bfe577431f865b0cba577c17182f705de578444d8a8914ee297418283d12562094c483912306d1226eaf087290d0217fc300889b14e2297caec835307a23b141ff8401125a1fac2338a690bc2299422981471cdd226e17f87290e42094c1e9836911264554932889b2bb6578c3ce55db8e521a0476283ff080224b43f585e12bb63b5c35e8a9719b62a4aaedc5ff0292576aaf1c351083557862ff8a6114f22acc5478ed78ed20f6495882031dad577e2fe86030cba07d4340868b0dfe0a8426580e9013600748c695b6abbb1ca434087210f36574c96355db930201924afc95f00c957664ac80649de33bfc2f78ef0abaf131caeac48b088d574e17a82430df557460cb816aab9f1c8435995aaab9b) (q (ReplayFast.packedGroup 6 0xbe2bd9c0e701393f3e11f82f88847108c2574f8f9f9e06147c757b183f63b1abd7c14729b95eb612f830d07760e329cec3bb27391d6e29a84d1893e172a0f3c75b03cd130e26184d10d25516e1fc945aae8f17dc3b482032e8d5eae29a97a89e733fcc0b98f38af5312742e557a7acf6026abd2d4bb154545ae8b5807305495e8e07380a0af4312342245701ae020e32bccd799075a0ea45d7579f8c925e763b78638888b108c222579b87ee5dd2bccca8d074e296abcbd67b2a815e5602788cd0a39187e30e861f090610843568444822705240895793a9da05a2bc8c5350b955e3e151969f282d451e01e803b035144c601080c28c431eac29a892483cf1ab48a394e303ce44c20f8c621284e07c2bc6c2ef23bd5e2e1f18938af131a9c36484a5258a142cb368f8709b148e636b9238af0f09941fb838eaf0b129435392c52cda136a88ec3e30fb919d624e867511a249a4477911ca6ab47b429b935512915e0e039809eaf030e541cb8a4caeff03dc6d781f300be0442bbec6a90dfd5dee129830504065de61a582b310d62212a9bc71d2a6d4e5612e9394aeef326c1f38b84aeeb09948d75773828204c2bb8c765220245548f1866d24ad4db6956893722aa440439f869726da0db4389975d8cda478a308c6970e7e1842214c02708525d72bb7c1e303a15db60a891f0aed71aa488fc25f053d2456bb0951884f30e9c172824904f10ece34c85f503ae09241d9891510ba447abb4c39904a64ab492e9256aecf0e643dc893722aa0f5c3b292570cda4dda9dbc9370cda4eda8ded1bd245d5d9612d86a90d255d8e0aa87dd0fb619b433587110b995d8600f802302d155ee04f80752af5552e4328942a6ef4ddc8f153bb85fe0e749dd439b85fe0e6caa542b78d860adababc3972ead54a632d9528a9e317fca7853ff8f664ffaa27c7b3289d317e2fb8c5e896f127425b400388e6000ab63c4792d8d5a162379684ad5f04e4b575683828e5a0a73ec5ff1cf9588633c9620a5eb1ecc97a52f780824bda44bc765112d26d61c989b4915311cc45453ab8e824eaa16fc18b05bd5a4e3d99692908b03c442256dd81e25b72af9c1732be558a633c9628a7df03d49f7554f8d7e553a1a7c769069d531633394c4a5931d14964575f860a5d7abaec6cd2eb959de0699676ace711ecb39565d82765972afdc13f2bf559160719644aba71aa4ae954d3819a534aa8bc2232a2d535624794d4ae970514ba5574589f25d12b9dc4892e755a76070969ca9cf0524a735497843a525ab0fc1732c3d542e0a3950a99b71aec66d5485877e5212a4ac23929294c5e3a693168fbf1d843ef49338ee224ca496c775125924ae119892a92231b1c4884a6186362982b36c0712cd9592607196488b2300cc2c84f8789063e1ab00c0e12c0143fe35890fea6df120c9b752e3890a4b8a2f6c67b0bd918b6241862ca38f1b5c05f82e0912f0fa444b91c6aebf09341f48368aebb1dcca45572386225c8abadc7f722d126d61e989b52cc55d561779418aea749a44a187baae271db4b8953b7a2aa0da28edc1530b9144e6ba98d4923b6333c9db8c5705fe44e456e97550cc6199469e8153279e0dba9dbd7531a9244e434a93b71a8e1fdca11c3c1283d4ede89c86971a864b6632a8f7ca3b744e4ba98d490d8e097cbad8d470d2e1a746a18cfd23b65d7496c83bb03de4edc2619422a5b35d6cba98d491a8e1a5c6a186950eda1fe496c575d8d2e1d346a15755872e0ec41d48ccf1a8e315c3ab87f728995d4e56e91392ea60e5c1d8975f199d5d4ebae8ccf2ea60f5cbaa575da2725d7467e869d2ebf5d646a3575da272097c3d98add2eb6351c34b8d430bfa5c6468c86551efa315c69e93d9101624dc919913caeb744e4bacc7fb2b4d44e65ed869f1a8e1fec89c575787ae054c44b836ca2732f6c34d8d430d3e351c3508cfd0cae44e42638908a2732f6c34d8d430d2a44e46a486c72abf195437c51398d2a2f6c3508cfd0d36350c34f8d470ea6195caaf8d4515ba34f48b483910bfa1ebcbab8ccf2272306436582650d261304484555f8c8e557c2639146a2731a7c6a3869b1a8645a41de8c572272325ababc6630cca0f5c0a993cf06d95d56ba78765192d5d4e1828c96aea3454c8f1574f8cbe1994a61528f847e4a3aba6c23903e122a609d841f0ae210dc45485b0ae97162c0975749aa320e341328210ae8f2494440834a866f051c08b833706695bb622296ed089157c623e80df100152de07480a08ad70e4caf8455d890a13cc23441218aba15ac39d4003807215c4a5b8003000220c4090574583364c329fdc1f127f607caba1c06300ba1b2c17c574184461824b9fc1bd03b54be607180c52c924be2b9ec26705a64be2b9dc63108c95ce607284f9032a4c8ab9bc6c90dfa5cd633e8510ae671b5c28757318d521bf2b97c111022e0074b4881e90131001e01788a71022001c219572d81ce5bd29a5c0e32695444e889851cae5703a426594daaa4f13cc2c09526ae530604b2056e182925b84088572781ca03128b2c24122c95c96040807f0d255c8e1878028ae4316042f2571f81d614baa74c1c529d15c7627c971b81ca14bab8cc6c9094a5c5e3538692abe30bfcb3195f106395b1eb638432ae2b1dd45e657138ff249029d3c7b3274d5c4636a83fd0fd95c3e18783112431) (ReplayFast.packedGroup 6 0x3e863ac8fa0b2070bbc37e55af8d521b2cad759018d961beaa65c18b299563fe364850eb1ef145c37e557d8a3255f2c22c6c530895016364940491bf04ec46f475d8eba15b422098f6a85b50b42e558fd909a243ac5ac3050f5a14d4c5a58fb82f23d02c6bc7af31ad63e620081a6a6634cc48f154c5a98a6382bd9d4732f6612b428858f7821a0192bc7c25b2f1d508e3599422b1d31b5cc7458f58dae505ac79c48110215d8e97e91252ec563c612d86cb05de0b62c77d26912a22254903853723c663b633585cab1d71a4416d53cb82a64f2ac74c0bf05b5639e171841ab1cb054cbd458e3849a1afc44b58e18d7e478ac38c30507d261c2c6fc25b05b5637633e86850df5636eb4f82da923717dc48d92b088b719343bb86c508b618da48ec5f50862247240bc5fb060e205ac6cc25f05f162f637f98bd0df54ddeba79376b1531294c5458d78dae5052686cd7308623432c6ac1531711634e1ce831cb1a31aa437d47bf8f7e0da2785c5d11e155f0636687732f8151d60ca9474b19f08fc8d44daf81ee36ba9e9c5f527a64e82c66c45d0859632e10189b8b19300f401d81a0a8df51bc49e58c7849a225ac62c2031122630e441834ab18314d42998d50b163205cc5858bf80b6098e0598262a7f324f449b892724664fe2c5ed127316d62ee0808132a837448c401941b06d162e60a1812eb16f124c29758b5a4ea61dc4a58667124d62ce1de91af0cfe54e2c58c875063962be11b8216b15b1b04a05c92922a647b23abc757077a502ac55d72502dd48e62529238b0ef1eac3eb894b30ee2522bc4c5232f1162a636485233036629e7c384d4a9870fb436082532985629649388ed0b8944362fa86992219628e8aa88feb1430554883889524d2481c4a198a0afef127cbfb47ef8fda1fbc36985e4b1431ee43319790a4f749ec4a5467185fe19c2c4fc6a90541627649e88ad0aa1626e88091552acd626635482a2b12f1ae431553b3a3fa200c9d99790a6234c4494c530fa61e1eeac4ac3a50f7524be1cf892eac8b08ccb225599ab322c02c48d84f31222abac49c3d7224162461cc8afeb11f52dcbd186feb11b1dd439d588b957e10c457d58898d4a1fdc3e658878d7e616ac42c3290e754fa612482e527d15fa643597e8a917440442e46cf88c21ddc367948ab1070f84a38587fa6621f6ac3dd87b30fd50fe172943ea3eb1acc8fa86f30c3962063bb93fe922f17dc35e8203122d61fe5f583b114a547e68fc920ca8570554a1585c6a63b1d5c98e55638d3210c424e86c70d4a483447788e3117a4a1431f9562b0fb481c9065861b0c2311c1d58ce8b09f0ec41cb8ce8a95f613ca575849b09231a41d48afeb0f70ebc1d68afeb0f3080c3155877924e61d68fe93f8b0e71b2429186fc8ce31ea43385871ae9e5d9ac37d3a5125161b605f92c4b037148cc0d983eaea71b04ba95535aa6a24dac35c3b10f7561a61d88aaeb0cf0e9c78c54c5a2a64b9a38dc891298919c6338871b124e49a4a62c94b2acd19c633894c4b0cb0f8460458638352069403c80c4aea71afc609492faea624bac30c399072631a2c2fc6c107c20ec4a3c91e2b0bb1b2c91e585b8d3e0ebc9bb57658d965d92c2cc4890b39615eb0081a2b0ab0f4c617585384660be2b28c0cf2ca148e629185dd2471614695f82c52589613e1cc839517d5613617f8c3aaf775c94bdd584b87260e5c542584987620eac5425811b0220e3ac23c37d0d255e162919784b08b191c37e52218eea177c91058438a664a32c20c3d506d960fe35385232f7960f67cd8b730bb62e1a7cdc17d0bc23e6ac1dd279281d60e62919837894a1362c1ac49f02aa0f542e6583388623392c18c1a10fca068a992d325023d5f26b9297c8b05f0e5c1ca8a52a6770fe499d582d8d9a18daa0ac6b30be65052226c48d089960ae3ba86d50bbe0ff43f952c98a6a4b22c14c43119bd609e0288028b04b0f4c59357c78d3e4e2c17282492f8e24fa8a0c6a30dfa450430e58238f7621f643e8942b0431b2c203581f8e621cd4b8c581d87560ec4546581bacda143ac0cc24905ca5edac0bd67b013d605629a893d302722b42a9528d87321e9c1e8830525194586182874122c1604612f83ccb01f054c2e551d78a66475a38bc6710e2e0da28b0c53322c160360aa814f15f10e2e1c7838b061a0f32c05d7e7207d60263048434b00f05fc0b0580588fe2042c01c26507ee0e2ac00c3b114b55ffe1869786affb1c94396879eaff70d4c20d57f9a4ba4e2abfbc6c311a145863b59160afeb054c3ad57f3a2aa48cc1cc916cafe300fc020863cafdf1a441504859840a216441857ed80c6084abf5c44f0c555fa61ef93d4afcf103c8274c0b981606ea0b0c06b01aa05cc0b057e5805e154abf1c1550eb5475e2fb91d6afc346c408a4ef3804a009c7794e818f5a0c14480876b1d015f7e1e9825306d95f769328cdaafb70e5c12697b708224ebabecc3d1279524762a788d512395f5e93c836cafab47f489197d38b965f46339836caf9f01cc0b757cd8892135aaedd23322aa576abe5c01d02215f26a76816eaf8f218c13d57c582a62e428ebc767124d18a615991d70c515dbe187976eaf870e5c57b576f84ba5dbabe0c1fb0c715efe1cb839514b15ef625284daaf7753b40b857b98eee2752bdbc0890d4209eabdac05f00b2))) (q (ReplayFast.packedGroup 6 0x394ad05c1b1036a28fac80c2f33201682633f86870df54a4e2489292b40f217c4335a058ec2454ad01d0ef0bde439ad00d0710822432ac08d81107115cd633b9734b3ff175485b59fda8de1ee2cfdc5b90f3124d6198835e918724d44618cdab3f3438c7d184e321b923e647c99f7a3fa200c98087092635494636480410076129492859f59292200c9d059f393a606d44b147738d9a1dccbf859f1893e4d52cf7c6c90cfa13bc37c59ed8c965b521dbc3b727b221f419059eb84921a7c1f086c10f52127448c893f126e2344880870f28e1498e1249262b3d31d941ee8ec6a8fb0ebc34f83e128fa51c2cf3c03d00821692cf2c3dd242561ae3a1831d10fa61aa994d329015518e63a686490c71678e2b88fe6b3c3026c05086a92cf5677e20b84112139565e193959684130d1c10456df80825b7a443c6c3060a0f443b5820323a2241c48691231012221c92f91d9a3b2474aceec4a50876633248ec7451239676e24f8921138e4742c1ac3d707355fa624f825302aa60d42e584172fd223bace1c6bd338567661d1824d07da63be3608f14b1631d8cc77575d877a5dd2a3fc7ab0a6a1d24c58542d8d660efc12f947f0fa50dc629b98ef285a0dc44a4975c89a314dc26847dfa42647cc3ef59d7890a119aceac76323c5674e38587b8a3a31d9c8e858c58ed263129c3c535270d674625680bb0a295f461eb87630a6e0e5c0a985cb31de5f429d8c39d02a64ec2883c25327aa3a3c88359cf926e1ef2ce6c74130d55d9e39f9766a9830f5c78acf15339a1c2ca6059cda3c61c1478a53bb87aa4eeaab3c94f112a0c143b29566b3970e8c34f824d112a25040a987b90e160dbace4c6990e7e1ee240ac5f50d32126c40a59c7a40e253c4799269338b0f5ca5659c387ca497c1018e8f056567063a894e9042208d419e59bf847a07cacdec31304d20e3acddd67b236566e6aa08f42b36f3f440c28f90b36b09241728916b1db4404919853731da47b28e8c6bb23a166ce3b1958cb3631d24190547b822a57e4a3d59af8d3a4d4a999c3bb2f5a0c34999912f2f5d4e969d285c8b35b1c64388870907324ede1eb9377ae9e4ddc9db87b8b357069403c81a8b353644c55b83b119e9647e29280b4b05b1d4419b833c8c731dcc366982d323e18e2cd3d25d3229669601b88c8b3471224232599b8bea666ac8bc699322e4a12baac6a92ea966860e3826cb33f1a5c988571f8df25c7c37d599da0ba182480753ab836a2c229b9c39125594d46218935126e64eaac43c3dd310d65f61d88adcb14f1a9c25280bf0a46629cb995381a4664e028a9d29922a665f2ccdc69b24b566661f183dd1451665e1d08bc0b32b0f7447e542587c25092cc9c86d0fb9664634b952ab22f22fcc8b52af82d6536c12f82a2897310c434b84b9302a1ee40bb97ab255e6622885d10b240e50f2a56c7dd0fb619b4a56598f84a65fdacc6d32f253145ce1d29172b3170ec43dc57e3a4f25f8acc4c5350862154a3ecc7a90d7e126c4688893129a1f62cc3c2ef080d4db61eb936cb16b1d94c5a59858ec64dfa40fd285103e1ee2cc1c5a920d949fe2f0927eafbb5f7447759818eca61c2c4ac6c104a60fb41d288c53129625e01c8037312d65fe353985cb2fb1afc3eb5751aea224a2cbdc49f32cd65e63a7879cb2ef33bc9648cbeb2eb1d34cb9c6c70eda186acb8d20d120a5032cb7c7f5261165b6285996b890e119acb4c7710f3d4d7e8f2943d0fb6481c936c7112601186e35186552d524b5c30d86f924da1e6a8f8c5b90bc923ee47d91f127c21f7490387050cbe4d7ab59c4932d65659e35f9354b2cb0cbc3d059638bc21db43fa927ea507178494159618bc25c4acafc7fb260d657631f9430ab574a6429a95ce99cf1d2c35295aa95672acc673595b85fa1d2449255718eca55c2cacc53d0b72167acabc5df2e2565562e4915311f92ace0da8ab2b2a7142c28780bf0bcd0ae611981cb05720842464c21d1191541641788572a09654603480a8b29f0a3cb96594d8516556aca5c13102561dc408059498e961f32842c4112109651e1d48b0ab28b129429184d4b287027cbc1826b0719650600e993f80b2043ac9ec6e12cf564ee00a883d02b564e635397870e6e49f4c2e519584ca4652923c5230d92491a9d6c265275964de29b92e68c23184440f93a0b26b054ca91513f810a44fac6dc6cb04b60bbcc6d82a2b2670e5c1ca8a5aaff35fe44805931893a2342946c537251964be8f0955b0c715d8e1f79762b0bb1eccc2e58958e826252c0cc3ad3031602623d9808af7f0e64bdf412580a60492c22c6a3308964b63b198e0a81b1d14a0658978ec2625ac1cc6a7307150563d79414a50b1d1494254318d3650c29adc72d26b51f8e3d987e2ae131d0cb8456fd80825bf2b2bc02d2cad64ae35386fab253618c07181a8b24f1a64c8b58c5860a631492f51cd84a6473492f5925a4e22252c91c4910a5d551e1299546b05b1dccc165921a40e4a62c8fd4e90c3d64760e58218b0a70afcc29591ba3fa24822bbc039006a15dac8cc1e9053d645e21884b4a2af02fc8ab44b58a3212d247cc8f90be1532e03694cab22b094c1b45913872e0e64585591185de0b6ac87c8830e3564361779730b2170b6c20059098c7e145cb9853cb872e4f2ac83c39707262a2ac82c421088d50b689191fd2859) (q (ReplayFast.packedGroup 6 0x35fc6c08f133436120c7158ea883bb077418e832f2b750c760ee839110120d4434085fd0cf2152c65883312b3631bc11f82fd0df61fec6c0874330460c722a5c1dd2b360d6c49a854d3442243c2a586250bfe202433c8681047e1bec65a81dd07220d4463987fb05fa360cc358b08921f1a0433c8809047e1bf437d806303ba17fc300879508ce0cc4ac595e28a9b17fc301956a8a973b243048e1e83bb202439487211dc61e6449a868b0e6e17f433c87fb028e581c0ee835f043608fc11a918f053e0e346109a171d12385c2a587430c1232c45f897f919e10776b0381dd0ff624d440485ff0c060c641ad82151c6a152c2a69a21121e28846c18cb717be080c61a8b0b05de0eb4b4e490f8d1619e41d7969d054a47acd1e454d8bfa686c6c0454b9d12385c719847b0c1222d4c7e864483bb15243fd8ee3126a17f42ff948f08f63b946c38e171d3208a4304854b0a9a35fc6588d810c8a1eec3b4890f127a24dc42693e5102e0bf40ee4ee58a92051c3fd8ee4a91f051c3fd8e891dcb1a2c39b94dd34713b8e40486810cf21e5477184910df13b8e0a5893510121a0433c85ff0c0618043ca86f90df608fc07582152d225a3c01496df143e357672486251dc524d64048f170f2a523c6ae8061126a3b92c00cc892f0d3b96a478d5d00c20d7c02b8ee530020ccc4048ea90d1619e4d1e82a4b0032024754948f1aba015c772868b0e6e17f430181f31c525a7413b9a3b1b555a76c008bf6a91f202411f8e61291e105c754548f90123c5ca478d4d2b831cd4390856d06621f1c1e6548f8d0219e4404823f0dfa08ec39a868b0e420a846a6856d2cfe0074b0a4d5d9aba523cacdc1471269523e2ff8603042a202472391eb028e3c4c1af51eb8d021a2c2ff803b32223a32789c6790d161a0403282f72e6268ac14f4d5d9dca202434487350d161cdc33c8721028e24d41af8ea91aba15b4cd4838d182a46a4ad485d70a5a136260acc151441357675499a90d161cdc2fe86030e423572772c8090ff63c5a746c9d1143e080c4de4e2b9d1a38ca6d6cea90f8e3c1a6aed77f0719353619895cc99473c5c76a86091c5532260b1816523dd30861c8948f342d30561d8898c97bf1a2c33c829f182a353c1d78bde982b1a043458737021647bccd48387071a059403c82db080d207e3a2881e964f1a2c39b959b0801241e0cb838c90131e4c2ff86030486085431f86810d1617f433c8809120e284c6bb8caf164e3044a94835d2bb231ac4818bed0be60bbc14f82a105b65a7c1e392bf2d393046340868b0cf20bcc16d80e50dfd2c9e32d868110121a2c2ff86030486085416c82e101c6241c65785fd1aee284c31f806531e20d745f6890318d5241e40487930f2e17fc3018243042a1a04345890705b21bd4778490790121e4c2ff860304860854340868b120e1bd416d8b27033e3c4a593c8090d161a042ff86030486085448386f505b6039432d87930f2e2c9caf18f1309f217aa593c1432d224d0a483c7930f2e3bc2404c8090bfe180c1218215182a1e4c3cb85ff0c06090c10a8c11120e24347788e4905561bd4731490d980a0f6c59349079822241c4048c1d121a321260ec68b0e6e180c3008c05137a0f4460691eb071d30463c98ec51013241c3c985ff0c06090c10a863f079e10042038809121b1a2c12187970f26051c1af86790e6e3bc437a810b126a0ccc14f838d1dca0594c138dac901319e42ff8d7b185e32bcc5186bd2562080ca9c890d1afa2c0440483b1134a38cc1dd8bec920f328c48389bd183a30bc60887930f2e101c64495c11841328e60887930f2e32bc4e88c9b080e3224ae08ca2920f30443c987970bfe180c12182150c7e100420389071c92080c50f8d4d19123574ae0c5a91dfd32263c987970cf23bc424995e30286067437a952925765c12483c5fd0cf217fc6bd8d771a92628c95887452a72241c6be8b0110061a5ccc54c118bfe180c1218215182230566bd8c2f195e0f64ae04c11b4920d743c98797048618fc2fe867918223bc424986f5182a32c44e88c9b00ca4aec2968c93322e322260ac3d91d893046d24835d0f261e5c60e8ef1137a17f46198793048618fc33c91650926019495d852d182a645c6085a4984864d72c51cc6b1af630bc76b8cae97a3628c5fb8a5b074a2f42c51c39519ea0ee455b439ba862628c1cd5a4781ce6916b4780989b5b36b44d89528b48717f43019a0eb48338846c784b31c3968fe40192acb47b1a2c39b9a3bab5268e61c699a8b46f1a0433c86fd0f261bfad1acd991d1212cc749481f8d2e207ac13c6030c02609abe3c73f2f8d36ce6e981851b65084e11b8212b46737d46fc82731b19685e2fe8bf718ea33d41ca9a171c2d3b9634087350cf21c84c4784cb1dc968c6113822b1c2168be6dd84151b7d68b639487210f3e1bc43ce53aba75635ead15c68b0cf20a8c0f480e900c968a670886091ca9689e2648446b44b0ebcbe35a238bfa180c11c929b03e5688670786091c75687e2b19a14b43b1cfc345867927164ab41c883ab053e2ebad0dc5fd07622c12787cf0f255968665d28b0b035a35f2d0bcd8103ae2fdab2cc19b2cb136b67158e6304e636b2cd1c5ff0c02668ad0ac48d2df5684e07a92eeb42317f4301828b341f08e40f95a0d9c4a1824767563781fa58da729ce6b0832) (ReplayFast.packedGroup 6 0x1cdcc00435786ae31ce5088c7307ee2866d05959886af0cfc434862b03ba0f1c19c8d1314320d5c7358cf10805344e31f81dd0e521c846ae9610943307741e383390c7e1ca42fe87211a263934117879f343e68a472a847b1432527c0dc8d769abb687c3cf4d138832036c11687290c7e0774390879f343e0774736847b0bfa0f1c1e4833904de384cae28a19294133c60ee81371bb6067473c4c7383ba394a5cfc5610b8518ae18c8869067e28443158c730bfa33c458281ab173d33c618c8869067e28443158c7305fa0e443a3835334321a5ccfe462b8c56053418c8869067e1a2c39b838f078d31ce1fb83c68c570c64345868114224b6c0ee85ff0c06562c31582db042a017c8c883531bf518ae60a8e0105a218aa60ac6030c0201e407b802897eb0ddc1e34bf1b01a5f1451f4baf8d021a2c16c86071d852e8e0aa93c8967709343df4a11810e27f653a81b5185d21a63fd833f10d20ef40ee87290cf21c843e6879b26921e7432e860702925334b488c1108023b12434c33f10d2077473f81dd0f8e39d2434c8690ff63b12434c08713fa0d4c43449fd867e17cc1e146078bfe180c2dac23704290cfe3908679010e16d4742962b03ba39a4303835303ba0cfc434cbfb07ee2cec0d58a8c867f1cdc345838d1cd221a42ff8721067a32248bc833e8c0f27f43038ddf03ba39a443485fd0bfe180c201817d031e06646ff961b345e01b449580cf1c6602a4411884f142231bc63a8c4d297a1cfc70b97f9292d284639b85fd0c061c8419e94953425181e4fe81dd1cd21a2c39b85fd0cf217fc3018721068e38cc10a9179046e467419e8e171d522ebc6378c75189a181cbfc49fd83ba0d4c7344869807a00fc50845b58b6a21a42f9979890d36074ca38c7490bf375c6f886251bc918ae6fb8dd3068e37ea2dac72103ba1cdc19e85fd0c0616d402a81f30be630522dac737010e1a2c2da838d0c561ed4cd4462b8e6e1a2c04385b5071a1c840ee833d10be33d42f99a432c3516d62da862b10bf64cc2f999128c571cdc345862b181a0e1c64484068c57077439b872101ee47bc03c85ff067a45e4340868b05b60b84d2185f319ea2c2c1fb81ab174916d6ad483b1075e29d4baa8a5a867f4fbc50840878bfe180c1548219010e100471b820313fa0cfc7428399072a360c2f98bf4867f17fc30182a90432021c2008e370406077473589fd068e378419f8391322a224c43185b51b0617cc5fa8b093032344c3fd93072c3116d62ff86030552086404384011c6e17f41018d7f2ed227f2043c087040616d2043c5ff0c060aa410c81dd1c5e0d4c39b868b17460e341c885fd010e2c245828a8d0d7a0eec1de8a5b16162694d1f8866810f17fc30182a904322e8c6fb87370d160e346398087051e05cc6c8408798e61cdc3458ba3071a68442ff860305520864707802d03ba38bc1aa835706a60e4417185fd19e228646bf8c6f17e21af43b483bd049226946c0886910ce1a7c8ea885f256218ac13d8475010e527a678c5ff0c0608646fb85fd0c0205cc7248e431b22582cd1086f31c8d2e8e2ff8603055208640ee8ba31c5e38dc1bb84151c652e8e15485ff1d1a080c6448ba303562c22639c2a903ba17fc6788e8d18e632242038e5298e717fc2fe82031afe0aa40ee868b0e6e0e341c78391080e35747268df906a631cc1dd83bd17ea360c58481732f8d357639b868b071e17fc10181dd055a0b945fa97ad18e60d4c6dd819f1cf133c62ff86030552086471685ff0c060aa410c81dd083238ba610d5a900a25bd2508cddf068e38ca4fecab304063032404c7690d7a0f94bbd431d80c2018c1af41dd863a077440487290e4227f418e81dd0ff6226a4fec48d121f1fec3cc431d863a35f40da8b0a863b20243408679063a243c3ca86f8921f17f430081dd063a1234223890f10121a0433c852d251e1e5437d431d90124b7c487880903ba1a042fe86790bfe180418e84830c5a3e1c22385230dfa159c11f86890cf2136c07391a8926b24d4240847f1dcd24d6a528efa863b0c742da481388ea11cc77d45b58bfe4eaa18ec90f063a07742a688090d1617f433c8601294624d423985b513fa1bdc24584470962132429682a123520d6c09f8813231e0f34b124813807238d450886251b5638a44098e609423383c7168d911027036c1398df28b6b11cc01c854d10120c7471a81dd0bfa18042da844b096204fc2f780dd14224a822dac4730072152409f85ef01ba16d4508881297bf17f430095d693fb3bbc3128e3e926b1534404831d1c6a07742fe86011dc238f470f8481006e00b449a96fb0896122c2588ed91dba133c6cf80d9254524d618e8e1f03ba20241a886810d1617f433c8601126a018c11f835b088e1bf472b84c90542367c1398bf1175e2f0c39f83ab05fa51bcd0e49358a92243c0ee85fd0c0224d422384b113fa14b48d449fd9c323b6249ac1dd0882175c76e490f83ba153440487290e6a17f42ff860100ae00f40208a1b143e111c34b873f0c261e542d0925113fa27b4a9e8a068c27357478b431d8476180c2fe81f30be656ec19781d303ba10bc2a688090d0219e42ff835d063a152c5108d83196e3c4c24586fd05de30d410183d91c6e2c9c722454b8d2e1cfc30993a0863b180c2fe823b03e617ccadd832f03ba153440485ff1436))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c01c80d5005617f430089db0916111c25887352df600fc6ca8dc501ca30545d78e051cb601ac116808d1d8a2074ac58d5d0eb9365606a802b0bfe180cb77881d042a357610d82351d1253ea4f3c9db0bfe18b42798ef68f4b3bd477489db0bfa180433c81090d12136c223848308da112c2a495dd027e1e942d788e513ce03746d2802b1dba00e4926822f045239d4b038e2493cf276c2fe86010cf21a2426d8447091e3c1a3d2cee913b617f4300867902121a2426d84470906123c236806300c2112c2a487290e421e943cf85ff0c06581c10a8e349193363cb038d948f4b15bc46485fd0c061e940158e852c0e07d419c8d95082a3662464d6992bd11e9609f80dd2bba4a9a084c9db1c36042406e8ee88213042476689db1c361a0434487a5182a53746f895a90a9201046c3850f119237347348e3713cd232634089352bba19e437e8df11d8617f430194951ab91e9608489db1c363b3476896070f4a045cac585492bf624d4aee8ece8f4b3b4419887a51173381c0ba8e9e8f4b19e43908ed106621f4c18c960713b6386c76689352bba1a0437e8df50f4a04fc77a47a58d0219e44ed8e1b0dfa039c39b868b06620e3439087d30632581c45c8df7119201c4b4f966d09620bbc060960102fa13843d28ee8919336d46db88c91b7d37de11f95e09beb08fc39b868b071a17fc3018e051bea37fc09f88c9042a37da464c02d006e23241d783951569344e01e8d129da33b34716410993b63b3439a85fd0c02018402f805300b25bec223875d021246347164ecf9e0e357677a8e251aba37aa766cef50bfa18044ed848f088e12c4b6285491c3638647744e71abbe39c2765c1812ced395e0bf8e569d93036c06a8d929d8b3b0c4068c6d011a3692409c8131db612047704ec3827e04dc6f44eb38ae2374271ec039006e38f2746c13f254d3a2609f813d1ce53a16016802b1b1d22e601989db0bfe060473c81bb0552210442389d7294e138431688b9249a00b471096771c3d22e610d88b91c6939e60c08c0b2e5139b606e962c9cd71a0434496010182067c2854e699df658f47704e5781e2237a72ac2432351392e19c95d89c934a3c3cd4e3b8076371a71bceef09c63b82716c7290e421e7a715c3a30f7138a63f285e89c3b1a5c39f8f009c3717f4300848b344d38061f680869bf73bac2718ede9be300f407e95a29bc715343cf4de18ade17926ddc7c70ba936e63e385d69b6359f43cf4dada9a2022a6cecd0b197e05545b548e7823e20d641a88e70b65361e3948735007a01042d04d8380764fda6bfc2a107993576b2995f6989b132c2ec49db9d9e35746bf85d70996367406a802b256a3b3409f85d50a923b443948721189a3b4c3cf89db2c0e08a470e4c4d989a3b5476887e51d661e4c2078e6c93b73b3439485ff0e423b4c3cf848113b6051c92688e50b6215bc2ae8ec90ae25a646f14d7f9afe3b526aeced51aba313476886890cf21f947598d7f1d9e17542eb84d90816103c2088e891cda395414795c09aff1fd46264d5d989a35743fa8ed49abb4ad47674d1381ea47ba67ad7cb0131313676a8ecf0ff63b442ea92b50bae152476684b1189a38647654c4d8bfe18042958523099617a42f18465189a578c01e80f503224bba678c36306922a3a65bc5611a9932c607a9658989b1ca439a85e90bc6066c2d04c3d899652da60ec0e9099602842f985d6982b00ec60a4c118bfe1804ceb4bfd97c202246814baf84660b0445c4b4d80d6035c0454a11840625624fec2c52ce1276e01b854d1c75274605585190375243601b822310192226429888906b121a614a966c8c5701c48d9440984420d1c102435787ba2ff219fc5ff0c060fdc10c42d9819e036c6dc41dd82fe06046d84087867e021c0ee83db34162e620eec087067e0d5c16c840903ba0f446268cf507560d4c1e38e6886af0d5c04383cf186630721abc33f07b2021a16cc33f010e0f6416c8087079e307448642d9810e0f3c340868b0bfe0d5c8bc82d905de690a1abc409067e021c1e786810d16180c300862b273a0f441ab89db05de0b7405c80290216344a315c1dd0e6e1c8419e8409010e0f3c340868b0c5600fc63982dd182a0e3c1e4462b83ba1cdc390833d0812021c1e786810d160b64170803b10d10d5e1ed83d116b90cfe2048cb7010e0f3c340868b0c5631cc1ab8c0505c227441778bc334860ebc4fe85fd1962077439b8721067a0cfa4fec73710d3305449883c8881318ac0ee84090de639fc2078086881321a404381dd1cf610246d68f1690d3077439487210c7e1fec3cd462b83ba021c315840f1c9918ae208808686af274404383cf0d161cdc64283df071e32245a64087810e32bc04381b515450cfe7258c3c810f284419f8869010e18ac1ab4087975e0d5c04389fd1866304450981b1134530466398c110e521c840ee879b0f3a0524a944c738bfe180c1198214986733c401f8c32975f021c1ab8baf13fa17fc30182f1042a2864619c6810d160fdc94b8cf0975f0cfc1ab886903ba1ca439086f30f3e687c315833f06ae684404385fd186610047618e1b0c123aca315c2ef07910d5e0ee86810d16180c3008a1125b618ac1ab8baf18e6100c6ae82db016602e40cf95b72b9200a43c886f12a5257f40838c6a9abb077430395c89a2707742ea95b899e3) (q (ReplayFast.packedGroup 6 0x59b47b346339fae0b4e2419904859b00cc7b380371f763f646f78ded0c6a038c0728633059a0b4c05b86932cb61bf2319c0331ece18d407280e300b600dc7dd8fd9042e18cc31886fc8c6b00cc7b380371f763f646f78ded0c6a276cb2f81cb04223f6401b8fbb13ce18c46f780331ece18d44ed850709ea08cc37e49e79fb200dc7dd86351bde00cc7b389db1bda6474b2f49db818a008400f807b00fa4694bf684648c6b00cc7b380371f763f646f78ded059a0b04169973d2cbe1a4cb2d84270dfa121497184630c6a0834107803100ca16f4a4c497b82c60c54bc3493580b6017caf2809892630f8c1ea8c0c92371ebc3d983c68a27155c2b2873a88971d3c554874b156a144c555891b154e112c55b926115661d843f9d37f1559144e55787f30b52144a3f9c44b156e1d8c48d8aa70d921d2c3a7874d0fe62ad45548ab1156614cccc8938333d9246e39e874b0e9e1d3455a8aa91562667c556485f85064e5a3f9c44b156e1d2c3a7874d156a2aa4558925510da6642315c765151d112e22585138e9e2aa2225c75114f215243a583c7156a0eac3fc99fe86c71da448d42d98032043a0d7c4cb0bad03be2f985d48093180c3008d82808b1ca439a85a1090a578a021c0490196042406a80cf05b2010cb068d890dea2ebc6d58d910896367c20f8625008a362c60a8d8d01e205fc07784590a2657ba077c44b1b3e042421786890ade15c46d48da309f212440a48b9f2c95011606a8043019e362401d96370086035416c80cf1b122ebc6c8960d0dea36ac2258d9f0c4a1a2c39b85ff1b1a01146cc838d15660d8c6cd82c52e8a36a2022cd130086035416c80cf1b122ebc6c8960d0dea36ac2258d9f0c4a04242fe85ff3422363c3048045033206bc5cd40459b1a1ca4340868b0e6e17f42ff8d9b071e060c5598b9b033602e43f98e011861010e16c80dd0196010c736862b007601c474995a9008a25ec2058eb4808b03740218de705b2042430185fd292a388402286091dde39b45d78e3f0c563a4c065868b0e6e380c1c6817501de33c475a40ef848201c439487350bfe180416280c11cd6067cb6191870292167a022c0dd0c060b642fe9495008638847368baf1c7e06f401d807123de03bc42f8eb51262212c0228d131bcd0116022804701960d24a8a4931837a011c0ed826f2a81217e16c80dd008639b403880cb058a03040cf8eea90ab012402388f50c85010e16c80cf00861bdc6e7444b89ea27f2021c0432e565ce478141598eca0c141b84043807601c48f782d9175e1bd430185fd292a010c0658737089624d406282a91262276c4fe89e701de04242ff8dd31baa375c6f2885f037a107ca8b8ab302b221524fec5ff0c02450a4f3c0711a25276e16c86f50dee3c5a49ac60305b217f4a4a86f500e200ec8f780ef0896138427c84f5126925ee0cc82c501810566084802f0bfa17fc0de86090ffe05646b449358e6e0b645d7804301960424017868b0bfa17fc7228e271c1637b476f8f11037a24d420f86090c4a59cc5cd8d69116206643ff838f02b233b249ac17d030603041628ec088970b64038803b23de180c2fe949501de585422548c9883e1152225c2d9175e011402380cb1c4a390c70381bd02fe112c06282a9058a3af41a4885990b20472225c4f91e050b6606d80dd05b23b2472c80712c2a3972084c9db343e276c2fe86010212112c2b396c48f4b17f430195ff292a38d2290c0e313f9112e2258e2d2c0e153471a444b9c5a276c0848bdf126a17f4300844b1dce159cb0581471b46537470296dd2c3237a2225c9db02122f7c4f385210bde38b44ed810917be24d44bd8c73027e0d442fe86010ace582c0a3844b0f4a23246d084b1102720346368d5c8a4304244ed86010bfa14842588567089514864ed810917be279c08489db17be24d4716897b18e604fc1a8881311923654406804f18da23346ae8bdf0ace051c29087a49b2b31cc09f83511192013c4668d949027204c4ed4d9593b62f7c2908da09abb05ccb5b48c9805a00ac4644c738a9a38f24f3c0cb1cda583403896c092f7276c08485fd0ace3e1a409c5fd0c02582a3d2d4dd1c05042640981b51026276c3d2848b2df61524084802b01aa05cc0bc8ef51c0e3a7c09f8c152cfa371c73a803312f63c1c240822f254d25ee40987a502e6381c0bc8e9f2cfa1bd4adc410982123692409c7a510261bc478648138f4a04242ff860312f6016c0758215102525ee39087291bc625ec08488139b4a57fc0848ec913ce04fc2fe860113b61e94245844709625bec2ff860300563574af19253102638f44068df318da09bc04696ef00ce01ac71d91ef021603dc0fb9a3292f7279c08485fd0bfe31cc6da803d0082361c4c0897b12e2217c73485710c8236546cf4db58e42276c3d2848b0e52633c3cf4d9598e6279c09f85fd0c02276c3d2848b088e12c42ff802b01aa3574af19253102638f44068c6d011a5bbc0358dc7182a381a6aec0d5005604fc6898067011a31b47838e43090224324f3c7a513ce1bd472d84191dfe1e4c73949e793b61e9424585fd0c02111c25881091b4603546da8c6d13ce00ac77d8d5d1026528c7208d95121936d604696ef00d6371460a8e049b2b368c34586790bfe57ec74483312c0e0a9474c8e2304ee295a6aec7a50212368c4f388131df6) (ReplayFast.packedGroup 6 0x2d2b2cd67b0139595e6e3956893ab090411989d4ac7f488c39d462f8c5e45e2b1ec4a51482038c929850ea2bb1a8443188bd01124572b1bc7ab326143f687e90b4ac5b1dec88343b78e860eda7a9cf491e6618947a9562b8eda1e72b08c23b06bd44ce1cc83d723c6252489188030f761c2c899560d87ba5312b05c76d2e2157eec759732abef0d443d051d187e24742505c63f18bd25f6505897c917f22fc88d436f8e320dbaaf4c3bd1b994cce29a97e4941706d450541ef8d5e097c1dd97ad03de4ccc8b54b4d855e523a4ddc0d7043e26ec5a655e5842e0864031802708c9578e3d9816a9d6704ec75955338d5254caaf0c6c12a29577e8bc82daabb31a8c0f951d184064742aebcf3f04e64052ae4c6c7304157163d8988ca3e71ccc18a831304be50128e8d1d123e664b2ae0c21723ee08dc3d055a38bea1d1c17e8924ab331cd439587310e4662eaac0c6650cda664c3db5567ac7e1f3a935c49124d5558e09c811c89731d1425c517382a645caa7ec3dd32a94fe63a293f8a70f1eac9c34f259e4a53a2319c2290c65441e0a494fc86e31d8c1b843eb87d6441aa93c02d334954563b19750a9ff1eaccc754ef8e826632988c7412621537e35498daa7931cfc9e453ab8d924eaa76fda1f1dbd11862ee84609dab1cc476a53ad8f664eb2a68c6972ecd38ae34f8e2aa94b0fa4ab354a3894a647a9d9c74533114d263a49348a3eb1d049d947538ea647d2771c0e51dc5232623788c89d830c3476040bd895a02f2233c48708cd528610e96e69ba71fdc6e9548f819e5ca22a1c543319951be2a199dca8cb0334ca853a78ea24e9a19ec75106790b3601a82cca823051c0a487a0a6b71d549ad53f98fee558a9fbc7512efd4f4e3d39708a7970894b2b519bae4a466a9e4c7a727a54ede3d593f8a7571294c0d53838d4e62a29abc74131414d36364970c9b5f1d446d7534985fe634a497c743125d4cbe3d597f6a3eb47d4a26532788325f9a987c3dd2ee1000e09d8002a547124ca9352a1805e5a1271bc3d12795003619c994c800f06040b040058966001c40e808d000a003471b5297851a5cb2947c4b31ab93e9e86681891f4d48f61dc83b5151947ae207907e9df70ec477d51c5874a4c3a8e0c80322460bfca97866506d146963b89434a3431d8c9db519d8e961f4a8afd255285e27328abc1811ec942163bb97f09fbb14f47ee50618cee19f42874fe58e3a1c8c2d04fdd808200f42dc8fd98ee216827ebc189030e3d9a7dfd06108324222482d20d120a4a127ddd54130893ee6177966c9ef3491c95f82410a461a9c36484a5307e1354073842f0212483cc2e82f89e4b1b2c8bc876f0c9656bcaad91a30ea2186a78bc1490ac236440a494fe8a13142428086929e2b06740964f138ea215a489d4101828604ac098859702013c4629b94c49e031a9c6db922f0bfe17b48c295a50c9a0ae48d087028c9f193c8af407b9e5e031c061852f00f61b2cb8b45138292144ca7e48138056204a77fc17f023d39e60678e789df70eac1d78a429ddf051c9ab480f805603644074eeb88ee00bc06e813d10193b9601580cd10013b8e27a80c29dbf158c0a4848d0b861e3c3c187972db25a0ca8585432dd93b6e28294c8921714f43b8890a8c7b02fc36b83f72699118636b877708c218f48ab99d1041e486497981290b493b663be878929d9357606a8d5c9dab05242ab94fc9da70abc15690329da33e047bc82ab1f253b3e2a081689d9b1dc43a799fa9d931ccc93e923c9d8b0084012816e9d831d441dd833c9d7b10648424eb581ca53ba742c6b504c202541504e7397322d1c1f48b569cdb050c4898751329539ae0169464817b099c05e80829cbb225493492071286172c72dc6630f793926919915522d93916032928f04821e6a720c0eb22ca392271fc6a30caa538a71ed3cb24f25ea271cc4272d85162601e8e3888cf162498f802508cd38ee3a0932f2f21193635386c50a56193437c4e37805e12cc23b93469c4f6064431893f288d386e49f87bc9c0319dc3f64df78d2213626fad04d1e6e09dc8074df387a263126f7c7cd0d660f0a6f6c1550a6e279a6f4c2533385379e3a394109bcb0ffc77e4de3b24e470494c4dd58406474233ac7ab0ce9374e35286c70df527264e481ba9b9f0bfca614dcd8d4a1d2cb154dc78d8a192c8c2922f33da569414091a509da12f4b8f4dbf8ff6508a6dac3ed1b6936de36299ec9b6b094cc774dad87463c526d5c20333d1368617e8bae9b3f1d0434e932f2419366e3a08431302936563b2839930e136463b885c29b1f671c9804d8d83f648ba6c5c2e323bd36263b7864b0f31360e8fe930099e71cfc98d4cf185c6440a676c7fb0bad31ce21881d7203130c624e935497bf00d49934baf8bea33ca5cfc5372a992e6ea0a83c296770e64c8349fd8e82610a4f3d5810b8d276e22991c493571d044d3c69f167522de03480cd1b5a6542307c7450c1d1b9ebf98937284118d601f803b0d221a141704455883e013cb4288b70a92537c22a46338c125ba4c0442cd859a1a9c1668fd90d4618cc3738fdd006e3eec4ed82cd0d46468c7dc86351e4a12cc4d389df04e618247df86e91fc91b9e01b8fbb13b60b3435191a31f7218d47928fd9090a1bbc37399051f7e3f947eb82730c1226aa4edc6a9059918d616686a90066))) (q (ReplayFast.packedGroup 6 0x99e1868aad02662ad4a118a47155e2a3cc988725156e470c47e8c9102fa2534903862115525b1429a9299154a171498586730cc619ac337839104ce2984172991e8c430c340998ab5260e2a9498195791555099ec988c91240e0c3454788fd12921d940998ab512c60bec39296c5253218845528aa70e8a4c2c35886d715620ca4133434f887600a2099c30d32622a3c0998ab711fa252440189192742291c192d2d9156104ce77e97e50e5a49041868aaf02662aac2ef834e82670c347be8aa71dfa2a3c18783110e5a1c942b78133064a046c515971114c249043f48aad326e1c243578a46826704cc0ce9240864b0c348e1872d2e220c928e1c34f155d3df61868aaf0e5a3df493f834f836228aa192ca61061a2a3c3b58aad0a6e1ed4c9887390e6e1cb417d873327923f8c55885d70baa4c64896863f064a0d3ca248ab29efb5f9477e46af94c22a3c477920724ca25049d08ab10d5e3df48e1863f25625e7c55947098d3e09243d3849f0d86651c46888ef127e4b9c384938ab28f1c543839588b14362845595931861a10f621e8a8f079e0f7477e8ab6887b0f3c77e993084cf0c3c18887370e661c948fd843d0d26099cb915933a3f61362c98c3d107ae2a8ac97c327231d4cfe29b933f326d64b61d1824d0d3e674c1b4461b8e9a186ac84cc332759154e3a4855299b71fe4cba44e988a6336cc8484e8ace31dbcb385927a3f6479a2d1c7430b453b2639b8ec8a81f503c8df932c9b5b09346d658858ea26212c8fc86310d658dc15ac27b29a60ad2c8ec7e50bcd644e34f99d8a7cf4f9c90e591181ee51dac83c7f728454a4e01d9292b20b03c423e88e6b1fb1c9439c856cb1df1a0c346850eb1d71a24340850eb1b7156c2ea5131ac9a141489856bd81d2122cb5e49c3827e270ac6ac2c125f1468617f83930e864682a82c3b1270224dca8257d1b38e5f42c69d3cf28bd633609b813f0ae9631636b995291771d8c45d5871803e61c2c5dc1cd04290f961f28aa287372ccc5ab8b1907362e4ac54c17f030a3dc2c52c15313cd628e5f88b5cb143080cced588d80c2043a64fc7650ec21d8c64f587d8342069405f85e2b0370bfcc0d537da9da4df2706c14f146e63545ab414f829e3834557414f829e05545785879a426351299cc761267161c600e8316b0370bf463f55db85fa1d94c3b46cd8d9a606a11bc03f046e01921b1c2fd06c54d2617f853502a6576c9a4586b86de252492a5557ab3a555abd5c14332950ece36083b2a29b1d148a697aa83ef07240fb537da6fa05baa84c74b0fa24c2c2e948bfb24e10c445f46778cfa19dc01d80410a2931be3a2874918dd43a6a8490e892770c14126893ab0cb0fc4530585984ee61563048a54b0871dc4cac4675874219d2c11c77130b21e62795c02f005a00ac79555bdab7a615467555bdb0ca0fb41f48bfe8c6f085c8c9876f0ca256f431b582186a24beac0ec7650695482e34d920ab0371dbc324992eabef18fcafb5815845e5b72c06c025004e0c5ac00d68f2d2205ba7b9cfb3030a3dcabfbc06300be170a33ac24d0d4219d2bf9c6a12c6d527e304847b293d476e1678f2f0d250dbe89191fd02a6476c2e3867306dd5c063a8830d077a5c02bf8c3a922055fb633187090b8956ae3a495aa91f70fbc0aa88faafcf4e1c47657e58fca5c4a5f4c3f91df929565f481b514a95f5e39d856d085e0422a9ad53533995f1e3a8805f0669249602c835e87b70f6c17e87ab0a6e046c492888128810e2618a816307115f1635e9878af3303dc0b45791842208d411b879aaeff4a6456b51c3a3860842bbdc3dd0eca0e64182930fa61e5d3cbb8c9372a5953f624e94fca9830ebc12694c0aecf14a417980b720c21bfaaa4c69d2a924c0aba8c3cf24255d1635c916eae7b13cc2f1573987ae478c892945eae530cc4ac5571b891e247e212844890e306749f7486f80d605dc0ad400b81a221c4437884f13ae247c00580a8ae2f1a9436387f70df15c3619e830f04210a1e07482872dcb59ecb7248e78276239ab84c38d2a321cdc18a9404a3830e7c8e046678cd6199cc5256ef95620e8c581418b81e2062c0ae56e98bfa1d3439d56e7a6f23242b62d87d192154163de87bb0cbe1c14922544399221f6c3ee92072885538e35794e290b3087ca828823015200240058858ad7705242b196baad6f03346059464ad3b0694a5a81a2ad330fb4a38568584720cf2b3bc7651922481c3d485350b8a19ac33791e332b62522a24c76f0c9250f63a6879a992350f46484cb3890a13d4b8d4c91929e1f746599449129e1afc3ed88fd0ec63242659d449129e484c47e8cb2a893339c3dbc7b728921f2c3e3894f24261f6c3ee88fd0ebe1adc0da8a9f2ce31d2c32591852b4a5fc497d87990922052c72054499b9a1eda650c71906d51ede4a78941194259c4a2492310fb61f74382865f0f6e3242a24c94f289159c64a788fca8771dbc6db864b089e1e642d385729943253c47e894f0fba253c4a0865f194250ec3ed4ca1929e484c6594c9199424984648565f8ede192c8c289d5258d226e1df87b30d9212942919247257e090417c805d01c62904b1e92c50a1e226cb8c8379231119363269656aa8737342ea5349919e21d43a493492a8615423add7d70eb547160a991c4acaf1a943d787fb1b9a595c67340b58a52) (q (ReplayFast.packedGroup 6 0x1eccb7e5a9d82e63692d4dd40902d56a663b091f892630f7c4985a67acf6699ad4ac7b135296a5e3d79a958b7a652a07ec1a9228e03f40144f99807200cc7cc5a9381b6037483251c98bbe47220f6c1ed07896a463b28a76b51f06842c281a6b51b414c7e08345208536ce75e8db320a5579631895e4b4d71ebc1df9a6ab51714342be9a898d121a042885a87890e1192d35da6b02dd50263d99408b50b1ecc1bd8c890e75062e036818ab5071d3c3cd5a67b4ce026284bc7330e6e689a206d0cd212e103483959d3819e036c7c05083b3a641042089082b5035324b13969f2cda1294c6b5a7f885e042416a82cf098565b630085ff0d121a04cb642ed85da0bac0325a7d807a068c4a95a7ba16605d48035a79827a04dc7e25a77b496689c33d868d09a969d67a88173200d69ce75081751c116216a748219061e0cf2a71c0f7256e0c340b741eb83d6538a0e5c01f039645f2c2bcf5502e64022219c47b08651fc63f89856addb476c89b4def9bde0f1a963c7510f2e0d6c19796ed258d185ec4284250c2d50f629a89e684cf099c5494617af42185ca1e4f1b81b63c6ad38c49d1c7569bea9081a2b4db1ec43f48e618e760e04bdd4829829220a22a3c7e71cc110a62148546b4d717cca765a69af7e291c1d78ab4b4cf1ad41448692ae671294b995493a92641d26d9c40f208507760ee8db2b4cb09c451159d78d6a675c2af84d8b4c71ad41515493a05218948314baba9260eb45d54fdba0ca3f6c0688f9ca86f1d2ca1b49b586a626d2d30c2c524e543b687692eda5da10548215a5fa86e175ad2ed0b702ea40227edcfdb20c9696eb7991f0b4b3043c07c9a1e8acb1594d134fb581360a6cb3d4f6f8ea20cc43cd4f619ede06040bf8f609eeb0a3cbd14f699ed23dd40c28fb4b4af667483a52c78e761e6c19192c69ed306040bf8f68b467038c72258a9a68a0f0a833d0671fe1425620c9094a2af68ccc549156a04b3a3c8e94ed38ca60192768ced31da24094827438b87160f229bacf8d02ea3dc2194c32926e96956087968b003a0264d245a53a74e6762d28c4d90bad662683d8419209140de00e99889fb73f6c84590371f3a216609c8858813b01cc04e4df78cfe37dad0ada153495020e2548082b49f0c34ca15989b312068ac75d8eb1e7605cc7fa4bcf872e0ec41d68bceb49b66ac0b781a4b49719e434484d4b49319e434484dc869f47ec1a799cca6fb1cdc9be53dfaa620e249ef5a3f86ee0f22812c2b12049684e3d894ed34265f22d1ec40b081e41ead1dc05700a6170a42cc34710b168e60a494dc9ec700d47b15a33b1523ec2b76c48d084a5bb2b40c2112d014856208908085230a4490a5a2f9e9a22dc7ce5a2b872e0ec45ad5593836a564ad14c3ab1569689e289832b33b1688612089d8b1d705d40bc8f269da73b4c76856f394ba63aaa22c095012e5bca977c33905413b3e0398ece9963511465892eeb43f4644c0883c6b43b06ac0da899ab43719e434582a4905320a4b455a1985060a4c3495a178cf21a2c1514615829246c430a8512b4270fec0b459ff80e603dc0b759fbade6026acf6c7b12f9167762438468852f0a1414b59d982924cd2cebc6b509b5032603e80c8b3a710642079050b3a35a44b478170add71b5416d429985325baabf7c67d2fdd673601492230859670e0a296a09ec700e47b14e6187021cea708c109053a364c7288e6130b23842849c4a50a1d40868109092b34b589c2f096009f5f1194779c6011de53e86aad8fa1236d3dbe7b781851f5d667eb40850d095d3dfe06d8f7eb32705fc0c38ffca0b70dcc39d4f6d9eda11dc23f905a887300b4304847b0871424e808822921254086113822f2041663e0198f64af3f3e140c28fc0a0cf05fc7e05055af3e16824ecc03b13b13db6833847b20a93d7e7af8f6d0312061c7ac570fae1e143acc6c75106b61e7a78ec0d501ba033c78e598ba5ee143aa6bc03b01c201927bfc0cf01ba3dfa78dc0d5019e3c6a247c48f0842535aa1cc6d3250650e2876c2e3082e4bb2872d0e50bde43b2c2ac1812d553d8e0198f62ad9f09ccc2a4eb3806a3aca13ac3e704e904b6b67812cb31305140975229831e48a2ca2c79f0b8216e40974ef98d4e6512776c7af1dda17bc77c92b51e0965d60179346939b18941a389ccb2e71a0c33d995b8f221bf2cacc1531545655633c868909b120a619585128a3320a4464408d81b2200440889d7103a5aac28c808cb2a706649f7432d8ea20cb439d59518ace044281fd94d207e0894808594d844e08ac8065947af460264356967aab33163cacc5805845e6012bcfc1910b35575e160823304214f7e9ef8028aaf314d4b735449a92629e41ca8a429edb3eb40c28f6c9ebf060c0c0817f1ebd216615688589ecf06040bf8f66a6174c2c59981b5144d4c2e0d881ab1509490658c81b51445470e157834910b13df67c284e320c537d63fa892c8d5f089c115900e800b11dc00242719bea09c4aeb462186563732133cad325622992099c30d02662ad43fd830d155e04cc55a872d0e4a2ab413386af260e2a947be879d259a169c3108aab154e4c0c28c88e89efb0c340998ab506463732357c267061a2ab40998ab52846291c5548aaf0e5a1eac4b187250c422a9c24f929911de06c4515971114c2666ccb98ab08c431cb492085e12385) (ReplayFast.packedGroup 6 0x337455985350ec256c4a624ca78c2e19dc3fd8ce70e961ebc2dc839118ca174cd618ca7197206d45664cb987ae169c29a8c912886671c40389490b8a17c489186730a2e0da438082fb0f2e46ac9684ca7836a2a9a649c6b93531319635287fb230a1d2c3d783910b4e343469683d72462253c40385f1036a145c57a87010dfe1d843cb86cb25a229ac8d582fb2985185e2dc86171a9206d457146178cee1a943fd85bd0c2e284c6758d6713c6309e6998be78d9233ec37d49e38ff61d2c3b8839116024d24bfa8c6b11e60f04934891d97da240465746178cee1a943fd918519ce16e43b887af0e9616f41c8891d0ba66b0c69b8ad71a56332c9a487ab0a6a315464983051c6e22449f287450c2e34d248ecce70ff61d2c35287710722174c469891d078232544f18a0718ca309c9fe856b8e9260842b549e3a5322f9c479926913c5325635286cb282a2fee25e86fe97cf2fec9a48a7493c75f7cb318153151924768c28391123a281c6b78be7194e1aec1e88901112621ac9f49655184d247694c88f324d224744f186cb0dfe64ac2969529036a26324f1ca751c6e301248ed7df24be6562469c1b5156d19de33b85b90722234c1e383c925b224746a18add199e351c69e815326d924762dc891d13c631dcbbd8c95191b66b41eb9443338e25242e288031cb531de2dc8ccd19824984d618ab3197227ee8f2925493c716e468e85dd35861744d5c491d8d7e24749008ccd07ae44cc91887050e26506c4a4491d8b4e334469f83d7338e324497388070e221c6488c85f1298633fc28b8c1b0d4e1b2ccad86fe91a716e41c88cd31a9e35041e383c915c64b646a592ad126e455471b8c9a8cef16f42dc85bb0722169c6b883c70792175496c88d313f619dc48e81ed1aca349466e8d6124c20f5c70e8d62923b0e442d38c77210e1d04a10893d126e22b48809ac507ae66b49098cf70a9d19de1e383c925b216e41c888d313f611343a885bd0ee216ec2d38d2713c6150c3c886770a2e24746be8d671aee34446cd9420923b247468a81b5276a2b1a4fddac31a4e34244fd8d29198a1d046ca8c8c93f727ec8828949036a510c1eb8aa693f72b544fd9aa31991349e6958ccb1a722b5c29a81531cba5f6464948d387921aa41c885a711a65cdc6868d27284224dc880923107ae34b60da8aac9a4f06d457b4d0d9b02192c9b448d3878e0f2496c839111a635f45808ceb1ace35dc0a9849f0d2e38ea469c39111a624760da8af891a74a649038941036a508458541ed872214d40f68741284224f449b88ad2202153c217890906ce0f5c90988d324c23432469ccf9086234b21b3d833197907b66878ce9141e34c436492611af217dc35c876106ce35d471f86a30caa07b437e852900c90d9e29a874508621a648a6891d0a9e0d9cb1b88d29a136b0c6988cc70e8236546474cf79a12498467b84311a4d342668484311ad16b1666292611566484c86ac3dd18f9421e1c885b90ba231dc2de87710b7634a45028d0b0bba421c33e86a30d5202d42268d6b078a54a42a184310ea243543758676a10f1b245028cfb0df61bf43ca852900ca421c0f68e3ea10f342c2268d6b0862416420c908699f71e4495d952898ef33ec9bf91051b3e1d944a4944307ae31da67dc535358a363c67d85dd357343d4837879535716b1665f89fb2d896b0e95f879130e55cdeb9b98f79aca33743a08d9519495cde94c9201338e33a2462c74128420f5c46253699b02561c36298f69b034a648a999c70ec22aca33bc5dd0d9265cc37e97312e6e19f433b83c50176142cb91857c9a2b14d46c08d150e8a1274218869926d161ce353987283db07ac0f65ac187a664524f1c77107221b242ee9ac113c61bec3548677078a01943a8835b0f356b0605a867d2575278e4f18a212a5153fe956869729fe24fad5fc35b00c959563659976a7fb1fec35286552a5214b404b965514e1185e71f890927fa185ad5ec03d034548068ff92010f754ff63cb92c727f96aee3a293e4b5731064848558187ba59da462d58111896ade4a49442b56b367c5af8b670d2e53bad59cb6b1bc62e72d52c6a732ef64ac37f98298a5a54a2982d30528412fbe53f8aa915be2fbc53352958d2e29524f1c6550cba18fca949295103e278ab2ac4df0d0e59541504cbbb05232ea651d97719c12d260ee8b48942b328c37a85fd0bfe1c84d529aa90082184c50a5ab187c26abe1e98ab6af9b5f3426d5a33807668ca7d2cfa51fc652e480459d7894a675a82dc91b20b60f1ad56c2c924e55f3625397cc85770aec1638692b5571ebc3b885bd0e9653b4722801702dd6aa63b885bd1c816a9e7f081851f456a9639487210a9a1e6a3e4c7c90ba91a3633d868d09b14e3e2ef938eb547054cabc5aa1883e11bc22c579188ee549a7b9c1cd2f213d9e7b38f72a87b0554a1e5793abc65e4ad4fc7c70bb13bfe0788efeb10b1ab4bde51f38e6e47ca002c0d90009425e3929096927747dcc4243e787ce24eabb3c08102dd02d636480b4ace31a94b38573f8d965d9a792c03f1e493bbe07c8eee9dff04dc77f4ee580663b92a35c3a928d54db61cc936cade75bccd444ed5843a5cfa32cc72b1da907ae32c81ea8a8712ac2a1535b8e664d6a3f1c3810fc5274606789d09c831244720481381aa204acfec74333f966d61ec99b4adfb)))) (q (q (ReplayFast.packedGroup 6 0x455c5cb8b89356a2df2058c1f903da16f42dc87710d8e1fe45e69713125a15ec2c280b10e961a946e99a6d0dfe1974949844d0ff21b1c35286ff1ba61974949842d1ed22e22216c7f91ed21fe436396a913362e4c67b93f916c902c60f697130b0a15ec3b887f9179a4c2436396a9125a07e42de85b9072202c437d86ff0f161974d369293085a11367b48b7c885b18fc2168d6113fe359440f95290a5a341a216cf69172e266cc149ab483f307b43d88771085a07e43fa874b179a4fac1b991aa83f310b40f687b10b721dc41c886c70ff22f34b89892d2d524c24954837306ee15ec2c2969329c21bec380992b0d524c342e89923089a455c02d81f911d22e0c5908b1516f61c245b748e991d22e2c58b8b3118e62d8a474dab535662dda2b5d1fd1006345a216c1ed0b7a16e421687f50ad61b1c49681b119ce265c67b85d28ad707b4216874b32de1fd43d885bd0b721dc42d386c7179a4fac49686a51ba65aa4d4a857b2356398431f82fb0ad623a40d88b7113322e2c67b991716c523a63fa86c70d4a1bfc28b8bcd079e0e44a1e88e90a6a4a64980899519ee2d7a2b5cdd30cba1fd436386a50dfe4a4cb5485a733e633dc226856b16aa32ec7b0456b83622d3a216c1ed0f6216f42dc87710b4e15ac21686c70ff22f34b8980b10af6161437d86ff0f16197428b92931cc225147b48b7b132e23e4a94852d16c125167b48b82885b15ac0f687b10b7a1dc41c885a70d8e1fe45e6971326120f3c2bd80b10dfe251428b930481635c4c2c08db70af61b1c3fc96a90ee22f343d885bd0b7219f433f86a70d5211341e2842d0ea246ac1ff832306220c3c96d879b0b6a00a4a9480b105b525164a296a90df61bfc31f94e105f6251c6948a051ad654a4c8b852d1a15251e29a943d13ce26845bb8b9d2a52378c2968d9c928b5aa42d399f3354a328a2b5d95703db15ac2dc81ed0e271c4c5be81ab15b91c4e0da81b11461153e2dc854f16f606c469e454f8b72153c6a387131a324984d618d4513f633f2389cd47072248022a7c391036216e45c1920116de4984d618b8113f62d820f6c5b90ad607b450c854f19ce0ef42e98713172206c4462c1b514691c4ed6185e90d4a1fec8c285a70e2623144a281ab159d25161f18535298a1d840d58afc918b14d45b98b3325ce1d24ae74713b58606c43fd9073082206d46489921145d153e2b58a190a9e1b9c6b28b8907c61c4c49b91012726484c69292611ac51c4e1c894208dcf0e440d88b8f284224dc88099951689153e2b58a19072217342a783e30dce1c4c882910b129219ac88e47139a624984d618d791a1e1ae43b093308dcf0e442b58a190b9a153c1f1849f221614d467f8cac8a9f14d42d38b97128a2dcc3a09421358624f45b288ad0a9e10bc2188909172517360d885b90dce4984d6185cd26fe367c3b08b688b9b2e846498b6a83db15ac2de85b9072217340f687130d4a1fec8c288c5199e34f45be8b791a89231635287fb0b4e314c0d8899717ce2dba389c5b90e26333c69e976316f91c4e2dc8713199a2dec69f894715b51c4e2dc87132ec633449008c768e272d4c6468b8283db17342b585bd072207b435287fb118a1c4c5c8cb8903562bc2389d1850a6a2e441f18713298a2e940aa92fd184f49e42e34ba5b3e62f9c66347138e261d84a1e8ab2972346145ab899b172a0f5c3b094c517ce2dca5bcc6b9267123162b585cd03da16f44628c6503622dc63fd86a513322f9c5b848c5836217342dc856b03da31946738391118a174a5a7cb4f25922d62462c7fb0e961ebcd618cb916a107b646298f70f5216f42dd83910b4e2de468481ec96f3127c4a283e3221633a4bf192fc928b48045cb48c58b720e445bc88c503622e3c5b88b55284249841eb8937128a2e32462c1b10d7e2e3c4628b5496f30e445bc81b10a6a2e446468d9f169d2e465ad8d8f16d52de6d6186e78bd21754d5c45cd8ad616e42e69a0b1a9117362b585bd0b721b9c35287fb0b9a682c5098c268b9b339c0b587fb072213842f49a0b19d62e646b383d502aa14d424f85cd1ffa093420285d3192a2fb2373c56b0722346c5bc8d7d19d62e643738d6696f32e445d281b116f26b0c9da8b6c974b06c45d24d1b8722346c6be8ceb1732359ca7783d50cca4d5a68dcd1b172306c45c84d1ba532481c4a081b128422e9268bc7bd2fda1eea68ac74318ad34360da8ada99ff1d94b064cfb836a2a7a662c3e12425330617e93868ad715ac653c7b30b721dc4883467783520ddc0d146178f521d849a792548ad719dc35287fb230a339c2dc86170ad6329c6678d3d1a8a0f5c6608d193586174a660c76131c225248fe993515b9329e35287fb230a339c2dc83910b4e314c2e99ac31a2e346c660986b1591314e35287fb230a0e4462983d7338e48c44a788070be206d428b8adb15be1bfc97387610d961c64a618a6698a706d4554456b8c2e19dc35287fb230a339c2dc87710e9616f41c88ca70ad6174cd6189e9159e34bc6928cc719ee054c9a486b90a6a0f5c36597d518a6304c43383c117aa4fa4647456b8d4a1fec8c28ce70ee20e442e98cc507ae332c4ff8d6319ee1b2c6118cfb07824ff42b58c6299f70e445f282e51bd2329267bc7fb0d4a65da665c5352532531447987130ec249a41b5815315f9331635287fb230a) (q (ReplayFast.packedGroup 6 0x1a4a474cfe320123d5409b80f11aba4acc08f48d3a1c243dc312903c918b5fbc15082613399207e993921530151f767d581851ed51e2e24a84910df906260c48187030a3e4a0c4cfd303123d923adc75b030e05fc7fd475b9f62060c7e946e78d9214522e6c0db01aa3cd22bdc4912e39143624a84910e011136084847b08de3b8200dc57b0036143400b8051089a17cc04c85b90b765bec34486790f8e174c26c86030bfa01540f987710d0219e42e687970df616ec2dc96fb14291736390879b0dea153a286c50d0af7339c226450d889a16ec2dc801b2df61a0434486790e4216f43b887c70ba6143467b444d91e2113400d8109005e16ec2dc96fb0bfa15ec3c887951e0e39d4117813d00861734d088e25341a2824a4f45cdab72006a2bdc8f11e1a006a1cdc109005e010c6f580350735153e34086790df61e5cadb450d94823912226c50d0b72175400d92c10086042401785bb2df61a242fe867907223c343c887950ff23c1c73a822f027a1134d0886f71c4a683426a949f13be28046cf89f28a1b16e42ea801b0bfe3c343c887951e0e39d4286803d007e01046f58e43139a3b72286c5b90036175478687951cea1e4478385ff0c0616f42dd850d18660864721854f0b0a16046f58edd068e189467d454f803616e42ea8f028a1b0f4cadc444d8036021c1c8854f0b9a1b9a1cdc13901e24c920b8d70b0a1d006e653801a8163442c882866b12921f7200dc01b016216e43b8839102e215ec2c2875b089a1ebc3a587fb0d4a1cec0b582fb0a1a2f341e7839b33e6266c3c589fe87371dc43fd8bcd079e02c42de85bb0e9668cc00d81ed19b63914d5482f32e2e4d1431f8f69073514363b8857b0e760bec2c085850b7217a42868a1333e6266c4ff83d70f1750f44f8450d8d9216f43b885bb346607b430d878b1c8a6aa417986f9080618fc7af850c8f171d4436485bd0ee216ec2f69aa934665c3c39d475b82e216046db801b0b7217742ef844d0f1667cc4ff89e913e20e443ad881e8f1711343fd874b02e2177c05885bd0ee216ec0f6878a903f33ac6b389e31a65113605885bd0b7216ec1e9801902210dbe93496fe82e3006c05885bd0b721dc42dd83912e2611340b5817103da0f241e1874b0ff61a94d4b931d34660dbc7b392c516ae2df45b98b8917321d6e1eb8cca889b1dc4b8980b10b7a16ec3ad83c90f5e1d2c3fd86a53466113436582f105e65f24d5e80648eb70bd417b81ed13b25a44b47803d02de068a286d5bd073505c601e803b002e00644cd81711ecd0fae01d80410a190f1618a83792809006e653801a86df16f43b889d50d8a421493595a4862f1b1c91041f98fea4aa200dc0b105c616f42dc87710b760e442d381f90f621b1c3fc8bcd2e2647249849a610b0a0dbc3a586a52f76006cc8382ef03da67cc18b899713de27941f589b2862f3da44c889952b56266200dc7b12e261d2c8d587f90d8e47243b885bd0b760f1417882f32d22019400d8621062d0f163fc98a917990dbe0fc87710ff22f3405886c723920dbc17783fe86df07e43b887f9179a02c42de97130b0a1b1c8e4930934c20f3c3d885b90b760e441e2875123560ffc17d82f105e60194ce899f306de27d44cb8ba313dd0dbe7b489a11356263a0fcc0b10b7a1dc42dd81f90e961fecd19875b06de0bd417782f703da1014b47803d2f263d7c0da895286df1d6c05881f90b7a1dc42dd874b0ff668cc2dc839102d6207c1e19a9711a60f5c7b488c5288623a44a4836f14612316d198f69118923a61eb85bd0ee216ec3a59a330f5e6a8cce3862112a64a648d59aa9351628ba469c5bd0ee216ecd1999f31c8a0bcc2028f5f036a28aa40fc1f919ce1d6c0b580b10b7a1dc42dd874b0ff668cc2dc85d3352e207c5f888d33552148c4d185e91ecd234e80585810bd21b24849481fb46667cc5ae8e451ebe0bcc202475b8b7616f4058881f03da07e43fd87af19ce1a946e382ef07820a043ad85b90722174cb8c81b512d225cc6c08bee903f02c40fc85bd0ee216ec3a587fb34661a943d783c3089a1b2c17882f32f92019401e81a30c4246aa3adc1f90ff61d2c05885bd0b721dc42dd83910eb60f040f6898d138a67cc4fb9349140d1d6e0fc87fb0b721dc43a580b10b7a16ec3ad89f70f173914179844c8eb702c40fc88d319ce1fec2de85b90b760e443c582f105e601944d88a07049a6aac2e9898d319249440a983cf0eb627b23c5c1f9089b02c467385bd0ee216ec3a587fb34661a943d785b908026a3cca794ed2f925d9c1e185d30dba1b8c26c92c725f507e605885bd0b7216ec1c881f9089a207c0f6878b10db0bc41798064903f67cc4f78c8d13e91e2e3c5881f191a2f64c898c16903f33345e28c0712320f8443694428f172f746688c1b0d82631c64c444d8b7616f405881f907220f2417a82ef05ee07b4b6f99f31b6e0f5c2269421191a24dc4db8a0322023312226ca052d8a36044f0925113d510b69308ab283f302c42de85b90b7607e44fb83d383da0f220fcc0b10b7a16ec0fc83c905de4b640f68a1b33e626f45038a21131a1d141e98253238907e61e282ef03da67cc4de8a21138a0f4c49741ed85ea4a6a058c5b90ee20e440f687b103f202c436387f9179a5c4c49696a926124aa41b983770af616148d594e10e961c04c95930d0ba2) (ReplayFast.packedGroup 6 0xe54b0e4cb9838e683a222c48b0889112622498852721329e364864b3315328e33e86850df9326629186c92d4e575264ac417082a4102649c4cb1dda546a0c1c18333263eca63dc78d2d9931de33f86870df931cecef904d0816414a632d0b9082e41ca0c1c18302fe3f5262cc18b2b2a59d2629c3452ac5310e86681871fcd305e91193bf0051302e7ca81851fa92e76b468b9c980f2bfc5808ae715e2661456e4bef82b235f25f3cbe707720e945e54be797d60e846744bdd9862343a0accd651aae33a4656815302b12f6602d81f4979f08bca7d4bc781d22f1ca5b4bc9827a04dc7e14ba5974a3e7a5e3d39729e92f16293852923512e962f78f9c8e3f1c7c393879e97431cac2b64b9d85a61b9a5c8c1791ea92e2e3b18765152d2dee585923d14b52de63c287790e752dc607494da96d711d486b4b6980563d4c4be4b5f993e1f6a4fdc7410e7e1d0c62c49edb27a5502136c6a70d924e0c9d5967b1f7626fa0e7d9a104da073c19e47d38d3e4a52220c6932cf66682192d0c50bde43020b6c32502da1c8433c87d3088261ec74f4441864a05b439086790fa63a7cc4889fb1e050c960b687210e6a1cdc39787292fae1a2c2fe86031d3e1104192838d27ee32245af444182da3a7c786832513f627b2192c16d1e1a3a7c084842f064a3be42f189ec864b05b439086790fa63a7c19285ff010e356c39a87370e5e1ca4beb84410816338465f987f19a12d8e3b1876519392d865e58be517c20f5cc1793f496bf06c498583a7248105b66e6816c96bb277cc344b4f8d3e53025a2c3d712722524891880332592b6e1ae9abe94432f3cd344a1b86ba0d6c5034a15affa0cf2504d5290f31281e296852b00c9281603094ce940708e49fd4a01ae62192c8bc49f58452527a4f7c5ef1e99097612e802893d7438c2f790ea926b148cb8c983f0d0e0a0cbbe478983c660b20b6c16d13de27ac4fa8a012166178c36485e7216e1ecc49a8165032e426ca989a3d0f121df4c97963f2f5d24d6c01893514a62bfc5788b01157e67ac5364a01a16627ee2f389f70bc527d64f5987b02da27ac4f789f50bc643ac87a813f0816105c864906f330e05f42f186a904de1ecc2058417219241bc1fb86e105ee4be4cf08fa31ea257cc0bc96b715e22c04af08ae693eb05b412f89ef0f6627144fa89f70bcd27d625686a90f66097cb8497990d521ecc12f970922d612b425591f327525e340b1819329d248640f190f5082e105483790910dee1bcc3be831d333d27ae4f7816d0f6627ac856813f0bde429c85b90b30dee1bc436f86eb0bce178c27c89f7209242d44fa817d09c23e3411684811e765aac4eb8ee493eb03a4b2c49358f6663acc0b99e1349e24d4ca186e500b20d7cbfe49eb82da27bc4fa89eb0bc613842f381b7036a06e420b8415081627ec37b973d09f2413c7c0906b20be06740cb8fbd2c6a3fba4fdc9f709c20d84a4d97a30de643944fd85ef08fe3d3c862819d033e065c1fb8fdf1f3e54648028a6105be46d4b6e81fd207127ee37689f70d921ecc860908b033e065c1fb87890efa08fc7e795192e12084402e869106fe48bccc549f78f66097c35491f32e12065c9d449f593da43d24f7c16d13ea27bc85984b10f6627bc8758417082a41bc84886f70efa438c70c8549066d27d67bc85e321e927ce8ff958e93df1a9c3d985e30d925c64c1f920f04d64eacaa089bf0c9661ca4f6d0eb0bde105c87186f720dd23ae24f88eb31c12786bd6819727390b2e9819207192105b64f082cb02da06d455a42cb82da27842208ea1215a42cc2f785e70bc642dc85384e109de13e437b86f12e7a23e47c685232092674c85a90a31b6e08b44f682cb1ad927b64f68fcd0ae2000c6af94b929fa34124f6c19d0822426a220d7c313da66a429b8763072e5efc59d83d7298a3244b738ad5240e0d9435492d912424c0c581866b158a61dcc1f8ef90e8a0254570843b0882042c086802903da4e524f6c39715d927860b689e1064a3a8485690b70bde42cc85385e32e7a1bc437b84ef1b6e412447c8ab30597104420c90fd213641ec16591f6864b27841d783ab064a33546718bc9188a1d8c96c8cdf0e7e1a5c86a9402864b2784cd483ab075e0c946218bc725b233649d089372202665463d4325875606d4ac7873f14f20c94d3449eba1de102c2f790cb21ce43d4b9e85e70bc6437c0cb819d033e13847f185711f4927861cc90b7215a17bc85390b30dee179c2f1973d09f2412427090a31f1a104484d8197033a3fd4b1a8fcc82db6244856813f13c2355c6748d651afa1d8c29b83d7298a42cc84d816d27ea179c0cf81551f1a033c60594a693c362444f08cd719d633743b1853727124e049bf873f126e333c67294472a7e32f24f0d89113c235646b385371602054c72e89e59c6e32ba4f0d77b13c232924f1d53f15f527861eb977b2242054c84d90b32242179c0ce819f1f9a59447c649df87320e5c57f49d587620e6455749cd81ca648a47cc6df11f12716354921a937b19f434286fe8873042421c92a11c3d26de37d92bb046d05c6364852302e24afa4d9c5d7134659b496249b19c1226ae0b98da6934717542eb855f3071268604a834e933353d437f49978aca520a4cacd1101122fb24a3c6ad03e1251626d86df0d2524be997991e80f7039403d48f98dd6))) (q (q (ReplayFast.packedGroup 6 0x34e4838833121290dc69228c6282070b340a68103160225e45738371155e1ecc64485e315e20fac56e998515fe3734673837d2e32174a1f5caf10b8216fc64f83ea86e3040c1b8464d829a502a1b8cb0115ce05341eb8af106e20c1454d4103820668e217ad161195d040e0a682cd0b8216fc3a782f51ab2178c6b385370c9a1fec67393070aaa157c68885c7121223bc479810310c649a45f698192fb630bc64f8cea8c9b0bd46ac8d670a6e05346be85c7240e2504326948917d9193616682f51ab2359c29b814d0b8e481c4a08d7d0bc6284c2df85c1032e19340f692ad358635dc2eb8e3f22fe207a1d9c9952f063cea17ac74f0b7e1704166814d0f5226cc3fd8ce7260e15542af85e312121b24b38810305ea555464f89291aa2340c5f08c1f1aa6317424e83b2993f477c31e803f10d924a63b189c11252481c4a7988324aa30aa4e0cd0717ca308cc41948b30310bd65b082f519ba335c5598c7f0d720f74a8a42f5993e0f5c9c293ae82071fecbac92d302060bd4c0049b3936661ec326c2cd0c9a61224d9c2cd0bc616fc2e08197029a26cc4e08ccb2e5a60fc69b8d2d1aa227e46818be110da67ac60f4d37941e2fac687886d011230b41f08f409a5b1d8c69a89ff10da34b269ac763248a63b432f8937277934b6611947d17c928768df89189383175c4d1972d358526ce16685e30b7e17040ca8197029a4a244d98a1d13c234b44e081ed0ec627e24e0cd2d03da283c4ff93f1138134b6d6185d71997207c3ca9a00943b337466b98ad181126cec498d571aca472c616492f8dae0bb4a0b464d93c2613a26fd2ad1ac11036bec8bfe859b5c4c16642f78f2a207a166c40d059a2c044bc8ae715e21d8c29b84df05ee456cbfb8add330a2bfc67385d30c9a0be4c9c986d155e2b3c1eb94c48c9b37341c887fb0f5e0bbcbac85f3050229b43268aaf2e320f846658ace85ef2c043b189790b8216fc49782f710da1fec5298a6d2cae4c1cc4182490d822bf455f894d0bee5fca497cb010ec625e4171817d15fe0bdc4368a5330f629b434f988304921b04383c3e1129a5634383892e89bf0b345808ae70ec62bc420685a71366456cbfb8add330a2bfc3fd8ce709be174c17c986d0d962b3cb388d35267d26ce0a682cd15ce2bc45808979081a17042df886d07d762b453642cd881a0b341f59a3b22b65fdc4d987fb0d4a287417c86cb229605142e1926b2b7d2876a11948293670b343fd8d2e89bf339c2e98dcd329e1a943fd87af05de5d642f9828105163b14b8c8e3f2f4226cc24884df2b7d26ce8ad85c3028a13ea1f5c2cd07a7158467342f785ea07b44ec9abc859b103416682f722b61754d3a9a7b051e052467a42f7859a10342e085bf05ee0f4c1f59857118b039c2b2952903da491cbd14565a4a258221f5c5d71a9626ca1e9c6c90b7e17043bd86f732da0fac0f689b32f0a5eccc7583d30f66159217bc5bf0b820b342068d3f1a5a1584d3a42cdb47210342e085bf1a82356c4d18f5129ce4adc015817901aa434c69b99c305ee59f419c82cd34f2231480f89f521e50bde17a82f7143a07b26add72d01ce536c6a5d25103d935062df85c1081a34fcc3d8d37347e451cce1886d325134fe17781ed141e27e450989ff07621d8cba992449a73175cc2b8f7534b934beb4a90f48a9f47ac84e440d881a153c2868c658292170a2a7c7fb0baa1e54bfb915b2b725b84cb9962c89f71004c31440d8b821d3c2068c650f5e1fec352930725a2153c3c1879734de1c0437d84fb1399319669785ed25a2153c3c1856518c934be2d387950f2234bc5808ae715fe2bc484187630a6e0f3c3ed894b23ca236455f857330e6113c5678db71a6b114c57e4d2f881a34bc2b09a7a9a5f1dec2b08f031e0a15925ecce5f083239da5b8d2ad15f51b9e35c8afc881b10343fd93070dce1e5c9684a1db0020ddc8a346e78d4a37343fd87010df61b2436589cd0dce670c20081a88dcf670c33b41038d4a339c6e687fb0f5e51342f994230206543c373877f0cba5f240fa8a1c8dcf1c04c6e9a09138a0a845ec9922881b34bc373840d30f642e2206c6e71a5e1032462c77f1a691b9e69786a9118a43b43cb9a09054601cc35491850b7e170438098dd341256bc5b8852d0a465c9c14f92b703d21b9a462cd2f0d524614a7392b701ee0ce41dd950f1d8a05bccb5801700e62312081c5ed2e56040c380977d0d025382697c77b1a5e61ec69a8d37ad2a42ca69ac74f347e0f248a387b31912689a697c77b0e9e34bc69a87b32ed618549488c889a6b3b1495b80f702de005c03995329a5f1aa43bd87950e9e34bc1e380f7067205bc03f8073054134be1bb9147350a155440f440d8e9e0f242ab8377228e6a143c1840c97232e4485b4d2dacda40dcaa04d058e9e17042f6922f0ede3dcca7846e780ca5b7c3738d049a57158485b4d2984d20c4c0e84d27937a1e446514d1d860a500242cc0d110b10abe15782b1204d19f633e86850df1346e3aa87ce9a17359c0a98cea9a1327fc50989b9229e274a269c4d31f6a0282269c4d334cd341650689f91396284c4f491d1137133eed4197f699bf114c99f4c95992a41f420c904a99b30604a6948498d4a2122377c2910dde0aec17c4cd5821210bccaa4ccdb42e0cb414e4cc58e421cdc39a97d6997f04242179a489977) (ReplayFast.packedGroup 6 0x15943fd8dcd19ce1a9438395552cbe09b2383c2cd03d62c045738763048a15948ad87070d4a339c6e687fb2fee1d2c3d783c30c42178c2e992b9248e1294d6185230efe329c3c5c0bf05f11c1e6e683910d4a339c3fd87af0be65d64a118aaf150a373c53686cb05de5d943c588c72ef915960f5824516022b9c3b18103059a169c3fd93070bc62bc455f86c90a6e1274b3885c515fa23b490386b911b2253c924988323c6046453683cf30f9134e2e78af118622afa122c1eb180e07ac57f8b0115ce1d8c166817d0b8216fc1228a530d3e134c2f18af1193e29b4360824930f6620c172870689a70b340f585c1048a2bfc52985bf15ce25e45808aaf295e178c57899c732264c0c5368abf10da6b0a1e9d58f15e109160f58aff16020b341228aaf13c22a14c248743153651e4cca42458b7e17040f5897903da2c045738763059a169c2f18af11a961b2429b8abf260623b490388d9129e15ccb4c844f14da36dc05f94172ea22bf20f5c1eb19ce09142b283d32fee456c0f587af010e0b343fd8dcd0bc6174c3649ac3094a148cb8c84d32ce20be4c6292531bed15961e98d4103d50f4e12281eb0e96040c2e083d317da339c3d78d590b9e359c6888537260223bc479886324d26064617856507ee332a2b2cceb1a165f6a1e9c24503d635640818561285a359c68583d30a6e309a1e9cd6713ca33aa0f5c2451ab20b342d38d7d03d635243a0853307a62fb41dc989d26590f4e6a48d7d07a633ac4f0948287a70e9465783d122c10a061a982fd07b25d1a0f5c2451afa356416681eb12522fb41dc82812d7624246bb873f0bc6359cc1f891c850309144948bed03d6021c6ac8103059a178c2b286c90f660a04353979735850a0614083d2925309146be82cd132e278463598490e8624a46ac4997848a35f46ac82cd19d60e94b5d89091aee1cfc494c5e31ace352c48ed3f31a2115966be8d670a6e1592462d00302e63d320f5c2cd0abe07ac2eb98390bc507ae1228d7d03d62fb41dc855f059a59b448488c519d61ecc2eb86a70bc61b24d6180e71aa523166bb92ad126e455448e45659ace33ac6859379339507ae12281eb195e0b344f08c6b1ab21dac2af8d7d121235dc2fa869727a60fae29b8d6683d709146be82cd07d6175c67583a50b7e17046ac8a130bc6342c6b399d70a6e14942e38065240e07ac28fc941255a35da1f5c2451afa16fc2e08d590bae33ac1d28a13012e342c6b380650a6e07ac2e38d77240e2504956426d8ba61a94c9c889b0bc509161228ce704da1fecaaa959c848b09b43d98103048a0fac8ad97f70baa147c0a496e10b8604444bd98eb05f235342868f39083234e228fc10304da09141f585d52fee456cd1d82cd014202643539939003e084491789bf2756178a1f5c24504da1ecc166856107d61a9c2f186c9358660fc9d5954114ba59ea1f5c561048a09b408182cd0502615c1e9d66d296e0284bd1809f0bc64aec380802112524182140c74f0b7e1e443bd82810aae2fbc19fc7b334a50a06b3694b701425e8c04f85e300b6477c6938021003e5a04c7f424584da0b344f09483059a09b44f086a90f6617042df874f048a178c3648d4b0bae0a04acf99d9232e1dfccf74281a5a61b242b288c52a526342122c5bf0b8209b408182cd0f2a1e443bd85e31a96175c12289f70aca63aa122c5d713c21ecc122959f132d0916364825f13c21aa43d98565052a0a3c8f99731302213bc29488f900ca0cfc122426d82060b342f186c904da1ebc3fd8ce70d4a59c495c8d5b05020f4c2e985c33586129429181452f6a6314c3e8a5d05750f4e1e9826c8503339c6e687af0be60fac2e99ac305025c621f5c7fb0d4a4ae46e6839119ce17042e783eb05de34240f643eba5a64ae4364977d0df626dc2bd952931be3422136c2cd0bc6040c95a83eb137a520c3a8851f0bda2f9cc1f8523342a09b25f3c10322b602841e498ea937b0fac16685e3256a040c2e0874f0a3e26f4d619251307e129492380e7249d26f608182cd0bc64ad41f5874f0a3e0f24c7594b72f4659b404f89bd31fe1c0401089298c9665aa28fcbe709c21e543c8877b07925aec77c98eb1d42427c74f907b216a52dcbd1966d005e18549ba9a93027a653423d90a70066147a1f5c2cd0bc64ad408186a907d624a495c8c6492531aa43bd87871252129469f4929a2b624a469b98ea92531aa436481490b861e2c7ba811113622fbc8d843eb859a178c0818d4b1252613c1f58d4b8b7e17046a59ac29253040c16685e3256a17043bd8d6b0f2216fc35486c9125263ac2b281ed2e6214a4a5f991900c924a608182cd0bc64ad42e0877b1ad61e443ca85bf06560ce449489b10a262fbed4e8e0692530e4496c85e30d92159414797310a5213cc032809b1b6e091400f821912520f3c5f784df16bd35aec3083c72d76043c77c801d01f258a475085129ad31b2c6afc2ef2ef9356e3b187611aa9354e26580992de659ea6a0c5f30f5e520cb1694229a7f5fdc8ad96bb2dc2135269cc7912fee5864b5d8149022258b47b695831bf2364caff8e592dba376269bc09b02925f2a696cd033032307a665d787186661f43969520938335443b189c099130efca4049b399ae32f49818cdc925f302461193f5183d137e4a4880b1006137a494c0bf125d0fae69583c70bae)) (q (ReplayFast.packedGroup 6 0x54c431a91fa86e3108c26a83711aae31a46168763175a619a1b8d84906e12776211815909aa0f34c2481030bae2d841fb957b1e7602244ee816c96c3108c26a984916c2355c61686c113c92d86c248b60975b0d4c65644238846056412f98490f521ecc5d683711aae31a46168d650ec6620c36083e10a6e25249aa94c5093234c44e285fd195a568c6ba4bad8d52097c3d98c3312f60fdc36582ef2eca63c496d91fb038a0a844cc94f52a36328c405c793103d0dc61b88d51183e202ca1243718ec6297449b87bd27b2197c1b8442382b261242118b611aae30b46b287630d820d9a5b0cb61175a24da211c6a904be1ecc61983f705de5d94bc6928931e201f4b4f8423054224248db4bada20248cc52e8d511a06307c936988296c3511c9ec8c4e83e3110c0f84a5d8ec644043eb86c1184614dc9c049fd93fa24dca438c2d315a35924fec763220263b4a5887d689ab2fac5f28be109aa2eb24f2c7630fae0d9c4a48d651006521a4e9c6cb25b63b220f8c75903e126f60699113294d265e4a5894930ea4e1a43ec4a532111e2e6c597b68a672f946118d613106522c13c44d58e86563a1f5c3dd19490d9e9228bdc82b3040c0ac84d507d633ac66b8ccf0ec614cc3a586a50ff63624559836719ba21f463f95cb19fe331c3648523248e129495f863f0cba317cb1e878a90fb33743a587fb1b122acc2fb8dcd0722333ca118c4718fe606c1a9947e86cf33ac667874b0ff6362455986b91b9a1a9429987630f5232f443e8c4728462f2c63f95cb011226cc60486cb311e0d9c31f865519ca4a1447f9101132d0d9e36589d30df264043d0832f15b638fc95c848b090a0d9c66384531e8926cec0c9a0727d121f66c48ab30bee1d2463f981b278a51aa1f5c4d507d63564a4e8d0b1ace0e5c657830507a2279a1f5c4d502b2040c3a587fb1b9a36241c88d5b07ae0fac69d8d511aaa63040a986b92faa25248f143eb87ae1d2c3fd8d891ab637341c893f51a7a358cc6085f707d6508c5f28ca51d021d146b08e3f0caa65921f5d8c107ae1eb463183eb10f913560ac995f09aa26cc903894f132f33accca8c7e925f62dcad7487d994a3274ae58c3b02a662c4a7244d5872e05643aa87fb260e056408187fb1b1221f46ac8caf1a22342c6b383d109a921f60ac87fb16c6572c43e942316c2093449786b91aaa4fd46b1492faeae265a43ec1592b9637343fd86a50f5e0f0c43e85f30d9656bc177825b2eca196c37f91270a5e6784c748f252fdd21f66ad892f1b9e21f248ecdef2e0521f662e97d118c50fae182874928d6458c43a436babee5d1a17ac729198905660ac8ceb19ae33a417a8ccf330a337217ad84f02b233ac67482f52b960dac67292d91c7e2424a9f8bcb03a610bc65e869f0f7a457449f436b99ae33ac9568937220224e217ac15918fe33ac66b876319d2311cae5874305ea339471f953f03a632f4a5d887d335d0bd69568e1d127a2acc44197b1245d056617a81591af90bd61d2891d1ab20fac1e7836b05ea35221b5c3eb079e24741d28caf060a26f449b91551a160daa1f5c91d1ab232bc1f589fd1a910fae48e8caf074a26f449f893722aa497c61786cb07d61a8c71f89092a7e074c2178d1122ba2fb417792d9078e5e3a1f5ccaf137a24f46ac876b060a1eb46bb85f50e7e0fac49349bda55a35dca9f94471a2126dea9f8d76923b26dc48e8d5b079e0e944de8c270e165d3cc4d99ce937b0f3c1d289e4936f24741e783a5020626dc5b1922f0c961dbc0fd89bd0ea22f9c3cf49bd925229724dbc91d02062d8c1e783a50e9e2fe248ec3a502062d8c4de8c071852572c6138741123a325c6a292d90d7226da614c75116c60e94917864b0ede07ec3cf95cb17cf0d445f38c9d192e66146524c07ab96301c4de8b63074a309c39f8c2925b254fc1e485d7213530a66b98d611016484a613d98119561ae470e985b19524b645de4c07937a040cae5875116c60e945fcd22f0c961dbc0fd879f06a22f9c64e8ca502a634d25f3c305321e60724dec9bd16c60e94ae589e593ca2976cc0984d26ed26f61d289bd125266045f349bd937a040c52e4be7993a468461d4a5da45e192c3b7874f041a4d743cf49f79a3e48046a849e58e86319c35c9132937b0e945b195bd137a0e944f289f717fe30accc086b90e7e631c61492d9175127de1d28db52986625434e869722720c14643953f1951279691794e91c7e27946da94c30d2e52aa4f2cbff29a230a24dec9bd05fe0c1461d49bda9864ddc3a18bf882b332b41f48158936f631c5ed4997994a631c5f249298e82345248ec7410e7e350a383c76f0e9a554226ac5371c79130e0508099178e546c26186a700ee135227fc4ff21f515963608a6c881b068427c81a4859b0994c6c426d897a23e2081c5a7059a040c3b685e1081a1fd4b888efd1b9a15941fd83910e0e17841368f9b1aa2335c64e849f02a64f3c71b426d83d609b2206c2cd020617842d38efd079e0fec1fe8565081a1c1e5738acf15362abc536888715f91036c27840c8acb3bf41fe87f9245e36dcb518565004e5fdcb3045658b7e14fc682440d848a335c136ccc718fe3374559876b19bd09160f58d511aae347464e41eb83d614dc0a985c711e649a4bef840c83d732946118d63110e3492081c2cd020607ac4bc82450e96) (ReplayFast.packedGroup 6 0xececd683d71cba43e48df820e86070ec4900424585c663420f8c5f529fd001e0039961000e4aac0818acf15ce001c557824515fa07c477e4245800e1b1c12287f72ce10916081800715fe277c12283fd153629b492f92691286040c4bc80070ff2336c7808afb33922afa122cefd000d07c61fe8a6d110e2a6a081c0072556040a0f5c3d91365040e0f8800732c6001c0f8810303d6331c66e8cd70fee1b1c1229671156507ae00381f1020607aa13dc2ef251263c4bb2969f22f25fba0f5c27b072e1fdc77e874b07fa58ac1a881eb0606327213dc7f70d8e59c2122c76d093e14dc3fa874b0f32171431f97dc83e3001c955800703e2613cb898efd0bc20f3c1fe824519ae33746638c7f04f6271cc9b430399ae35546f98c1e84f72acc6ea8c0883e3001c08181f0841f3284be941f18ff2192c6c487a10ea21d3cae641598d5a07c2003c00702b2083c13d95e9150909ee107836102b2001c4bb8ae712ea2c04081817d15e214dc13d8add0e961fec3a48d8915fa17dc35c861726aa502c180830309461284c9d427b8eaa339c3fd84d31b121b9a107c00716022abc0ac820f07ae2b9c3b187db1292448c6df8a5312022a6a107c007155e2a1417f815916022b9c3b187a907ae612c38d8dcf14da1b2c57887db0a6e25245d7912315f660d452987fb05de5aa20acc00715e2056413d830d16022b9c3b1820f14a661ec1d98937220263b4c41814d2f0e29b21d9d48715fd083e0038af104f605645738b01041e0eec1d984d50ac90ece32697ac84f7001c57f8ae716022abc13d8b4514a509ee0038aaf02b22bfc5738b0115e2277c1eb99c712726614981894915ba2afc401912f16e105660038aff02b22a120bdc72d0f3905663a1800716020f4c573400782b205ec13d86b1000e1feca9c4007800e056413d817b1ab2284c0818c6b07660fac6b3993932be35243a587fb0e1a362469999371af623b42fb8767198232ba1f5c3bf04be43fca3d43b3abf209eccaf817a84f705ec0038d5902b20ecc5f683eb061a137cbc38c2f04920b946be83b904f6518495689b71a9109ee6b38d7d07721a7c49f893710c648cc13d9937010a34ccc1c983f0ace175226fc0071ab205ec1d98d670a6e35f45f683b9029a503c2e38d49240e54fc28f43eb800e35f41d98bed0d3e31ac9a98caf1ab2359c29b8d7d18d61d0c3b582fd276d0ece0038d7d02f6021c6ac8159076631acbd681ef029a35dc6b386970e7e0ec43dc893724664e8cc9b84991a661b248f343b3800e35f46ac87431ace14dc657876b05fa4edc9ec417b87661fec0038d111ace12743d5810302b235641d983eb17da26540bd86a10d4a021c50987b30e9636246bd8caf336a30bc132897b07ee1b2cc2e99bd311e50142f18d3321f6114c7a5417b875a34440a68d670a6e5ea4479883f02f50fae0ac97590767001c6888d5902b235f41f58bed0772359c29b83b3061a137cbc38e27185d137e6be8bed077234440a697a9240e2504a2343b38bae35f45f683b91a220f341d98bed1afa31ac1e699af300624fc61784d190c660621f5c0071426056408185d707d60eec0b643eb800e35646888d671afa0ec4635874327e50dc611f959a86cf30cc1fb997f0c6a64e2107c1030bae083a0f3c49f239e64da003c159000e57a41b3800716c6056418687b309a261ec1b88c3304ca25ec1fb997f2f0e5c6424c84a90c6a05340f38d570a6635920f3c9f71a6a349497484df0caa079a1b8c3eb06e219b46b28c2d0a6e09241729883129a252443191fd0b8a198c13d817313f919b634f93bd14ba24da268cb63273a27840f797ad079e05340c987db258a25248fe84d10762137a268cd571aca134469843eb97d62f945d486c124890d9e00381592bd20564003810316c60c342eb820f30f60d9cbc3814d2f060fac6ab8be11aa248eca4343eb87ee21944f2866d0d7e0facc768d3510ba343c3c58d3087d7341c04483eb1e8121965f58d3517c90d9e4e0837114ba0d9c49b865f0d824ef461643719aae2f84a3e8c1e841f4e74bd683bb079e0fdc0a6816d13f227fcaf089b8800f05641b8820f000e25ec67385cf022914ce29b85cb240e253c9749995191d001e0ac8371041e5d640818533000e1c36352874b0ff63734ab4889a800f12c4ba9870d10ca0eb40038c5c90cb5d4c1d48007183e0b94bf88c9c800f5d4c3b1853726aa29748f6940b0ce6198c24f885d129a252c609886b11b20f841729263319a001c13d470d97c267c45ea45339aa2318c6118be50ec614ccc3383510ff619543d0420f86e21a940ac87b313ba1c3461986cb302e1a941fb8c3330ba18d44bd82650f662d845e58c5d17fa0ea45d685e323be18f4a0282e3041e21925e5c6a51866617424c87630a6e4d549c085c50cda1afc42e9207129e66545de83ad1796477c17197b7190d2f2e2f18cf901122eb25b0c6a507ee30ccc2e863512f609943d98c6317ca341c1d48089175a178c8ef863d280a0b8c1078b60975b3d5c7a887c71e79219664e88651aa92d866528d6310cb1ae4bf8470d93822d845f08d03183e34b412486a1093a1b041f088650e1a44425b0c7630a6e2d844a491fd2602313c5e98c0f30ce0d4c6434b61b32a620c5ff49dd82b25d641b8442386a6619a1b8c15908460f344ee837109ab30cc4bd83f732fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1422652c01d23191626c218ecd121612242c44ca1a3d24f7a649c1272b5927b606891c2850727dc4f682832b9a051cad68ecc991f1dc43a5944b18cb006c3ce4bd382ea05e47944bad84ca4a1a5a2c0dd2dc505ee392817a920f241c1c349ed93ee04944fb82830bba4b34ac581152906045c01287a112360184325846492371dc4b8385a08f871a9468d47c18cfe3aaa2c9c6c92e6a1bfa2c6c5930b1a2eb230bc83f260e321a14dc0e7191d0a0e5e989f7050617744f68c64850727b430b828313ee177414d86ed0de61bdc370958b31d663240d087c10f8669640a38b448f87592448d958b0dda1bcc37087c319260f0ccde838f2e9a1cb439b8739212e4784bf08c9d8b420b4c2b64c9385de17cc97c47c1923632fc3e092f917bb0bbc1e14b45878e006cbfe981093db0a6c4f68c928c2f0a0c4fb85dd053624cc30b823f1852463c0d046178c2e0a6c4fb85dd12660a0c5ee958b034124ce7dc96008c2f27dc14d86e10c2e1ebc49985cf10be17cc64349338f5e039cbd185f333c1185e379861691e300bc016901885070a6c4f68283032e27dc64998eb0ff617741e3801b1265185e47887710c2d0a0e14d828313db051c9a0428385361bb437b86e119260a0c48d99bb1eea04242179a4a850706740cb829b13ee17745a295c701ce1bb437986e11c5a1c7cbfe89ed2cf60a0c177838d2bd9324eace89f705361dc437987fb0c2d323e42f97a68c2f185c2ea42138c62084a61dc6a50f5e30ea14dc7fb0535321e08b811500b25b2242cc8591fb5160e2c199d890bb097cc4c429b93ee049442e829b13ee1774632c7712bf24adc8c7853d0e9e41542b6879f0c9618b25eed5f901ee4adccff853d0e9e2f742b64859a9362e942f78fdf207221648464c3b8dbe302607496e490bb21745e9c9f7024b1dc4ac59843024921764fb8b4505362f4c42e801b0bba30ecac58c0898770f3412f86a913ee1dc4150893330226964392805f028e1e7c32a94ea98132d1414d89f710ba006c2ee893331920684b4f99392c0124ce3d9837307ee302408a8117004a008c499806100be0844917846498131dc429e874f2fad21763d998032a3227dc3b885dd02fa63acb00958b03422c9cb45805f028e08449ba8c0902ea2172604cc3b1fe52f4e1e383a9053641241e383a91d3e3a844fb87712d16051c20c907a8f83544426d927d071d14aea0a919708010a6e676829b0de21a9c4fb852b19aa562cace8bd318121ebc3e085cf022a5f8401187770b6930262ea87710a7a610c2b385a10bba596c26c4bd38a5627dc14d87fb0de21a9c2ea8771245e1e4432d853d308616842ee862d25c21362295c29b13ee14acac587fb0baa1dc432587910a7a610c2da85a10bba3022295c7fb099e0a6c36c89f70baa1dc491789090cba1e4432d87850a7a3f74ac58bd30b421774cd18c0908ca07d40108025021e016404c9927078e45f43478ef28537562c632852b007e27dc64385d50ee214f42dc874f0b421e7c11a8c8f0536051c5034c8fb0e61a9c26396f10c59321e35387af0f82173cace8115022e008c02f95830d961bf402297e10eee0852632c9f70d4e132c632452bab1614aa633d8430ba914ae633852b13ee5ee4c3987710ff6175429e85b90e9e16843cf933d08c931a629e85a098cf27dc3538c658dfa1fec34086830baa1dc43a785b92d16051c3cf4c6385ae63c4b3649b3936642ba62fc7b3308d0a6e3538ca309b10a26144829b0d2516762ce80412931317638e87230b3d313e26b91fb288930ee7d88f711fde21647f64c33a09e3e4c8408fd310b240ca615c46f08e64342614c12706bd309e0b98f40983f4014609c1731e9d303e23e847121b515f62c3857c9813009c011988d08c9301e07382c72f4d2ff62398479219d251e4a3904697f300d40198f5c935f0f743b289af2ae119463288ed297c341dc7e4904517c23e224a3d0791f963e2c42c902c83ef07dc0e48946839707140e54bed8ed226525f3cc9707ba35221abc3d706ad2f962f7990497c321648154bdd8b7214f43b8905502ca5bf25a2d95713ed0ea61d48b4497ab40bc84d82b11f192f4eac5959d0b3d2f2e23e8dd0824b045c08a948302492eb62448fae975754c4a874397872e2eaa42fc0e710be546a492c05b12492ea61e383cd302266f439b8315324d2d8e0a585c296c30bfc4ef4b45872e0ec46254a5d8bc642ca432c6cb04b60bbc43249fd8bc642e24fbc1b50205279617282490c9b1da435e864c851738fc14596a893bf14dcc5249dd8d96505417786a519ce1fec5fd49db878637324e3c6cb05de1fecbbe487d8d6221f24e0c3c3289526e63b389da936f1fec3629670936717bc8544995afce4a621b7c3ed06de64522b2d9dd0ac925d636484a50f5e1fec6e685f305224afa49cc3cd20992476351955e90cb1ad464982a290bb3f3483d904910b240ba41fc09f328202823c5cfef02e63cd2387d21f0df11b9e1f0947123762692336c5f70d7a58da329c7670ed632d2326c20307b20bf41a997788c6b1dac6d046178e9e1e7a2b2d28108d514ce124849f0f5614cc3888715221e6382299c49f0f564b9ca6288ef0e1e496a28fc3d90d7a4fa226fc74b123913563a88c4a89a73cfc0b98ff687d71d441f5420d841a194cbce43eb95b61e721abc3e106ad0f4e3b185372a09) (q (ReplayFast.packedGroup 6 0x1a0434487350e5e02d460a95a91be2015c02099e71a8256cc28a82f513f2331cafe40b5808a02d47169a2d0e521cd4afe81890206166c2cf99a31a2602ecd4441898e521cd40c48d132ee601c42cd9a8933450626afe87290d021a2439a85ff0c02167cb61850b2b6653247b38b86816b32f460e80b50b5a011439487350bfe180cafe8189020615bc2cf956b2c32344c3d2854900e235ac6b241898d161cdc1c68e0d1c1502d665e81470e6a011439486890bfe18043c982431af6185cafe85d50312040c2cd8589091202d42324189a7de06222d6ccbd06623294b0a8439a36668da0c4c7350e52167c34086890bfe1804b61850b2b665324048cd6d1a3d01163948721012206bc022879d1c5a062421c87fb0bae68b466a44398e6e1cbc2fe860305ea33e46a0833d337e1bccb104189808a68b40228e2d012206240cb87210e521e740d78109085e1a2433c84d91b720e6e379881e83130114d1680451c5a392c39087290f3a02440d78c15021210bc344868b0cf213646dc86f319ce0a841e49a3f19621a048ee86070311011604881af182a03dc084802f0d021a2c39b872f0bfe180c0a396072f5e463cb3e854905ea0d6cab5960307364b7c71a8d61142e11e44d0817d032e064448382e1008601141d4816f1822040c0338e690b5a10e440884b11046175c3fa80870bc60d5c27080ab1b812686084847901ee34dc02187e51341285e04881af2cfa3584b0385ff0c06463cab581470e5e5ebc17a835b073638d496f8c152c061524084842f0d021a2434587370cf2136478e960f0bae1fd404389a1032e241c17083a906ae15bc75c81029343179c2b783a9821200bc09f945287371a2c39b86790f26512c2eb8cd50a5a285cb599801120e4b0a0d7c0f72bea3084a3b89e133fd02460d79a2d035e02445f787210e521e74b1287c71a5902460d78e2d0e5e024417a96190736392c45c439b808604242ff86011dea381c7128e751bd611e411394f301e205fc418839b2cba15bcb618edc812306bc71687210e521e7439b85fd0c0602442f987c7337e0cf464340918e421ca40d7879d1c5a1bc434587370bfa180c048838d07520a0c19e9495337e175408580491a6a0684c1886071a4d0ea63458737071a17f43018d7707520cf4a4a961a87530ea4b0b8e0c812326840d78e2d0e421ca43ce82830ff21754086810b0d16196c32e8b49007a344c0ce952901220e2a5a4c6f3009206843038d2713c26914c1380930bad26860d787210e521e743fc89a10baa042c08681af1c5a1c84394879d0c0618046dc85e71b0e00a4049952893431c8439481af0f3a38b439a868b0e6e17fc300958b078e0e3c1e787e5010e196c4d0894911fa49545af85a108ca14145a449a190064c2c9ec92c0835f1a2c33c81472c0e268465e81af2c4a0cc43e383cd26820a8265ec72f1af106be4d087fb035e26843c98d81028e042421786810cf2180c6c5828306b617542a4810b009235cc01e95650b2a32f424b9a470df935ce2ff86032ad61a2c39b838d034260c46938b2701ce35cc0508a21096252326c5c9a10f260424217960f0d161cdc6c0838d2c0e00bc2ff86031aee17542a48d8b02164fbcab5804900861e946b181dd34563a64b0b8e8c9b1704242fe958b0752377c70b96171d5205fcb584d818d020cc41e68ca5051e5854b9849a1934235d4b1249a18e5e26846bcc2f51a9a22e24d0c6170e521c843cc81470d161cdc3018d7b1de235e408182831b0e17542ee83310216175ccd1838d134252bc7574d79828e1ca439087991af6185c6bc4d7b899603a4b0496b28c2f19e439085f30c2e0cc43e74d799de21a2c39b8d75071a38346bbc68b0e6e0e346ff9593074a4b026bac7290e421e64121959a9ae71a0433c9902989b31342f98c3c9ae3382c0b98da89adf68c47264633909a22943194d6d9bf6372a6b5c13f1c0a05d474c4d65821210bcb079603021200bc0218dd11ded358e01b80351bad35866d181791d31356e112821f1c1d356639487213472355ebd7879c88831b5cafd4299853211026aac28d2add354eb0095ea9a971b2cbb298169a83006402981109a7f03a426599e097f300d40198bf902ea3d6269cc6a52ae534de0b594d9235d32c601e8d3701ea32c269bc72f05ea586269acd13012a175a699c2f529b934b6084842f0d1219e4d284d278d021a2c0cf990a939b04dc09e8dda85bb1a0434589cd05ba0d5c72949cd821210bc34486792cda13e426e89cc9a4b3d0c80b827320a53476198881e8a03140436484f92e161bfa68dd0c30bde431a68ac1972771343e3d886c717f71a9c5fd86929a17165cab24bfd88fa2ff2684c1731e65321e41f90ff190d341e36c86e52cf5266636389989a0b1cb484b43459a0a0d141a18f1f02e63ea2682cd05068e3cc40b98fea81931a4c28480c89a0b3c840b98fac90b31b2434984ef0dfd1f763ee818102fe3d6a0c4c18910b133fe95084391dc133e6acf82f52bf133b600f8017003a0984a024a718d521b1cbd380e914e1332e36e86e92e4933169838cc4998f132cae14cc58eaa195c9b14bc9827e2f22660c01f004664fc04d4cbf80b6017caf348599da221645924cbd8bae26842ea4cb5b0721294929817097a7175465585d689a72f4c2694caf8d8e1b242f44cabb072159cc1f4ca7859e) (ReplayFast.packedGroup 6 0x392c05a868b0cf20a840d995fd0c7e3a24390872903821e720eec7210e5203bc6dd879c8383024402296331b7615243e38391021200bc34587370bfe06c41e38361071e0f3c3f280870382057c41d88110072189c4bf41c1821217fca2187b70bae252490384b110064a8468b8627160d06ce13787210e5203bc3ce87c71c5a392c1c8863f1d120114084802f0bfa2bfc57d89770d2e1cfc308924d101a211c42681b306323b040ec8aaf038206fc3df83d5037506ce0778e89008a25dc2fe8afb15fe1cfc34b85ff15fa562c1c88109005e1cdcb69817d03ba4a941e3962728b6021a077c72f028e06cc69981b32cfa03bcb0385fd2e56686c13b827325bd09de3c986f503ab398c20b8eae836706cc39782f51a9a07540228679233a1e4c34587371a9a0e34b0381090bfa389474f89f91e0d075678681b381de581c2fe8c1d03aa686c0d9879304e71bdc45c8e10836703bc2a696070e521c843cc86f5008a30740ea81b30cf21f3cd0d868b0e6e166a0eacc1d028e0cc46ba87c726821cd20d9c109005e3a646ff82dd1b32385c7288e3308f209cc01b89ba81df03bc60a85ff0c06051cab5960301ee59f4b038045021217f4a6e8549035e686c78e81b31de258ecb0b8793164d06ced0d8109085e1a2433c84d9008a17f43018601157e2bec4bc8a53348268d401481d504ee019c6d1813f0a1506bead481af2bfa25e2077c045021210bc344872f0cf203bc26c861705ea06ca30bc0ef2c0e011408485fd142e1e4c508963b0c2e585cd0d8b27ac0a61644d046178122581c0a38109005e1cdc2ff860306625ca43e39a1f079a1cd40218ec3125609bc71a8d630c2d284650b87fb008a03bc50b8b270d161cdc1c68a10964f051c1a887370bfa0e4419887c7343e2bec57f8735079e0b8c7874a17808a03bc7788d750d161cdc1c686790e421f3c508d6073436042421786890cf2136455f94af3469181e17a8439b49606ceaee860681df03bc3c9868b0e6e10e41c687fb00860244b038045021217f40d996172c0a26844fcc60916060e6455849a19c4617bc71041b3808a17f42ff8aff15f625dc57e93a1126e45540d9854916ba04240178e9905ba3aa432092a6836701145578aff2c0e051c2ff8603022e586418c8ec32ad62a6c5ae8901036510e6b3f801d087103be77887290e4203bc0a3804512f2282245cc417021217f46cc8e172d9e3aa23d2c5e507f6178a39ac68b0cf256ec6bf46819422258230bc80d18da023e084961d011e380a303c1090bfa622c56e45eb9b8617bc6e245ad882a39d21d4da1b0d161cdc8c883a90b370e34510450b81220114084802f101a4a9c6368ee72d72368a1d4da1b021210bc344867909b217f4d1a8e17158229ec0eb8a4885bb04fc74c41b39c2e549c71940ef8d0219e405dc0e70dfd02d66b79a31044a384a048c10908ee11e47734045808a042421787290d021a2439a868b0e6e1cbc2fe86790bfe180c3008091092202ec07780b52c4a68e407b8c152d2a16e40d987950f221bdc19e8ccd27f6468c02a805b05b600a4b2589cf0ff2021c59391af05b906ce02280bb01de5894b4a8b9081df02ec048804501de22e4ad481b31fba68e20d9c0450292024424885c30a9217fc300996b01d202ec07788b929b612c402195a9007e00c408483a9252e1bd43d29a1d020606cc67f43a98176011404880ef117201cc074868b22fa581cb0d40ef8ac2313205dc04501761e540a480910922006c2e185610dee56e205dc04502920244248801b0a15024602280910b72006cd1c88b9008a024400d85b9347258940a481170b7602ec084842f0e6e19e430180ef0f2a0cf4b97805b27f617cc04b85d881df0114048801b0b7268e4b1280bb0e521c843cd861725690246022859b01225894b4a8e9f02f23692048c0450b36042421786890cf2136405d80b50e523dbc0778bef347216fc04883a88b3702ec02285ad0b3617ac3ca88b9021210bc39b86790c061584ace92b52fee0cf42f993fa8bd7166c39080910e5201142d680bb0f36185c95a9a7a812327dc04845ad821210bc07b96950b59166e33c86810176011437e8149021210bc394872101ce3dd41478cf50ac269da048c0450b36024430385eb2c49181e0228091021210bc344867909b2166c0778bef0bd73054b7985eb0fca3bf2077c561353d02460228149021210bc34480910222456c00e8cf501de67ea2d6da4b2c61166e05d85898d0219e437c40bb808a1e5c24a8791029202ec285c5c30ac23c321d4c1490b86158478140bb808a19e464792cd003635642ea88b8816b5674acf409181220114085804934b502460228109085e5674a4191f134965a7cb794045808a142c60a80b51c5a68b439487352bfa6a24cd1859b02065dccad98090816b142c60a80b5008a17fc30196072f5e463cb3e854906b63584ab596030b1202ec71a85ad021211e439487350b3e010c1d48c112b6502ee2c485ff0c06142c8c7956b016a59f46b0835b2f5e1524b0380450f261bd405d85ad807a55945e29704817702ec6ad8e628b13142c60a85ff0c0655acb018109016a59f46b084792c0e686cbd78549008a00bcafe8f1d0b1238d474645898cf21e4ca25987b1d49142e05a80451ae102ee08484790e521cd42ff86010b3e010c6b196c32b660ea205ac0450e52))) (q (ReplayFast.packedGroup 6 0x3c19f44c3801e130a13dc00f04f5212600788488ddf003c3774c7b801e31ea196c00f065924d6007893496f3003c5bc4789801e1e220b8c00f02e132960079a18978f003c5e348f9801e23e24e2c00f138920a600788289183003c4604299801e0a621e2c00f07893286007905a8577003c15d4945801e251264cc00f34cd32360079a9a990f003ca044c5d801e5a92626c00f2dd90a4600782909843003cd094297801e0a5a60ec00f2f9118560078614982b003cd134c11801e67b2603c00f324d04b6007812c97df003cca34bc5801e476a5cec00f31a92e4600798aa96bf003cbe34287801e0a1a5aec00f1cd9040600781009693003c76c4509801e142259fc00f27592c9e007997e80f7003c03d4ac3801e571232cc00f0cb1144e00785129583003c78b4a41801e469250bc00f220d284600799e093f3003ccdd49f5801e652a4e9c00f28092746007920e939b003cc2e49c9801e5c924ddc00f2a39269e00797648243003c09049a1801e4be219bc00f066d265e007971892f3003c9a64977801e4e9a4b2c00f2cf522e6007966a857b003c15e489b801e5a2a3f1c00f29d90cd600783348f7f003cb4147b7801e5b623cac00f2d111c0e00787028e77003ca1a4737801e547a39ac00f2a011cbe007951a8677003c19d4729801e53d2390c00f26b51b9e00787e28d77003c89b4559801e1562349c00f23611a2e00791888d13003c8d5467f801e465a33cc00f233519a600786928ccf003c39d46538ee20faa31bc1512a4518ce00787b30e9e4b34bd598428c4f2a9cbbd8a928c2f0fa45504613b2f62bb2306ca5b22562a32305cb3f05fa2cb2303c6a72b49116620f84588c07265c8b3452587321492300c3e12a7517fe1f498648bd7003c364867f0d2217aa2fec67f0d0e1be22f9c6cb321917ae280850e8b77009c00f84ae8a8f003c3d885468b5b2b0c5488dab14f5166ea988ca08b131a8c37e454d8d52096c17792ef2ea9083e0a9820e8a4b3924bb8450b81ee51d2274c15131450e2e0a9838a89bb003c0a3935918f512ee00787b3274e4cd225bd209063511561eb8a8e889b289c1d58a3c8527003c1494445801e1e0419b4293af460a4c603443987ae28aa20bcda116090f6e14997a28767003c3c6810086df1b041b743a98d821b9a1cbc26513a50e2e1cc83b285eb326438042dda58a2e7216cc3d927d107de39281f684ff05cc66c427787323232139c397289101262dd8048841b1aa48f941df8ec6194a0eec6d10419076625d844483ab09fc65c41c1805e11520dfc6bb09d10236019808c836708d431b41af8d4e226a0c4c13f139103f607e81a683031db4a1c415f8e9e6512084c76b07b503ce01689f481df1494b1e40b58cd2199a048c4731d65023e01d9a7c810f1a7c6d6404998ba608a022c7671e21010e319880c806368ac51e83991455004e1d189a6801f012404886f70092021c39b801301de0cf4d21826f0bfa180ca4a8045001e02443c880b5007e057c020844d006200f402196950b5a3a7a021c109005e010c4e6880d18da023cb1180f281df02d402982d8816b012404387370026060419e800f029208e493585fd0c06525407780910f2201140c494dd0b7e02d20c4c109085e583c344867909ba3c1c73a8ee91b4a381c09e822f0966259440941818122012437b8049002619e4077919d001e052402294bd021210bc344810f0752007407399fa81df003c0438049002603ba0afc15f045e088c717415f9cf6088472340f382123a4c6cc928f1bfd03be2b081490e6e17f4301959d067a525411c9a4324d617cc66a85d8816b1cdc19e81493445024604380131d5e105473f40878092180c2ff956b047e003c3cb814b0f2a01143948721012203ac72096df010d024600787970f2a1622043c5ff0c262602024c013001e01243ca961a80930754009c00f021210bc39486890e5e19e4009808702920124d259a4914821bd41479a550dee3dba024c00f010e684400980451eea01243c886f7021217f47748e251e0e369430484b31581021e009800f00921e54adc40499e1a004e007801b001e32dc0a485610e521c842e184951b761e6a007c045021210bc39780ef345a181c00780ef0e421ca43ce87fb008a042421786890cf206bcd28400f81de38b400986f5001e56e2009c00f0e5e0bd40228109085e10e2007c0ef1c5a1c84394879d0de6003c077961a801f03bcd1687210e5203bc3ce8e2d0de61c8439480ef0f3a1f1c7168e4b1d120114084842f0d1219e402180b5001e0f3400984d90bb2152408580492c7600147384049808a25dc4bc850b00ce47ba009c7210e5203bc3ce800f1c5a392c05a80431d120114b3680132bfa17ac0488109005e00cc4088823249a20f43e3868b2c66060403694a707920e2c1b083cf0fca057c0ad80870f6e127c079922c80271c8439480ef0f3a1f1c0078e2d1c9602d4021863f1d12011408485fd15fe2bec308860d14a62bfc34f89770bfe2bf40488391021200bc34596d302fa4a941c581890fca021a007c0ef1c5a392c05a804301223a24022868b0cf209bc15080850366070418c81dd0a92042c02485eb0122042401780331022208c406884d249a20f442396331342060403681df03b25904a53860b001e004c0df86c302ba4d1c4e884b68383024402180ef1c5a) (q (ReplayFast.packedGroup 6 0x1264bd68977029a14c42e58d3c92530fd45ed8d471176333c49481ef1a8665f495647778bbe001a1facadd13e20b646a48cdb1a86351c1d783f5127e4ab21fac8bb199e0b646a48efd07f62df464b83cf0ff229bc60c82e50492218c43597b727aa147c67e8d191a8a0fc6291860685b30fd45be8a651176333c186875107ea2df45378c190d8227c40038a731a8e325c1de876507e2478c69e894923fa0b64c408777029a36bc4bb94e90a6248442e5849f1a310b661fa8b7d000e29cc6a38a6f183222ec6678c9707e21b043b291e3129a21ac1de89f11a8a24ec16c8bdb2f5a5dbc0b28d0e94e70fd45be88bb199e325c3b28add050629bc60c8a7317b607bc6a1873f30bd29ce5378c19192e1d94a3e4929a27224a21fac3f515b924a662b892929f10fd61fa8d3d02a2339c69e8a6f18321b0489c92351a8d0fd62e985d51a7a054453788bb199e1ecc1fa894923fa548c68c899704be1c321faca6f18320fd490989b71a8929be5378add050629d2537c8bb199e57a456e8d3d14de35246a3913913e20f4c18193bd1a76346449b923322025db45be846117ce61e2537c8bb199e351c186875122724ceca2d876d15ba053464385311a7a4f749de48bb917629cc6a489f1192e1fe466d8d432ed229bc60c4a7391765dec64b48bb94e6315c3a889f11a8e1a943fd89b72896508c6a2839117b62aec35c88bb0ee2006c647879906a20d741ad931d192e37cc503952918320bcc92148bb95ba34ec00388bb16f92aee6a386a50ff62b74a258391136e35146a4876d192e35245398c571a8e508c5ed824d24ae224c435851f18325c4453ac1ab16f929ce18c83611576276c53a8abb14e63064352994913ba174a539ca75157629cc6a483d707260bfc3609ac124d22544cea8d3b0d4a26dc6478d4506a237cc64b4abb9576351a537c76d2e2229ba55dc31912520e4c17f91392a5e24f443c888f192d29d618c8a7514ca2df253acd3d02aa44e41c983d52ec6517c6a49269128654bc3fa8d4694e729d45be83d507260bfc5398d1932de34ec6f68d3c94e729cc5be4a7586322992539ca73112a481c69e81552a4529ce9dd8adc94df2df489c85251a791d368aa91010c930e64ce24603a57e129415d40b5816a180a31dc74d0ee2192431d85810f3129ae298866694d30e6494c94ef11e61994934925694cf1eb48e64a6585062b72531c14d2af129863a183ab0f7624dc880942e913b0d4c1d587432206106c32f957f1139297e2f190cc944b340c0da8aba8c8f191cbe04a018fea569a4acc7710e9e14f4333455194d6102e530840b14ea0f5c536831b26e209dc5398959140229a45318155144a297cc5a840114ce433498385dd0aa22992531ca6d081629d464892072af2299c983929f14c528064ac8a61081629d41eb8a6d19222354903827714e64dc49818a63260e0e6c5334959881629d45368a6104ee55122d8c53d0ee216e433385a10656562a2a8c551081629d45368a6107ae324490392990d7e49c44038a632afa4b5488c9523037206dc2399641104631c42d8455194c2102c53a83d714da32449039936888f0e6498a85c48817111c52f840b14d21dacaba8a61060a1eb49b8895925062994535853719b629bc2fa892711da64da223c40b0fea33e2205d9572ae90e6e29b85a90aa10b861878d128253156c46040f3990a303203bd4e92e1901d603a82e107365e0c6b181290ff2697203acdcd05c20e6cbc18d6334e6028402d805d013e01d403b801f00425a7ca5b97a31efe102c3658ccb250e0b6c351819d234608542238a2117f2192c84f8fcd202642d409b80f2873737342eb86a905c25a7c5d39a730736269c36582ef31be53dc1438a0087370b845d39a73073604a6170840b2d3e1004094439b8ff229c2094da7305061d440d095650252165c2c796190cce0c9c966839b02bd2e9e17099ff08170a0c4f09a4e85c3373417085d731d6065c20598fa870f1b8433442e19ac663ac0cb819503220e1c77e80f70506543c0b78ea1213601fc0da80072b7a1dc43659a3d066e0b84acb956a870f0a0c77e8dcd061a0e1c9d482652a6267045ea922f205e426c7e68349180a2e9c6018c010ec25d126b1cdcd0bad35861ee8b0e9ab71d8c8f6853724f535661ee8a98944b054c0aa8a24981b0d5c606425d84c209726a5c1a3034a0ff40624ce38ae242225f8cbf1156e13a46714d3f8f820b6a288c6c90a2134de3009aaf14e934d655b83d1154534ce3f1816883e307c453445338d7e14ca696c2bb0dfd19fe354867e9a4f17d43a38108981b30141e88c0c9a3f0ebca774d17b41e0cf2689c1e306790dae1cc8db486c70bf41b583629a1f1dc497989769a0f2b2454a888715bd33fe1c8941f04e508e61df89150d66097ca42916b2ace016c11c92ae83e32bb45658ae5155607c45744cf994e629a4530937114be4a345354cf5878e15341e44ca781ca4c8a007c00f194d1406007850099db003c6764cd9801e34fa66ac00f2a19332e0078d4a9813003c6044cbd801e341a65cc00f19952fee0078bfa996b003c6874999801e2662658c00f196929c60078a708193003c064426d801e09b242cc00f10b114ae007852a90cb003c4324c5f801e317a2bec00f0af9217e007885e8537003c14d4289801e0a222c1c00f0b0530ee0078c3a867f) (ReplayFast.packedGroup 6 0x16c0509423197d082e8398197013a0d446d94207833236ca0e0d07103823cdc25890630072027410d805f027a03541039069098e417423792a110261524a6e8ff0840f418c01c817d08e2204ca898ff113ae081cb558b2d1f09081e5968f7c838312c48318039013a0d4410d84cb099e41a482e8477005e04f406e82070382200480784e11efa214c11e82312c0241cc81494930552067c0cd9a8d0415081e831841f005e11dc01c809d0436017c02d8063027a03747758801114a214cc049075046e40a40de81c109c23df4b0082a9040d070601c8477005e086c40088af2542017c03196b52f2a0704cc14207813a086c20482051f820d0c0cc9052813b017c02d80632086464c11d82432052403c83a81bd040e0bd404e90690692418c26484b120e2133c82e9a57083e10d445588a310b622bca8b967305521384b008f7c899341a412182f50476403c02d806300be464c81490710436016ca6d8ff1099204dc09f8fc10c8b584c83644c981ba00b401b880113ae3b2c58e4349a086027483480dd0486081c17a823b201e00b402d806300be464c814803704360d24406884d20e2132432285672d7d191683a900f20ba5d0413780a08993410c11d8243040e41c483a84c9099e6672264d0430486081c17a823b201e00b402d806300be464c8148037013a41a406e821b06922034426817d116a0c6414196d30bde41cc836858116c63b541d3930704de24e21a4c137027e3f04b4d906c813b081c031809d198e41c204ed043040e0d240be84e10476090cd2b82f500b641d410d92bf0d92574c04e8b2b28e63fc47c294a7104622cc3224349ad7a1b2426442f5a0ea11fc23d847520d2417483196bd08420bd2103d0430476403c016805b00c6017c8c99029006e090c83a8f37040e0d24839819d032e067c7e08ff11f0a20dc23f848108f611d4834906d20ba418c2c08b1a906f035410d805b00c62004b6e881313ae41a4258985509c214ba138cf3700d6403c82682712c3e207440c884f106e540ca4b44679e6e4b3c0bc967d20990d2609b813f06923f02103cf370476403c016805b00c6017c8c99029037a090c10d817d20a6081c7c284671f82066c839446782fa086c02d806300be464c121823b201e40a40de802d1e6e414c1038f8501aa41d409b846720da594c41883631fe22cb60ca907288cf04dc8298f3701aa090c83a805b00c6017c8c990290476086c807802d006e399476f905d08f649344068831109a0d8cba08ff12cfa09c21a4d06d2c2641c2103c0d5205200dc83a8069056259e441188572a4a081c1a4862329263f04233906d027e63ca2c5c4f900f515fe2c5857f0f7d2cae06a80cf1e6e51cc7c24b238fc65f3a58fd69f0e6a59b2394c1a50346580416782d50e512c76b4f8f84963713cc9b74b1396265e7c839850b20cd2c5e23e847108ee41b4831905d0a0a16049b74b1382fa4fba586c13727de3f0256ec7371f09132673280e90992284255dd615187a331c53ac6a919d929ce121918694df338c8474a638d4a27323abc7510eae4ffc1e78a6293f71d94a0149958d3e347a442d1b731bd16ee2dd81f490df1a9c25286c9257e2594652954090bf039c6aa43e587da0f92305c01b32d1116e2da956b0f3d0f6e8bc81c523725b520bbc177197621ba1b1c0f106920472046c06900660354015808d2da50afe4e4816885731754be64013aaba336c3638013261215bc3b687b1079e0afc1ff8363136e48bc6db864b08b653a415c85950f4224947e786a90df219a4b8f84bd0e5212c41ed8bf511d10d8e171885f132a0d8c3d5853505fa182c9738b1d166a2cdc24f88ef0d86080c435999b05662c3433295a726222ce242fcb6f16422cbc5c08ed70d861da4101863f1d8e1e843cc8885047e2d7493297eb1fc90d8e4ca87ab0a6a217c58f8b75165a1d241b1499596462cc45c6864d0ed2080c1248ec7162e2204ad3880327da2e3a42fc7ab0a6a4b9c476885f166a6aec59b485f90f214d43d5874927ca51ac51d42bf87f20afc5ac8b5116562d4c5aa922f0bea0bf44ca87691565004e98483cf06c20c141ff82bf14de217c66d82ef0fa627ec0098b15162e4c445894a6fa59a4af449298ce90bf4c245378b8316ee2ce45c7874925320bbc917853510bd29be3b683610e961e643748bdd2895217e18287ad11da23cc9f2926912022c6a314c6bd040618a21edc6b50e520a9203bc23300ed0a6e14d885f07b529966248c4518824fe461f49f18d8e1ec44d39127118d2666349955692534b2c62e461d8d26542c30e48cb833e4b72259c4710966232c46448bba6865ff243dcc8d0eda1b9e3b885e68d9b14f43aa8ac2885728dc3bb971285b322ec66783f51b9a0b641de8c5685b3325c215831905b235241fa8a6f18322f6c172824905fa0d4c32685471a8a1b346a14547874e09e443d8de688570b646a488bb199e28041fac2d91a923bf41fa8bdb05b2352449482e30d8e10acbf298d0885722ec66782d91a9227c453783f517b60fec5be892905c630642158c57192e18fc76b864b1a8910ae3d986c704be1aa433483fb0ea20c341dd97ad272a0a8c21586e71332589c56185470ba248a4d53492985b235243b68c97079e0fd45ed8d47125224dc4a19233113e1b1c3548a6518ae0eacbfd4a659176333c3d9825f0cd2)))) (q (q (ReplayFast.packedGroup 6 0x131480741cd8ea239943498319011a0ccc1938331201e199c8268395292e40a410b82d70aae10a20d9c17d04623f0409b80cf022606ec10e80f100da056c129836101421d4418c814d0146068c0d383cf0552399427086c3039a410c19983270662403c826839506ca0e6413f84010fce1fa42ef86930cce06cc77f876b2ef2549c13882f50b561e5c83641b3811a051c0be8833105a2144636949702ee40a479b8217036610a4074855b0aae526a13fc331209a0ccc80783270ea20c647e080f1029a02340be8207106620b44288c6d292e05dc8148f371aa6084410b85df0046460c214855b2cde2a820e6c21d0d86028418c82311f8203c40d383cf02fa0d4420a90ed06721abcb578253068e409492b4113843a08c47e080f100da05f40ad8253014204dc0d383cf019e00cc420884713ae20ac0558eff040e1b0c182827f0ed61b0c821977906660804016900e8143073410e80a10d86069c1188fc1050603c41e782a900da033c046817d26ba410c089818b02b6094c20a834910ce0acc1a382212d5e598c44a920725322a521a4c25323fa448c94c92572cc630da089c283026e02340be883b107a20e441788431dfe0a9c0dd9029042253a4011900f022653cc2d5906c839b08740d382311f82053405181a3055202340be8e6506921f9c9ae9043099220ec41782a7205208440e699790e9e155c33344c9834e08c47e082830992087405080f1079e01b40be818b02b6094c046935d20861b0c20a84cf23a6219c8fe9123326e495cb318c38899f02349ae904305060d1c267966314ed133e44a9207326e2a5a13fc207060a0a9c20a91d31d1e6452050c1a704623f0414180f1026e0f3c10e82a900da033c019817d2972529c16f8c590a6e208c41089d70ed620bc41c884102b606ec13f89b5060a410c153841506aa40a426280a08693069c1188fc1029a028c0d18283099203c410e82a900da033c0be85e309c2529c1a4882089930a0c0a680a30462068c7e080f1034e0874154806d02fa15bc2ef8eff105a0d2641c815b06c21002158c32b0ccd069e0a680a3034e068410e9053056240a4154808d2aca177c10899bd01e50d0693c9662840315bc27081fd0402493400a846d08a2107414ac46320c50876a478823105e08c47e08eff0ade03c409b814d0146068c10e882118da033c0198e650692410c20a904d052a403c357802d102211b41a090710506040c560875105ad0d061a49043291e2084636821d082a413414a86af201e08c47e0817d104620bc10383411dfe1dac0a680a303420f3c0788137107201b406780331cf2062c0ad83530a6e131214ac3392ab609bc14a961f1e6d13162b7884f005a248c40883690b56224483688d92d7615cc237905c869305f4a478823105e08c47e08eff0ade03c409b814d0146068c10e89d7104220e463680cf006608f413f8e790ea20ccc198900f209a00b40bb82d70f2e3cdc83a82f50452200216bc17d20da597483185ef20d255842ae423d850605d4198904c846308f40a680a3034e36cc68580f51cca3bbcc5c858f0cce3c4c838421d814608c416b9029291e208441c8823109e01b40be821d0692410c13f833106320ccc826900f292e08f47e080f1072a056a1a4d029014608c416b948f104620bc0be82a7047a3f02153c347040d08f60ce9072843b523c4118857109e0534067803320e24b3c141817504160c64826900f292e0cc4016821d054e5282118d029291e208c427814d019e00cc118823d201e00b410e855120e24b3c141817506324134a4b8331054f09bc8218c3d068e04f48348fc1102211f4322427f828e02341af423d847a0ccc19c92ec847b08f47e083472086051cb08423d8282559489d9611259908c6814948f1046215ca50900f0aa2082e141817506724132103c137295107061418550814353a4807408d811a082c7f8409dad2a41c2046c0a1011a02742659070813b08c42c8809d027a028404681c10436016c83482a7000e08f42b7809920e200742678207299a09fa153d0690bde41cc838906d0b021584bfb423d84623e142c8809d027a028404681c10436001c2b7823d20e20a0c267820728464ad413fc8e520da415c2d9423d8ade033c42282a684630274050808d03820d4402d8e652cda1ad411e82312c02141c64c90ec847b13148384231813a0d44732873505aa36ca103c4cb099e41a45a2905c814302741a880a102c336cc0cf907281433e142c88f37011a12c40e0809d043605f409e827f02c2204c270851b20d21a9c327862d20ba11ec23c907520da4a8c839408d8382027402d806302fa081c2c88f85011a14bc2799072811b033c09e814d0436017c02d806320d208c4046809b0142007427094a710462044017907132a24172046cf37259e0232050c0a101360084231856f047a0a9e7e0859520e508f606780f12bde20c420a94f3209a0a54807423188ee11f482e906d2d7e157c8384207838232cc834969f1e6e086c839819b1f822c5cb6e41c184163fc40e09063013a0d4410d805f00b60154031817d04623cdc967823d1f0a0a9c83484712dba081c7e042a782fa018c02a805b00be086c04e90630382082c7f882311e6e4b3c11e8f852e3a41ca11ec0d5005604f411e90690a5e54a427082a720e908f6238808c846341c40e085d70382) (q (ReplayFast.packedGroup 6 0x5c4c3fc86a90f6228dc2f281a7172e0ec439f93f316ca21bc1f88cb0834f03fc5cc8efd079e28dc6e69759320e0e445ab8b611665063607f8b990ff21db43d8817b172e1d2c6739907133105ee07f8b990ff22e24b89856f307a127c4cd8cdb17263bf41e78a3707621a5c95694ef22e624fc16c8b5724ca1d3c2dc8ecd07f236245a3863f164a4ac45ca40ff946e266c07f818d172e2e241d8838b06060f4c5ab8b73170e1ecc12f820d132e49844ac8b65172a0b643b086b92a6a05ec1e7938c831b37344db975907822e545ab8b330ec21ae4706973881ff06345ab8b190f52069c07f8dcd19ce26dc3fd8391077a2e54599876103b2173c3198b6517122e1c24e85370b8a23bc476820b172636845a341d9831a2d5c6e683bd0ff6339c0d387b304022c941328a630d96076416c8b33163228dc5c981d7100a2d945fd92ff204508066e683bd166626dc5ca8b1904920b943268b4683b324240ec891c81ff08045c98b19146e2e5c07f82d928c224fc45e81a704222d9425c8b8884232c6451b83b92f120842100cb19146e2e5c07f82d928c224fc10086cb031a2d5c13283b9034e1ecc3518655121238fc334842f03a607648ae8ca316ca25e4108cb7324022e2207fcb19172e1a7c51b83b901fe2e4c1058e1a81ff28dc0d38b19172e0ee40c68b57255a24fc47180ff04222e1a07fc7b30ee214f42dc984312b225dc07f88bb32ba2cca108cb970e7e563c5c4420196322e5c34f8a3707722c9410087bc841728dc4848e3f2a7e10bc0e9915d16c9080649b9101243a2d1a0d3cb19146e069c16c820b172e0804a30420b834e06345ab87d519ce174c0e6c5e9094a2c9c38641a7831a2d5c58c87d5039a2e4c0d38dcd03660ef431f8b3312062d1a0d3cb19039a2e4c51b83ad034e080649b9101332a2d1a0e6ca37075a1f5432a89091c7e54fc21781d316ca457449f81b312322e5a0d9c7fb1d9a179a0d3d2ad172d063658c818d172e28dc1d08b472ebe49a44a19486831b2c6451b8ce7136e2e542fb86b9031a173c5b28675171106361b087d51ce628dc58c83a1049a0b647068b8930760db20bdc69d34e105e60038a3682ef06344f6416181ea15fc097409d8e3a2e8204dc221068e2f7a04cc6e30ddd023655e8aa502aa28b2021c2d1038a4d82019c0331fe2023404e906c806702348368033161a39940a6817b0a9205e4838816102ea4b3c39b9483209a53342c88339196e2b0400e900f20860174236848d092a026c04c802d044e417483a84b104de010a0b0c17b0a92069c0d98fc101e200d4046906d029605dc0bc8033161a2c4c3cb907505ea07345b1856f108a047c41888251cd6403c11d94d71f0a01b4a6594b92b0e058483941cd811a143483641b3811a41b40198e650365069e046906d0066069c7e090ed00364f1a0d3d04302ee05e4046906d00662c3401a81cd08da12442468495090e41a482e907520c600bc1179805083e013c41190ed11323b2c0d38f84839b41c4046906d1cca2b020bbc17b0a92023483680331e6e05249f78fc1039a410c10081770b850806046906d08da124424a9069302a41d20e6c033011a41b49f78fc11e6e0734031846d09221254243906920ea5b741148223201e0f6c81441cd811a41b40bd854902ee2d8a0d9c1450f1e27d20bbc0f1011a41b40198b0d162615bc00d811f02ee41320bcc0331cca0354067817882f741c4046906d162600cc2b082d9036a28c20bbc177105905e656e8f3682c302348368b1300663b2c055906309c25c82046d071011a00cc5898a3702f217bc834817b02c243b42a495cc82f700cc0468b1302f243b40a3833302f658540b0801d0a9204420bdc29d34c905de636883901aa05da0bcc08d20e6169c58980331cca28dc83881610a9216a46a68a3327de05ec48d87c90d1505860198b13011a3994518874f02c228cc7668771259a14f426e4161811a00cc5898a370bde41a4839856f27de3f042b8906309e61792046d0730b4e00cc83881611e6e4b3c2338179209a5c1c0464161a0e2169c0198b131cca05847f8817527de41347e081cd20d22f942b7857120c606cc07d855b28b10736b0a8abb003a124cb3f87a08367399401993ef1f821cdc7c29073162617bc23e8be51c1a15bc2b885e70bca418c3b684e10da613f44bb89bd051212c441f416180666442046c87b0e9e1f22019c08d006605847c2408d80663e140469073033e566c63941a780e20384b4f918109626024807403380663fc4839819718e600cc7f89073032e59f46d9418b898e174a089c1b50ade040a050c13702fa17bc23e81030ade20d40914033811a05f410e82a904623f0407880a106321d440199071041608f48079043044e5abc1a390290422085c011876f299a1e72019c0a10ea208c47e080f1026e053405181a3034e0874154806d019e00cc046817d1cca044c41d883d107220bc41288431dfe081c05581bb0ade062c821814706660c9c198900f005a08048149749042e0b5c200936729e2155c2e1418b89c215bc0468351068e43b481483390422403c01394f308da114414a411381420c640a680a30462068c7e080f1026e069c1e7821d055201b4067803302fa062c0ad8361022606ec0d994b9294e0b7c2b7876b0a6e208c182882f109e10043f381cd208643b420a83550672) (ReplayFast.packedGroup 6 0x15402b8961082a255c1e0895f06a610a420083f11292448ca2f814d03460a263d78ce70ff61b2c144442987b61dcc1fe89811be6154220ac96106be0f544b183db1202224c934886b12a20fc43b983fd1302147c2a843f187b60f3c020898d1b6e484c4c043d587b6023c4c3805300a2010402a805707ee0efc1de855112c2255c4af82e5049219341ea435f87b6006400b917b12a60fc4028805700a601544af803b007a25841af83530fb90fc64a983db011e261c1de8403011e261c01e803b0fea3da21edc3db0032005c0b7803b007a3d7cc64895287b70f6c4a99147319205344b983f11dfa26321f8c3f112d21afca919207129e1f5c3b2896087e300fc31e85dd0aa262b44b843db807600f41ed8f5e811f105401d803d011e10a44a9408f811e263420a803b007a0fc40d19147130205341e7876127c225ca214d2c31ecd1056047898d07e226043b084151fba25cc9bf896a882b105404785e2882b023c4c683f1130249544a4925112ce67dc4b943f1808236da1edc17d2585023e3b98981011e25c41ed97130bc20fc44b9896931920ff434099da87e30f6c0cb8efc87b7254c961803b007a0f6a047c019002e00ec01e808f12a605a41edc7f91ed1023e00c801702fa0c5c2ef816f011d0f566db898087a71afc5a743b38d3e36d42a843a1833a04021c5c49f0e161c64223437f8ed25f121bcc76d0fea51420d3c3051012069c933436d85f60bf426a866686cb29145d8975d05050d261cc83b1151d0bd63a897230ccd0b7e099873a85af03dc5c842d38a2a00ecce6429d8e92475a14ac6a70ff23bf43d8860303010a263548d692b5e269c1779185224e124c463427f9f0e17aa11dc535093a4daa04ac4a9003a097404a8944843b1cb410e41b38476173c1088755195e06cc2f486cd1a721fdcb8a827f301a61c42578b9b07fd09fe3528323191d06ce3aa87af03661a2c35287fb0e42323a0d9c7af12b2176c39681b2848b14047b441b38d4a14f43d785b90ff606cc2d083b3191d02f64b280bc8477091411d86b304221ebc1e182718656290211dc755048a08ec2f482110f5e1dc44ac869306563f741e185b10a06117427e825d0cd109162dc87550d5643fc29e936505a64fbc7ec423b8eaa1dd411d87e5260e195c2dc821c847b0b94019421d90e2087211dc7550eea1fd413842118eaa08443ba86cd047608f41b9824504e338043e642458fea084211ed1450fca1f4211dc21104761d5469c423b8a7a08443ba897704631d543d787c7133108463d785e9042208c43968315062637343e383790f9614f42dc8fdd1d9a4b3490c83b30cd2140c2d0423994862a0c8888a7a84631ebc4ac42118f5e2564b8087550f5e1cb410890ff0d564fbc2c1821d8a7a3272108c21104d617a42568021062a5c0429e87af043a623428185810cd21f14662421186260c5439685e90a7a0844014854308ba4fbc2b185a0843b1d543d785b084231d5402984ba816b02d40bc8ae7000e084455783d5043a2a1454d94551102448c706945e843b08443fd942314a602d40bc8aaf07aa2b9c54d811b060a1dac480889124d2220c46c8951069a0d4410e8b01242608c210ec7510f5e1db4b1585a70aea18845354211953602d410e8abf000e1fec11c8a530d422bc424e821116021eac3b684b7336a08c64db8afc843b084458080b515ce05e43fd86b1260e54e4a848a850e961db4ad381f9072212dc529824905ca2a6c326945505fa2bf443f920b0c722bea108c0b5000e1f542f387fb016a001c57381791536046cbb98fe68417360c44040b5816a07663fd8210816b082c16c87fb15e2542405a8e0d3076076205ac20b01fe1feca8482d915e2087458083bd150a2a6c3a485350eca0bf405a421d841603fc3fd93090eea2b3c10e82d90e962bc4a848535093e171447788f310d649a40ec944d096e50fc52941d981fe383455783d503b108763fd9309159e4c1c55f849b0d9a1d543ba820b15e234e45e6862106e60f3c5428e0d31a62aba105c17d08561fec10582d9042314f43aa87af0ee24b3426e8ecc84172c041058a6d19ce26dc57e876115e215242e9915324722b3a105c7710e961fec6e689b700362bf43cc863f27ce2a6a100c8ef129a44f20f5c89715350766a2f93af150a0f04529418d8f5e1a944e9417bb34e1ee207fc0ff17325c4c5a381d91b9a2e5c0bd8b8701fe2e644cd8cdb17261cfc2fa818d163207ac5ab8e810a6e2e220f5c1d91b9a2e5c0bd8b870ed603fc5cc8efd079e1fe43b6818d16321b1c3d89209164a092417281eb0d4e4f0c7808669172a0dfc32686290a262ccc31f950683d728dc0ec8dcd172e03fc5cc899b19b62e4c0c68b19075a2d94c0c954b2559076607f8b99146e3bf43fc876d031a2c640ec8b5706ea48245a38b2504022e5c1e687a702f61d444bb8b870a621dac0f58b951e0250ec5b284d111b507ae0c68b1905ca092407f8b991336336c5c9869b1dfa0f3c36387b1146e1af448b81eb09322d9435386688403063458c80ff17321db43fc9209164a0b941248b47136e55545ca864d166507665a38a37031a0d841e4874b0d4a0f0c07f8b991dfa0f3c3fc876d16320eb43d8830503b2199c1918c8f170e277c5c441d986c214c45c48e0d13cd069e31f8244831b06345c48b8701fe2e644cd8cdb1726))) (q (ReplayFast.packedGroup 6 0x28fc0f285510d8215fc513975914460e9c17291031451079621c81e50afe276a21cc1e50f5e00ec12d8439145e265c20189b704f510e6359825b05de1b2c3d7843931e20b6c5e289c68873079401d8a3f0afe289c21c92311296220c0fd99e9145107962d58a230bd60efc8b482650d96298c17797550ea630ecd4081e5194661142da98de8bd716ac51183bf0afe1b2c53182ef2eaa53dcd4088848b5715fc513803b147e0e9c2d58a390e8e075c51494bb10ea4404cca45ab8ff6339c4db86cb14c6113471f8655121228ec8bc96a901d6122c46392e311a515fe2bf8dbf144515fe2bf8583872237322bfc03b147e1fec4db9555147628ac35c98c7145111363fd891c806311340188919144500c60188a2d0d3a15fca968a2a80631ed448c93a1144628e4226912f03de28c40189420889b1ed4513844d27ad16063b8859b1d9915fe0f793a1147100ee3fc803a85eb4e74bd687510f621aa44e48c20856b015c39a403b85ea1ec42bf86d301fe00ec2528581056a24d495f852310de0a444d192f0856b0bd451e8a23123224dc8aa82b51456240451442b5ae2615fc17a8a3d146a176c5198919126e48cc737814d124219ac339893f10d6218c34f86d30076160425884e128c628a42a883d905ca0ad22c0ca3d00620ebc4e88a2280775c4c2bf82f5147a176c5198a35145a00ecaa49313144e00c41d7873f144607bc51c457f8afe1794b89457f8b0215fc3d8853d0eea160a2cdc53d0b071d3c26e92cc8b0315fc2c08ecd146516066f097128aff28c42bf8a33261228bc51a9299240e250417a8a3d08a2664451c457f81fe28c42d482f5147a1ec4b89845114724e849a8893d128228b446c88070d4e09fc8a48a2f0a2e26e4ad28a3a85eb1db422886a50fee339c17a8a35260e28b436387eb0fda1f0c68a81b314664c0c479889f11da14dc2f287ab0f620e443aa83cf147226dc51d87670afe199c29f85550a825c1c1a898e72572216495d837504ba0fac1e1457f85f618845d78a2689731fdc1bc9a832e2e146c6e942f58ba628c42288a390e8a1b1c3fb87eb0fda1a943d88a350f5614d413f8a2f0bca4a644768c8f289626dc00d8a3b06f2196c17a8a2728ce28a213fc9970a4621bc13f8df680271dd43fa93eb0d8e3bf422886a519ce37344db8b7f191e006c5c083790c7e196c17a8b2f1682004c76b89030dfe2c844f88b1485eb3734352835d263a4d1425d84b8802f005c17a4095802e02522bac0170ead004e00b8012831b005c0c6425d802e09722a2c0171a1d150e00b859a8a37005c9374515802e194a1f5c01707d5143600b86508a0f005c5d44503802e313a280c017319d135600b8a1a89a3005c60b44cf802e2822264c01715b505b600b816c898b005c50343c5802e0f1225dc01710d907b600b81ec8973005c67b42ed802e0bb225bc01733990d3e00b834e895f005c60344a9802e186a106c0170419126e00b8ec88927005c9354461802e1182246c0172d65119e00b8e5488bb005ca944451802e336a223c0170eb910a600b89d2882b005cb914413802e45921eac01727350c0e00b93988573005c9ff4171802e513a098c01725e5023e00b92f480cb005c93e4057802e47ea02ac017244500a600b802880a3005c032403d8ff200f2020c0170ace042cc99403d8d8e4c8401e83bb0f621b1c0208bc70a5a148c35384b11dfa0fec1ba8377189a1f9c33489770f4a12f4acc856f22ae23a2020c30d0ea21ec402080510d125572028c03d0f623bf41ba89970f4a5c4a020d555061a0104d01805100a71ec43ba873b0ba9014601e804121d21a9c36387b11dfa0fec1ba93c30cd1010600b86a70d8e1bfc37c8241007a1ec44fc83bb2aaa0c3477e83fb07f203fc17c804100ba1dd439d8cdb057101063d883f906ea0ddca4897b5132e04c43d28f66807b005c18687510d4e1b1c3d8803d125a1dd456193ff0a8a0afa01ec30d26761d443538efd07f65c4c78093c3127600f201fc86f196100f63d8876d2e261fe491785e525724bdc0b8403b802e1d0c98985370f4e0eac3dd893d19b62d9c31a8b3c803339bc2e4849d1449005e209805100a60154020808f00ae600400b801902d20f5421487b5007e00ec01e800713fe0ec418189e924a218f42ee92110bae19dc228902e87ab111c2098a128083111c020845d1425010601d803d082a117407f8f5f079e10a404780411b6e2834909894910060f54a4489a887ab111c1ea840688bb023c20a844700a6014402a805708ba06b4b4b445d88ce0f3c22e808f085210543b086b9242e478c4a4880327b252240d6899d13224b644c7446788ba023c2148415088e014c028803b007a015402b8f5f2d2e49544a4880327b24e844c8899d25b252244c7445d882a010401d803d08ba3d7c6db899e88bb10542238429008236dc50f899f22be2524401840707aa24644d64415811e014c00c84150221114650698cb1395111eb89844708261dda223da1d011d10ae08180fe8853023c21481b5141d10a60479a1d19ce10a42e78d408853023c2e984159fba040c209c1b5011d0fc687899e321c10f6e89a87d685671b04159841330390f5612d82ef0d964b6a1afc76330dd08ee34c823a813704e404d408f86be023c6e6898686bf0d7c1ea896307220f6c1e7808f130e014c028803b007a) (q (ReplayFast.packedGroup 6 0x8b4a29420f8876097208dc11b15f106be3d784a50d924afc0d78291078506b629186c90d4e1c3c95f415385de096cc4f411b8c0a054c0d6820f050613a4141816b04761ebc6e687fb0786046c4ee84052b2508eecd485d5078e3fd2107c27f02a606b455b8a8d0726083c49b823b255a2c2a11dcab7151a37341e1897513ba2b5c2a883412531083e0d68ab7151a0e4c13f81530a6a181491991551c924b9cb31803115ae1544c53820f13b61752107c9750ba906b610781ad16161a5c13f87b30a6a181463781530476097c4cb958915ad08ee0d685d5041e06b4585869704fe054c3028b7b270653bc56b41ad841e2a34302827f18de054c50c89b70e961fec6e681af035a2b5a0d7c87d035d083e1418a18835b14d43d58aa31612561494c4153835a10e40a98cd30476326c17e82df1a9e1a641d5835333f906b60d684310a6a08ec3a3820f302623b2107d20d0359054e128823b02a6182410788cf04f2340429a855284f3083c467823b27662b8c1418b85277622549039406841f09e4107823a84f308ec13c9233241909e68aa92331a022b1c9d886730641054e0a9867304f248cc18d8d01158e0c8629a980e863709e411d9971041f45549198ae305060e74bbb820e84f308ec17f874711fe21d418d940d15c60e741904153847609e429a843915c6054c9d88895240e4a7a13cc279047623fc18d940d15c6639493c93b0863721d417f8d01158e0e74cd84279847645549d88ac7047645549d8997115c50816102885b101d094613f8905035b34445638283035a2db211dcc5b18a231ac11d85a70b5231843b889050c7e4ed41288c74847731446358de318aa14d43028c6f0476183c28b863f276a31d435286c90ff61be2128c74b121d08e616f8dcd0296339a118c5dd2f09052e118875f077a0a0c211831b02960efc1c8817d06c2173c3e385410d9226dc36087d71296220c2d683e104a208e413c8cf12d5115062e7823102960ef421183bf05061f543af872d06361b043d789b712b2178c2a083cf23c6252c44185ad047209e41b68dab14ad1506ac581a484630ef41188ce6862b150418a866688470ef4bc3872d06e71d543d787fb031b2664673414b877a0a0c1df83730aa2099436583f712f65e1c1b399bd031a1cb44888a5b151a2a8c3fd84a9029656445824373877a0a0c1df837307f6296c5468aa305ca0924326840b936e2c221b9c3bd05060efc4db8efd16122a8c52d89e515190946c4183e1129a0944932989712fd09e654c91111489094611c825115220db45244251a8e22534431894904a209e41b68a9c84a347f436087a914a22554522837326020944a7e437394a2295424e910c86db1d9421142dfabd2339c6e683912eb226dc3fd82df0d4a05142e987130506293456f876124aa25248fe836d08161c341f08f19159201141a88c8f15b10db6531836709324f421a6c1b500610b7e0fc827f95c60a0c0d58b8483f31fd4a848a0103f21db43a587af0d8e26dc67384512e263bf42e983fb1a2a0dd41b9861b0e1a32d439780830cce1e948bb92ff03a204c2105c4a5167d046e13f85e8821319542c440b794f22aac16f8aa880271fe43b697110026564c018401380264c2405b81b119ad02de322876d2e2202dc258874b0e9e3c2c08440b780264c2436a876d0fda0f3c99097110c06046c2d3836d0b8216fc25d80b70e021e6cd0484f92d5a5baa08dc5371b1258ac55983510ece18e408d863b05fa082c1a6463bac5e311a31cc1b118fd180e00993090eda1b5431c87992c56196c1ae86028c73004c984876d0daa169c1b685c10b7e180e25d80b70e021e6c1f5c529099102de22e8529016e5cfc8d38d3e86db14dc2288639279a360c46b421d87d6018426741098e7a1d443a593130211004e0098ab30daa1db43f6971126421ec425885e50c760db410e89b7199233846748cef1bc6334210ec63b0e9e4b342dc8959043a1c842eb436d8bca18ec25887b506da1d3c2dc89590bae08721b6c7b50c79004e36a93210eda1fb4b8887b10c460db400986030bca18f41d0c53d259a3b342dc895907421684193858c8c07004c3b6971116b606c4674401386da1b543b687ed2e224c843d8864f00262d4469c86a50c364ee464783a11ed1004e36a876d2e22188c1b6864f0fda4c843d884b108a2180c69c86a50c364ee464781b307424c747b48a6501fe004c5ac88bf1621193e2f2932086db1d3c3a587510e4617dc3b697110f6218f46418cc919a20db46258bed19c118f631e93b516aa19160d88cdc8c7b0fd40d88b528213320c5ad8c4b0212338230dc6a51092186c37f463998fa31e49648c808c6718fc32588c31565052e3a79a830f32052c9a0892532461c022e4c1b50aa116963fc9308880b0d842028ffd12626092130c1310b49095613084ad0cd1094612882550a7214ecc9d406fa60214ec29c849d0b921eac35f820111a222f4446806f22a222dc96a406f80de094c128993a8c531fd4a1b461b81ca313221cc4391571180e17786a90d964c24c5e457f8ba6339a1f7d42b0e320fbc9ed4439836a0b621cac7f52c1507963858705072a554a0a2cd0d05b104b600d8145025900c60f28a3d007628fc01889372202665451441e583ca15442bf8a27007628fc21c8a2b0bd70bfc1c9836e8b57101c64444398076) (ReplayFast.packedGroup 6 0x5794718404780ee37742fd85f70292119c11b8e67041238c2021c00908f63a9c23b86f51d210026451882b1156214444c802f00ee37740048e970086052403480cb01b6037409a80471c9e3a447188dfd0a360a9c7334069805e22640048e9700ee377401a804b009e02a40348e4e815301dc6ee803500962264017804f0436002474b8149114a124c74880a91b7a276424a8ea7121a08a47188e15058253a2054c0091d2e0524453881d114622bc01780a91d16037c0738d97251e37f4062d6951d3902a62fc85f709c6115a034c22b045a399c3cb8ea6808701dc6ee8035009605fc0c281871bfa36f474185211c9e036c027821f045a08947188ea700863852004c5f700ee377445188af02f23a2c0178899018a37f441589d7115623d44288035009601a402c81471cce053c7538047009e089c110822b1c2a38c472781c50c62084c49582a905823a0c6de818718a6002405441798ae26a82023c5fb0bea011c06d80d51c9e365cb7a929704de076c70a4069805e228c44c80c51bfa2294470884302f215240348d9700e63a74b0a823301ba3a42119c07301ee012cb0a8e910bde06ec0be947680d300bc4518899018a05e475180771bba00d40258899005e03540278549114603146fe88a7103a229447088430a1636f40c28069037617bc7488ead036a022c17386f71c9d06ee2d781bb03e315bc2154179a9ba37f2062c82b00ee377401a804b0bf617e477f817f01e215bc2b887fd1d463a2c033806d00d636f46cb850501c25324062819f1d060d8c71882c1234e393c75380db045a013a06fc899115601dc6ee8035009617dc2fa84872dbe086c02780d301be36f47279a2110aa3a9a03bd3ef02fa05e47438d850bf217dc2fa80f52aca15bc7518585033606740c88d0b0b1e165474b8dbd1d0637f47458479019e01b422c88b11142229441184372c822d34b3c85490552393c718913b0f7e01da0f5c0e900a105e6b0c81618ace3a720a7c5f70bea08bc2408642826b037406d8e911c9e08cc249404b826e377407a813d1cce04fc74b804b026a36142fc85f70bea55940b0931f0ade15242b18e8b2cce3a1a064c74f02024b32041cdf7010502d6cab80b181fe06ac053c0a70aa20324177825b0d522bc40bc817d016a07c40588b010f623bf4b8987f90eda11444d383f92b5e216457d849913aa053c2f286971c76166c1fa40b195e205e40f880b1155e2754bb140b1816a07c4578817907c602c41fa82b703d62b9a15bc0c9014e1544365867f093202d40f88af102f20f8c05883f504b61aa4bc58537129247948fe8803157e172ca9f849b029a2bec9b9838c81932bc40bc80b503e261ec15b8b0107c602c41fa80c915ce5e2caa48949157e54fc4018b70819307c40bc82b7160202d457883e301620fd40648aaf03d714f43b8897703d50ade053855101922fa455740c9816a61ec1b083c902f205f41b0816b15e20554bb18ff70ff22c02053c179014e2c040f880c903d72a145308a9a819307ac557830d014e2c04360817907be0aa40be80b503e22bc4058911d07ea25248f28803157e54fc57d92ad072255b4c3d40a783d62abc0bc83df03e21e9c05a86c70ff21db42288a9b15f60e242fa86970e7e029c01e82f5157e294cc3d8249056e2b3c9848af127e62b9a053caf103d62abc54d8a8506a6114457d82fd0a8e294c354817902fa1eccb8986c70552097c06481f107561a5c1c4876d0ff23bf405a8d2715ce176c56780a729de0fd43a789590a7a32847b98f7683d707ac1b082a902f205f46f241eb84a607c41cc8b010d8207aa0bcc0b507a20fd41ce8aaf01fe05e41ca85dd159e1ddc5808af103e227543a69205126e2afc95689e287a30e7455780ff072a1ddc5808af103e20f5c058439d82f203fc1ca85dd159e2bc405a81f10f660e7418689e112b2294c4ca83f4873b03fc1ca8777160205e454d87650bba2b3c35f8a8524962a6c0f8887705fa1d0c1d5888e872b05e41ca8a9b2e262c041ee81f10eca1dc41ce853d308625dc08c8a850e860eaca20929d0f750e7654d971316020f740f88af1016a02c41fa4395ae262c0455781f12ef62a6a1c4c1fb040648bc57e434d869a03fa1a0c325032e27aa176c2ed04b61ad4d31829f012e07a40284321847216aa18dd931010e04ca148c77d066d0a2e356820a84ff0c342ba425195aa50cc58341f1816a2bfa08dc11b160900ee5558a97060a0f4413f8aed073209445778ae5174600ec3b687f908a249fcb8881f084ff2aac1288aef051609fc2a8428b84a22bbcb898dcd0e961db43d88aab072a0a2454b8031149e0f0c12686210cce14c488b8ae484a32aac1458a4f049a09444db8dcd15d60e4435c8897152d0a2e555825105221b243d783d7136e37344ba87fb1b7e2bac1c8828b144a4b4c540876124262ba45088dcf129a1a643a3855111c656bca0e815284a32bb41288aaa85230a441eb83610d4a2b2c6df87fb136e293c67f8aeb0bee1d8418d8a25260e2b948a98ad88637093456586a10fb10a461b087af0faa2a0414885510d961fec6738dcd07860a2c4ee94151abe56bc66c865d0b76054a148c5eb15dd09fe13f8a8107262a5c1a98df3136e2baa13fc7f706c21a941549907149e33fc1728a971bd255a457542798712150a12ec3dd152d0946bbd8a968477))))) (q (q (q (ReplayFast.packedGroup 6 0x26acca98077118a02d42d08fe518d2246c0358e2900c2037401780a0816b067c28285e91c52680c05a40d7b4ea00dc0cf809b019e304cca9807701ae036c030805901be15c489880d281bf179c3f29a0301fe05446a840dd884a112206dd1ad323a1e7206bc4f90bc9026e01b9a750117067c3f386e6805f11dc017813901e200d4c7580dd1dfe026c4188d0901165b8a069c1731e9100dec758037184e034c2078f3881a708d4acd40cfb0ae63ac4d580cd9a0a03163bd85128117089c115808b001a1e2a054c7270e62167a01bc03731d634241988f3901520d0c61340a9818a00dcc75833901160cc479c8227065626ac05480772c322564ab240a982fa0c6405440c5806e63ac1988f390672022c113831927de1d6c03b8345015303c4b5740378506562cc7589ab0eb601dc01b806100b205240a380a918263ce408a8345103e1d3c062860b0b6204949b285050366123cd568506818b2d0c2b89a75018a4a04b2640c5881e42fa01bd58b00ee03c468480370eb626ac1419857022e043c07d80f90152032c07280e3118a1e2c10f88c11e7204e41a2811d132620c441596e32be2304c2b180a0815303e407d801d1356562c141985701820aa4460807701e21d6c68482831e720d14ab18b291066216ca50840903860edc3fd8b4a814305cc7a3408b82e63cb203bc1731e4501b63b88c6480d71cac29e833480d33edc80e8571203501360f880a6809706c4053401180ee004469590b0802301dc00880a1214100462d390b900d2004403b8549009a3f4409b842f08f2012c82680e700d601b483f8147011629cc24690a525e215c420f8e572d8e3fdc25894da811742ec1148223202a40c41998fa080d3037406790ab1f2213e4034406d8022039c758822f044e088485d901520620a340e282c317de468a025c0db00d608ac025907e80d7169c00880770a9242e40268fd1026e00d47589643106201ac97890b72e563fdc55d80f102fe1214b2e90a480d701347e88137006a590c472884708f200bc04881bb214a05f476d99b6809708b4112821f202a40c4199804b2319004603b90b9009a3f4409b80351e7e035485b85610ace15a485890a100224bc40368ff709a603c40bf806b0152031401980cd214a5974416883118da590c173808a819b36242ae40c5815201dc85b856100224bc48588567214211e479f80d50a9242e40268fd1026e00d407580c50ae2429427984850dea118c280852f2176107483f84b1045e65d2062c0a91e7e01b47fb806b009a3f440bf80f109a63bfc416883902b60d8401d40a980da3fdc0268fd100ee42dc2b090b10ace428423c8549026e15bca2b8efe80db01dc85b856100224bc42b390a1216215a479f8549217201347e88eb101ee142c7c899b7015203340628031032e4274208904d01d61bd403690a5090a1a2c463852f0d4e1b8c3818385172103360268fd1026e0332054c04d1fa213ccb7b80a8819b01347e889fd0bca065c84e8bab24ee1574852806d0dea16d40198177206103160da80108153138427996ab0a324292008d0b9009a004425880a90a16029ccdb807501fd02a626980a6802342dc79f804d1fa204dc00898071fed004603b85612162159c85084790a9242e40268fd1026e142c05399b7085615bcb63801111bd02862b390b6810f124403d4077aa8642da034ceb101b60354067904d1e7e3e44b4f9601097e133415e404da17255947588069009a040478990b6809b03d42c785971d6201dc026856f0b0a42c42ca90a508e601a43df8549028205f40ce89c3213a4bc485b84111e264134209879880ef037406a80cf21563cfc8cf8f9080d3050407a812b033a153a026ceb127de5864ac58191033634ac3a884d30b223e4485880cf027e42dc2b3804d0ab64284017956500d2165c472832d0cce493480a8327044e41fa036d0a1115200d485d90a10ae204ec23a859900da413423a802b3542232431186250c82138481894532c8a03347c8406d88ea00ac06b823a80d342dc2b790b1009a16cc9788c3d0996697a026ceb108da11f455d90aa809742ec758862f0675011e74d8e191d29010e54f8aa3148a1ae404340158c1a2c2a004c1c7050a66fa000c00100123a1c021818b1d3900060048e871b0a17dc0008e97002a25f42b1876f142d005600a8001018a3a5a00ace9100ee37746fe80f102fe00546de806d008d00566fe801500ce01ac6cb80e100120134743401580ee37740bf80f100123a1c01a85fb0bf21c543ff87fd002a20b440c883d040e012c6cb80e100e20136b608e9c809705cc6ae961f02b65b6c0ae404781a6002474380771bba00d402585fb0bf21ffc023882d09c2138c08f8e8b0ade4dba023c5fb0bf24ca2000c0771bba00040bf81851bfa36f42858ea280033a442f780dd08fa01dc6ee8035009603fc021804717ca06242d988e71bfa028447280012f5e49341aa8e66808f169c0048e8700ee37746c2856f0ae23a2c241842124a63e1c88494d52d0e1c1c30f86190c39010e00481611d0d002600480431d2e17d42fc8479008d010e2fa85f90012010c753847b008f10dc2a484350962174c74e40438f223ab2004c0771bba22ac451885b13ae0024236804d08f211dc23d846f1d2e3a447538e8b0086393c02380e501d236f46cb818528ca5aac15482ad09c2) (q (ReplayFast.packedGroup 6 0x43e54180e3150214dc06b8a8d0202047c2a881231516173c53d930123fa25240874123822629e406b8a8d1506038c540853702021d8c9c089370f6a4e842eb828b150d047e06b8a8d1506038c540853702021d8c9c089370d824d548f6849d129a29ec93285cf15164e84543931726322a2431f92b114ed044e06b8a8d1506029c08982771515044e0898a7b0202173c06a41178b521d8c8ac8d5b11ae19acc8d41139506035c54680e3150214dc9809207129e49d453b40e39506035c54681130bba00c406e80e314f205ac47d81b31515038e08985dd0062035c5468101022e2a2c2eb84a5164e15440719428822f037408985dd02022a0c06b8a8d0b9e084453d814d29fa29da08ac1b10061044eac5984301b9040606b8a8d0202043ecca8a768203038c6738a8a81c725244018a83220a4e848f28a7f150e54fc53d40d78ff24c2c06b960b0aa1035e06b8a812616658453e8a7701c62a2410199db1505038e985996114fa1b0c53b80d724ee0fec53c8a8304a6038c7808a7a81c71eb406b8a81260623cc9039269102a495c54383912eb62cea01fc6a7007d037606a8a7f01ae2a345418a8b35224dfa06bc6c70ff2472498540d594fe029c6738dcd01ae0374b8980d50bb600c454181f90ba629f429a8a7907865fa406fc9dd0aa1037606b89b7151229fc546876101b629f48a98a8281b71fec3b88dcd00364b5c4db8ce70e96174c4ba81af2f1207341e140d7936e2a243fd8dcd0e9629fc0538a810b521d9c06b8a8d03621ae401887d707b6252c28b88ad11b226e453e86c9035e113453d932b150d035e6e68ce714fe029cb8980d503f2174c2f28975078503563fb9961125a29f45408a7715061dac2d48cdf136e2a22069c9011545031e06386c90d75033e39f99b2806f40d482882ad1f2900be0178036819b1d4410e40c38eca621a00cc4b10031030667f8a20817b1ec453840b58e660f12035c72300d502863b684b8813b272405e409b87ba2272048c659067d022e353839681131ecc18a408782fe081a03dc72526f901de3d581e680e325d43864063850e2f1a027c5bf0b82014201bca8f15420e8c522402f805e0e94ccb402f97620ee4641401da72e130a006cefd1b120e82001c003005e1cdc0068ebf2cda007414784111cbd00be1418003003a59b4006828f1a39005e20a80170e761e24098401d800659b40069481003a1cdcd4087b11c123afc7508bf107c668aa012c0f31d7d00761418751000659b400694812d3e1ad40389a73003a00bc0d28037017e009436a8b1f094e013c014876d0d25013e9ca82c12edd0096001966d001a520400e803734e6178c3a8966d2d3e03840128771142e0cdccb4864b1266318c0e5845a804b043429e802505d900decd280f2805f1d44b3680e12d3e55940a0961900d6009417696012cca03ca012c0630b6e111a00ecffb02ea426a006c0032cda01c407080250506067c0cc97ad003a1004001969f001a0094b3682830d6a0b14167802f053e0ccc0ba9988805f000c00680252d3e067c0cc802f017e1ca4d3f82c505a20a0cb36826f10d240ec01b8fbd08320cc47e2403785060c64d498137006e4034832979120b100de1418319006e525c1988419202100de425882b02263bfa017c003004a59b41419a73051e0cc45ec402590361cda00ed9611a9500360018e090e6e067c8034003805e000c0be828331d60ce41988fe91fe604f40069953033e3ec40da800708323fbc071856f044e0c6400e81231066222c1ac401d868e3fb4c2983bb2e2656d2006c02f00060a0cc7583311fe6103c7fd4003800600bcc75800d06623fcc20c8fef01c60b04060801f2bad000e01798eb001a0cc47f983391fd20c647938e0927de3ec409b80351fda000c8028829003a1384045802508da11c423b90011ffe1084b434025844e0354015804f2a4e23340da80890a3900760de8fb1068e089c06a8137006a0094801801d08e211dc8008fff0b0e4dba012ce09010d000e7d88fed068e089c79380d5026e00d4001802520064c341548889294100960de822708fa007610293cb055249cc7f740039e4e03547d884e1000600da006c02f1e4e0354c7593ef1f6200ac0128021003a463408781151fe601840a48549200a003404d8fed068e01dc9f78fb1026e00d403d90030bde2f2c048856f08c6400203dce0900f5026e0178025003a46347f9801f2bae10643c5407789c201dc001900309ea4002006c221044e08ac7f68fe9001a3fba012c02f1e4e03549f78fb1005600948c6810f022a3fcc02c81490a92030c0609005013608841158fed05823fba04dc0770117400c27c900680ef17bc0488037a00214148034025805e38249f7802501f603e403b96d1200600dc80285ef01363ffc07f875b0116226c09096e92df1026e01780772da2400c01b90050bde3c9c06a8e0927de3ec4217809b0186016408b809d1135026e2708505200215c42594037805e00da03bc02f200d00de804802f31d63824066402f806e63ac4d5995300ee00bc0a383311a9a463400e80fb01f21edc63d88c1235a226c2b683712b361dbc2e6821b2d5a43d46098549050626ac4ac964701a65b44d018b69012100be4d58037019e026cd3a819f01ae00bc2c58061091646b49b28794805f035c2b79a75006e067c04d8f39019e) (ReplayFast.packedGroup 6 0x1dfc2894159829205b20a8c0eb2add053e39b8f68828f0f5c52341418792004209fc861160904ee69a83dd08a904de2a8860107b22a8a09ac72712b21db40b6412b8a465cca006c7b12e2626dc0064125850601ba026c04d3209048e2eb816c824317640b6411f80f26a9a08bc74f0cce155c3cf41138d4e1362080c14923222eaca718d1681bb00d4cc740c38d520a9201fc327024100560618a5b000200fc2288014807f1ec43fc8086802b005452580010186296c01f8a5914aa1cfc3e9953d149e1ec43fc85808187030c067d53f14a9030e00080150c0a339c52c87d30e7e563c90193a1149e292c49b92612202495452b408790de60fa00aca5100021a9c04384a50a4660fc91b808515e6005457c8ce715ee1cfc9c59a25126e154488091550416192455640898bda21ba043c001010e339c57b408794a21a7c566801515f21afc1e983af155a1ecc043831b2a7e256457980cf15c9021e528806f0e86030c54c401594a2000401f8af7002a0ebc06e403f8eaa622200ac3c9007a0f32000c5cf00022bdc528808715f22a6448c83af126e45544808aad0ff200f41e68010800300fc0438aa3007e021c0008361002a04cc3d9808914b62564577876b0a6e26244c587ab014e246449b92331cde2484a9f84a309422c1439f93c9102e0c24069c1b1327500fe01f80158b9e0f3400a80891df6037200ac5cf01123bec0378743010e296c00a893d10f254fc58281d72f49022600085cf010e2c2c95592c0807f00f4000400d807e1792000c001007614dc2e7800d156a296412680890062445c5504089810e173c0068b0b0eda000401d8a590f56658456a849f326e23bca9f87f916065c44ccd85508003173c00680871616000456a9961258100062e78a21093e14f42e7800d156a2964126808716161ec400086950d362c0c363875908864c648969427158607dc0e482fb06520c4402b8089002219a401886f11bee60ac14c4001956a29640008aa08113496493c94128003127c000803124b249e41f34001b05615443618a6707920002006c0890e9e044c3b885b901a61ec43fc800d2e25034e08080870b9e2f4452d953f160a4ab449b915501a5044e0808089010e173c01d811317a2296c56b869f173d044e01d8537022624dc91992e714960e8c1e480dc82272884a4392ad021f114452a41018112021c2e78a47156e2a9c080803b143a64da080c76d0f62112c52385490ade14f456180b702660ed41e580dd8ff20042044c0872a7e1f4c0448a5b148e658429280308113022454785cf010e54fc06e873f01120e8c7158937246645548b6803132c22a8a06ecb0515625bbccb0824d006205548b89840811354fc0438089160a2ac4cb0827500610226043873f052a5fe455b4087810e03740808089148e1a7ca9f8ab10e7e0f744fd4089821e040406e80892a7e1f4c0898a54811354fc06e8101021e1a7c089920315a2022457483af01a902263d9874f0ee251bc4ac8089062600a4135899682271d9439f89fb222a17fc1f9814d06ce00c2087c1010eca03740438aad14a2043c1d7916e821f1ecc36086b90d7e154457a8acd0d4e4652080ca9901ba04042a8810f0f6629143848a932a7e2a7439f93a12b1e24dc54b910112b2495418986cf153d043e0438a8e8203021c54780dd0f660994522869f2406265c54940dd8b9e021c55a80dd0b9e021c55a8a5915ee029c0809443129625343d48551021e2bb429b997b15aa54fc5818aa1022618d4037411390d6147c583876f12ee0f54c0f410f8b9e021c52c8101156a2bdc0539443129a499447187b3096215242b7853d0ee225645508977062601bc0ac8b030d36446ca1885330c7e59a41bf82508203173c0438ab50b9e03742ff8aa081bb1a9c3d985cf15ee082c365849b15aa25643094087814e173c0438af714b2037408094431292448cbaf8aa08203173c043861681c7510c4a491231922481c1f740dd8b9e5efa043c3610b9e021c51080d787d20c143b2930e810f021c1b085cf153223ec0188a93148a00bc1d9948701aa24dc01d910108c2495454f40d58ec614dc9c089370f7a197c3319354810f173cbbd8a9906c200bc900406f81ae2a34541808714fa01bc53f9a9122a501be05380dd01aa019453c80d7151a2a0c0438a7d093e256c4ae8ce7136e37341e185cf15120e44ce3826f24b229ec2fb806e81bb03540328a7901ae2a34541808714fa127c4db8dcd15120e441eb99c70b8a1d8438c974e81ab035c5468a83010e29f4545920513e6480c0808a7a80cb043c0328a8b32be019406a8a8a80cb043c07185510f66021c53e8a8301ae2a34593806513e62a044ac80dc821f021c53d8a7d1506035c546810f150203743b8920506e62a2a087c087150629f424f80d732ce2a32071c08714fa2a0c06b8a8d01c62a2c087920514f5043e541808714fa035c54680e31516127c35f9355240604065408697150e54fc06e40e381ae2a341f082a9010e29f45418201246221ac4a491fd2532548c0a68239064200c4a1f8a42810f2a0c06b8a8d12b6257408080a701c62a043b18537270223dc0898a79021e29fc2ea85d30b52045c35885f108e2082c0d881b9036e154436083e1310662b49aa8c911296128c25088dd11064894078815b327620ec4178811010e07f41aa83073039))) (q (ReplayFast.packedGroup 6 0x178c284819731e9037e02483bf0782036c0b582830076001c762825b0d661ebc84192d1079e064c0c787c701f21dbc3bd834101be302497240dfa0de1b5c06f841902e903e606d83bf02d60f04092817f0092420c03d83cf050600ec762814d0e961acc3d78c1d0cce1adc36886d70a6211ac0ef8fbf039a5ce455688eb154d01ee1df83c101b61ebc396807a81cb2be42f58aac81b737340eb83192b1605fc02486b301ca179c2f180db09ee13bc295840c81b705fc1df81c7014e075406d813b1a3635a420040db82fe012407285e7077e075c18c958b038e029c0ea87c701b661f469b832481b705fc02485e702fa178c053831904de1ebc0cf81730552635c4dd86d701b612ac25684fd052632fc6608029088203e407d8e7d042905ce0bf840081cb0efc0e380a703aa061c07289eb0f8e43a2072c1c703ae0c64ac5817301ca06940bf87fb08025a744ee892e83af071c6df806e83ab1feca1195a72b3a137a0e3c7fb2846069e141818682ff01243b687f5320e069c14187ef140205fcb8941a794021fd4b89828903023bf41e79713051215444db86c7320e01bc0248a010076029c3fa84df034e071c05085cf0c7e0744b318aa50c662a9a0e8c893112a4994903993704cd069e5568a9915ea0d4c0d341c78f5614dc0e382ff2cc6341c4488895053a481c94c8ad2838f2aa45598a8f0e920a020c5c3870545036e06d88b71749036e7a785ef345d012606d818b2eb236fc024980d038e0c744db8464838f1acc3fd8c8e8317062c024872d0e72168400d8dcc831736fc0e3818681bf450c4f540db830e36fc2ee80db038e610a06dcdbf01b637d40c3404981be36fc35987f50c5265bc647801b06f2090c0c385df271e30a402487a281bf1ebc4ac8dbf0f5e061c14181250afe037c57c81450e961dc43a486670a621fecbac89dd031606ec55683570ec219c206fcdbf0506037c3b8811b82361fecad040df9b7e0a0c09280df2eb2074206fc39305fe0dbc06f41d1955226dc06d8ab3340a2a9a00fd7ad02ca151200bc027003e005a0e6cad71612114c57741cb860a080c35e91d883930c640c641c78ff63734352874b0ee2006c6478c930f3107161f4975f224a23f20e1c5f70d7258da0ddc391286e09ca0c6c7f70f5e1d2c3b6818c83731a8433641b385fe279a0d5c3ad074e01ba0cdc6cb1a59062e4db8af483130f8c6b041878246012e025834c830b0cdc647417f85120ffa0a0ca21028104060d1914b134100de080803682f30cbc8fb81d082eb29bc7e341739ece068c01841618ea20ac20aec7510646199a0adc5d700021752094c32702525eba00ac015149904d684c81751ff1048e0d5834c824332a40da8a9c81ff1b64372866881db018c07f830d0e021ecc0ad806301fe1f048d7830d071a04d40ae977d01da0c343a887b30ee225643f181211b5d03b603180ff02ba1bfc353977d349e1f04186838d2aaa048c0bc876d019a142c07641238dfe1a9cb898122826b1c04325865b0326063c0cb85930269057603180ff0e02192c32d830d0f820e348d786c902c257240c78197026b1e8c0ae40ff80c605fc0c28187031217f48d780ff2b92065c697815c81ff06140c38063031217f48d785210cfa05fc08695652aaa0c340b987510cfe04d402784cf05f21db4bcd817921d261ec7c780fe826b018c0c486f90d4e0614aaa830d0ea2062c3cc85d70269062e1798063031217f48d78185030e1ecc18685132d2a1db4203819721e906260c281870f660434085817f00c60c3437486dd08ba19541798189235e19e4b89840702b605720c4c30d0f660f540ea8c7b0679061e031830d0f660e3418186870bfa31ec48e81d50679061618680630f6606141c686870bfa24740ea8445067906160bf830d02e6018c3a887b301ee68e4a6e97af00b2504408382cd197205e40ae816882ff0c343a887b30ee2256433382b90cb2355a0bcc9070bcd05de3d98f2f01ca273406341218f6605a448a8b5f2bb22722080c2af1ef60aac7c1406382021d440bb806100b20d7408380630a2a1bc4cb441078ff258aa031c10102ee04346e680630a460482031c17706ba041c186833d020205e40f1806328221b7c2578a0480c71aa40bb835d061a0cf43d986db0dea018c42e417980be1ecc0bc86db0dea1bc432a81f3038e28145fd816c82f3017c3d994110dd628140b6826d098e09a49fd417782ee0d6c08087510cba65a4186817302f261cc0a88c9482f305dc1ad81010ea21974cb487a10ff237340914177861a1ecc0bb89590ee21ecc3ca417782ee5c4c2628dcd0202048a0bbc17700a2149c0a841778a5205462f187a51df904061868149020205cc249410182ee0c343c1833d0ef63c943b8877f0eda05440a4810109226824c6e838d01ee5724203992b05b615ec03c8ca71dc64a4c0f085c32d760b4a0bbc30d0f66144a0a8c30d0f664e748d797750a261e0c3bf877b067a0544d044101861a1ecc0bb939d235e4f8c135851329ce1dfc484877b34121e0c080417782ee0e0c248814902f21aa40f6911f054607a40f541798f660c34289979b0ef61e0c0b08151067905debcd8491061a1d443d9838d2a321a4413581490cb2144c6c8810b0ac65d2c25b8eb50afa068ca78855c82e708fcb424161861a1ecc289878321d90576874800682b7) (q (ReplayFast.packedGroup 6 0x14e429d80d2801b002402482df15525e040e28a9480131fec00486b10a9200143d7800d00761dc40c2400d8026002435895390e961f3c0258549000a26dc0fc81af001a2bbc5659a0515d5003600486b12a721d2c3e789b7009606bc009806f014e0034ac08a93340a2a7a009c0090d6254e4037874b0f9e0014572877100361e6454c863f25ae240c579400d80121ac4a9c806f0a921dc40e4811a801315242bf40058ff6002407d800480131fec002856f0092002436586c50d921b1cba185510bc611a41f081cd21c1002600283cf1dfa1a9400486f901d600141e7813702760bc44e698b319ce26dc25e92e30ba6013c3d09341063a050c46383f0801318fc00283cf00923bf432a843d3166019400680090aa100361f0813f14b5002600283cf316601941b080090a6e1eac77e89b70d4a273424c85c511de23b40ef88e300262a8c006999880270f7420b400d809262cc032836528620482004c3cf1dfa356457c4005814e15bc02487af001a004c528802d15f21d8c3ed89510d4a227c3fd90cd0bc61b2400285a70b5205146e693070722623c00482e308360d4468d86f50f41002636486fb10b25aa40048d24800b00b42b7800d0ff643342f186c90d4a431c00280330df61e5c75e40058ff600340538013005a2be486380490ade43342f186c90ec61f6c4a78807129a21ac3528a510f5e06dc00a85512f6a1b044d28ce7136e4ae414d8af50b8617c47a181ff0a92157c00290bc802b00b42b7800d0ff643342f3817d0bc60bc417980bf1f2e0054673804f0ba500b60068efc802b1b5c27080490f5e12c435894d3013a66e2009c01306c21a9400680a70ade01243fd8ce7136e3bf40d880c10062005452d8b0915462404449889510d6481c28f9303326e15445638ad7017e00040448523248e04aca6a9836802b14dc3b18c910fb6671c6c788d51292248489186730cd6495c5228a9100ee000454a4013801a01240098a47002a15444db8efd15662adc3b083a904062a3a00ac6cb002600342b787fb136e3bf45598ab7008a1ae45539355219a126424e85e7154a02fc2918a0b248d004e673800d1b9a1f1c00990cd0a6e029c0a685c711de5b9c1be800d0ade005477e86a5139a1f1c05387af0bc6179c95c899709de327c2e985c11a35005602485511dfa296c2f18249136e01c458481b9158d004e6e687c7001a15bccde8013071e09949138efd0ade178c2f3814b00e2174a009c6a50e5a02d44888a5e801f0054524400d801a1d8c05387db129a218c00985371922237401a920700921fec03d85c506c219cc33186a5001e03040164035807200d42bc402d805a00ac13e8954801f0124053800d0ff601ec1b0801306be055c64892070a6e171425184a10ce606dcc9b818702fa1d8c3ed894922464c0c46e87d50f5e1a94060925706d20c2c3ff882d023a15e4227840115262a44c28800f025501ee3fd8013014e003464892070a6e171425184a10cde1264c9b835f030e1d8c3ed894b2606237446a856f00921ebc03d8aa5154e1ac492392bf0d9226dc12082bb01de0be203dc14d02fa14dc053946d047201942d492250e924e1c2bb80f126660c04c9d407783ca0e6a009c00d0ec61f6c4a49123129a21ac0248a511b9a0e44009818707ee2ab454c824d24ad004e02489b715ea29442a8851f153100360068af92e26003457c807705c6004c2a88dcd136e0e4457a804b07f62ab46f48a9880ef1f940248a51002608f42a84013814e0ff408a400d80f60034009814d0ff6012452d855105ca09244db8b09080251b4032864d1545004e024807b001a296c0538013156e2a8c3b589011122225446c920726062b1c3fd930715c664dc8ac8ad7089e52d4095401387ee061a006c7f501b615bc03b83fd00620554009800d011901de06d80490d4a0304363855101be658405087511a721db44db84a9013201dc54798a1154d028602489c080ef1544aa3871724be291454981210d861a6c03b4099936e1b1c35285370ade1ebc44a81d1240e18fc2e2837901421bec37c849922b65fdc04c40df87fe036e0a687f728da063203dc5370092171c479926900f6036c52d93af156d036e29b85c711e649a4477818732c20ff42a8886b0f56012435287f701825f7c5238a8f154e147c24f86c31566666c4d28647156101ee03d86a50fee54e40c6407b814e14dc2e3807b0aa223bc435804914b62a8c28f840a80f70fdc08a40498ff601ec06d814d02fe0124a1195a7037605ac09282830076154407298ad356214dc0d98ab680f703f403d80db01be1ebc3fd80f9020a31ecad740f981f205cc06d83f70d661ebc3658b9081fb03e40b983f701be036c3a586b30f5e512c3be8c1d164603f20b9c0f901be036c3a586b30f5e05ac9dc944d169205a415f807301fb0b1ca0c40f9830e0a2407c87fb219a03ee208803281f31ebc3598dcd077e0f0406d950f05123b1407d8049000e037c3a580f9035266acd2682bd34d62d24975878309be12f487440f985d60f0448980df9b9a036c35987af077e037c07c82c705ad03e61df80df05d603e41e080db02d603f4164958b035103f606d86b30f5e0b5a07dc6d7017e095407e40f981b6543c0b5825b02fe1d2c02486b30f5e178c0cb86d7238e5b2c60e40df81b60efc0b5825b02fe012435987af01be) (ReplayFast.packedGroup 6 0x63c4a6f98df0806067c64a8793035d00b635482ef04b60a7c0f487512eaa192c6db85f3090a03a4264963900a1004e09d80b704a6004c06d81150d821d9490e8305112e25344a5886b1106072c1598d8d01f5004e05b80130732497c934894312a24ab4a10921d15c62c14a9f9447158d004e05b834915460dac0e181b90d3a24dc54894212a7e2a52008c03300221aa408280132e263bf43638551016e06041ff811501f2177c016803b0ea2221c07d864b1e024d9cb8f4013ae263bf41e784510aa202dc1cc818107fe177c01d816b02422bcc568925f0a6e004a0b5c3990d2e1cfcbb4817b15320e2c5494011820a154405b83e50d5205ac1cc801100e24b640e18b052ed22a8a0e1c39904a60dac3608697112e04820b5c25301b604543608765243a225c4a6894b10d6220c8de81cb01f504162f686cb00661aa41778d69134e096c0db918518125d54038832f1e4a449cc6f98f111964b4205bc0b7014d03263b7850d0f3502de05b81c3156e1ec4225876d2e261fe42ed85e1006624a40b580310d52091205bc1c3156e04140e380b70e7e03220e3c1050d2e03262288ab0816f2a9c0e381c3156e1db43d8844b020a2ab498895892a7a2aa4298803b016e5c4c3fc80c90b720c6476685a11b1216320e3caa703862adc08284512e262ac42ef8aad0d2e1cfca9e803a838704140e18aa503922a9c0e38aad126e479424e923324aa248455992610075072608281c3154a1a740e886bf0fae25344a488bd100612d4679842f12122ac20e3c10503862a9498d8cf3288e1d0c558806f25b201120e1c1c3020a54fc558869703a207240e341d1820a1d8c3b0803b15664984553920315590726556810503922ac439f93a12b1e24dc01d910124aa10b20e4d53f0385071e0e18105154e1afc3eb894910064e84a9f8ab083870414554862b0fe506ee8e08949073e52b492e91288373094c1f686c1298d06360c69337071d06de36586a904b635a46048152802f1ecc1dd8016836730242f941b195c6256457741af8d4e135437e41a983522be20d6cfe1278243aa0d4c1b51acd066e33d868f054204da0c7c7b10eda20a20c6c265273d06264bb853d01d5056e2528048813b17bc75d408d826e01144d940898a4e0faa03bc005013a023403b91d101110006000815a80a70004029418580022cea0bfc00119e905d6000928a82e700045e9415d80024ad20aac00118cd052e000987a828f0004c6d4143800266a20a0c001258104fe0008982826f00041e4412b80023092092c0011a4104760008af68237000452c411580022a82087c00115d904160008ab481fb000457040fb80022c1a07cc00115a903c60008ac481df00044c240eb80021752072c0011835038e0008cac81bf00046be40db80022c2a069c0011805033e0008ce88183000469840b5800230b2050c001186902760008bf6813300042e8408d80022f8a044c00117ad01ee0008bea80ef00045f9407180020f1a02ec47f09022daa024c0010bad01160008a20807300041e6402f8006455a002cbbd00022f040178039126e48cc0028bba805f000452283b1178100160228bb5005e1b1c52280050c6e64d458792211761011601785a5000900be5dd800117862f040228b0f009224dc0178bb7220a54ac4a4865f223900be000802e809300045e08b0f24665db45224045800201145db802f97862f040178bb900922ed49308bbf24aa25248f2880317664e84067404980022f0490192050fa654fc5d9404580022f0c5e0802f177244149bf89490ec2510c5df83cf24c236dc5da845f24020e4413c8277176100be5e18045161e2eec000876317824dfcac780d5176e1cfc1c88a55121254fc21f8bb326be0f3c13c802e808b00045e18763178205f45dd937f2b1e2edc39f8a552a7e2ecc0c4935e800b2eec5dc8049176600140228bb4809300045e093130e7e043a002c7b10d4e129429187f91dfa181c0cd8004808b00045dc8bc108a21f4c090873f2a7a2eea01cd4872742511ca108a55176654fc5db4035877603b2019c001028100b6000828300de0f1c0088b3b345100663d9830d12b25eb400c8007000206d40ad40058d4e1b24002401980025eb4091815a802b27dc0c3400d8ee2006c066400980b201741e780f30d9612ecc5f40018002061a002d2bf01de06b2000c0051b9a1fec35280010662323a000c9f7000100160d380018012000405387f7125a0452000c001000a01245274009800200140248a4f0002012452880a7001a000402487af001229344ac862100920004526853d0ee21d2c6e680490786321c11c4009801200040248771002a051c52385351922481c2e286730cd629142c18896802b00040248a452b0201bc1de827e801b00240008049014e294401883e31922481c00696c52532038c5248a4b148e1ac41058070801b012400081d914990026000804914b500060008009000a01243d7800d15b2051416f8aa915c61dd43a587f532de542456483c300da057454a85311202004e93c92e6801b004c00681c900dd004e000800503b22bba006c00d00021ebc0028aef0c422562006c755000a003401d83bd1a71003631086cc800300040ec800c800300340538005009200ec4b6896f15ca0d844db8ce715d6000492a8a25129a252435081c323fa093c12593010032)))) (q (q (ReplayFast.packedGroup 6 0x32c9b284890caa0b72065c7710b722564485874f02be63f4940973b245e18b2009c0130246002a05fc00533d2220440193d6816b1a242f3402380464aac3d981c1061a1724617800712b22ffc61182d90eca4dfa01ac30d0f6600d44f083bb00c603144d940a18a4661cc89f97bc8047008c4fb8550811f1dbc32581168047070418b80a100460c343a887b30ee2256405a808f025603940da804e817327bc7a740b7aec207d2010c6b5004102563c680b68043008404a40b78f021372056c1611999028ecb087f0813b1e9c4a58949124e200c33087b8810b5704c5791f719f6085a038c057164d01ae3b683fb179901961ee894b12a2220c44f981d083607ec171923e809f14d4b628c9101e2481c4cb92e701f1010e1d280d6807700142b59ab68023456c0084039809200e4353817d2ec2578c07b816929b2015c039826d0ace136201cc17d1f4e310c03c922a80631d44083401f826e25dc01c40138506002a007d53f0289001601d83ab075e0ec41c88065002600c4bcd855100860fec00281ef001e06a454c8af333ea4872007c03b07560ec403280130062001400b81ef07220ebc02183fb073204cc007838d029a007c5778b051cde46fc9d0401f80760eac1d88065002600c40028017075e010c1c883990266003c1c6814d079e2e2c9f04017803e1dc400b400587220ec401d83ab00ca004c01883af00860fec1cc8133001e0e340a683cf2f3615443d98a51000a296c3b29471315a252452791f512b22932007c3b1002600c401d83af0756019402183fb07225e6c2a8825f04d209ac5288a5b0a8a1b045278c31330a003a021c3912f3615448d7953127c64e74135814d14a200142a283d9149e578477e8a5a80770ec4005402387ba034a009c17d030d0046bfb82f88017008c05b80110086036c00587270ee21dbc3bc803b022a004c07d92750aa225248918901023617cc02789a70a2e03e424c954e80a3018402c85bd0a29008e02180230d52002c393875f0ee21dbc09d80130aa2096c36582ef134e12640c3805122f2637cc7898e9014613fc0cf80690a2e3024baa8071065e3efc0e684e70c4d01a617786cb1ad21de4b9840518d96096c39386a9036e054c3bc81b280871db40054023808604dc05b8399004604ec0284023879e02dc021800b0ede008a028c0012135010e3fc8032805b03ac750400b80221fe405b813b017200b4021800b06922a8c54f8e1d0376048496c806e801702e405b800b01ae0e6405b400b816e0c1400887f9017200b40058043002615440a18b0915ae1da4028893722aa495cbec866504b2095c034931115f101a600887f90026154405c802d0016010c028893f117a2b5c4c589890286096c17786a9016e2b8c0348ac72a7e2c140d493c9173e055c29c803b0ffa16e4451806b053e074c2a584330c2101ae3a780110ff202e4016804300261544038817f012e0cc4086845d0f3d01a60539151010a05fcbaa405182864ab4a108b0515c638fc96c953f22f201c4a6f40438276008c05b400b805a02e400887f9027602dc0058023808a010c06b94b314b5002e01680110ff2004c2a8813b014e0bbc12d804f0cb61974378879100163bb40118403013a3ada011d8e9017e17748c598ee801700443fc8013005a013c3c987910de219743c2855104b60bbc13786cb014e269c4dd827b0092100ca5a817d31d245e42da98bb29ee054c81f80230cce01c4508831900b2032c03589eb29362e9401d8e391e2a0ba40058068809f154412d82ef0d5209bc365813b0be661cc024804f181222e4aef8152809f138475f8f091cbe100ca5a822d02fa372406882e9104e02b2016c0110ff2004c2a8864b1b6e013c17785f3020a05ac6db80110ff2004c2a8864b009e17cc24281dd017204ec05b81bb00de00b40bd854d01d2014426481490e3d05ee3a885f3090a096c35486cb134e3024213815308c60cbc305416b9b6e00443fc80130aa2192c02785f30a2e113c91781fb017204ec05b8143154605ac9308ad7035229a424f8ae30e9e16e43cf835102f6199432f9257324a13920bdc3052a5a553449e8711318505ae0a1803b02d62b5c9b78909160a1a5c5cf81a882d717cc177810589da61cc27989a700923c12027cdb700221fe40098551245e07ec0ee864b01721b2c09d80b7008a041452d8aa3049a1a7c48097f9060a224c448873d0e0a1cfc3a0886311060d2c5828ae306a224248a08707009e16e4294936e820b011405380b701ae09dc54c40b980221fe40098551027602dc06d81150eca0c1408294a50e36237444180b9245e07ecc0e99e906a201bc0b581c5023505ae32587510f3e169c6db844f00221fe406d8765005a182c01d85730a6e047205cc105022a00443fc80db0026154405380b701f61ae444b98c7048e046c0b5807100221fe405380130aa2041408a80b701b603ec35c98c702361d94182813b0e36220c3a880b903f61f7cc0e863f06a217cc3cf85170b4e0f6a05cc0110ff2004c2a8811501b602dc08286b9318e046c17788970ce61d94182813b0e364754a5292710d9663c4bb798df0806028c05f80b90332067c07c84eb037e113c130803a82d70bbc35486cb053e45e4c7894df31be100c0cf88652165041600887f90026154436580b7072201140c286a905de096c14f802d22f2) (q (ReplayFast.packedGroup 6 0x460ae810732d2178c00886c9053661ca01fc0030ace0a0c085810d0a921a9c258814702fa1974379865b0db22de422e864b061e010cc5d8057008203fca6b8097039e0114c5f819d128e38645f0403582ba03ac3d092cd08ba178c00880e7257500be00180eb0a92012435384b102ba051c3a88331064e135400e86671182256404a876d248e178a00ec7b30d061ec42f687930dfa011c02281430be656d41ab81351c323ada008c1730bc5000e00189f70069000e01a82830ee2000c2f6806b00a21e52001c771006a0a0c3a88011010a1a4c001853d0b7204349b2895904e20cb401f830f142a197432d8cbd29ae134403a808280071dc401a82830ea20214349817d005e0044b0c82910f2a285c00180dd179206840d1879f00c201642ee86f30db21bc432a864b197a012c00e8a111efe67ec281826f13c24b840f18401207e23c4154808b10e6526c026408b981e30ac86c404d9fde3ef4832804d20d5021601a828300221eccd39833102ea2f62035c5ed0b0100be00887b10ff200bc496834d27de053a017d565005e55943fc86c70f620044141806b01463bf41fe808512ca1aa43538087826e01d2042c76d0d8e1ec404280bd013d02163538f01137e0214043852d0175021e3a88693003a0334bb7834f142d004601a82830ea263ac198809b30ae00d414198eb06620cac19c89b10ea20044c1f8e3f010e178cd3a408780362564305804b0de2135a008c011006b4fbc017c02f06990046c758087006a0a0c19889b100061d4404d808f2c32068420083bb2f6a0cd43b880070022022c37986f53405022e60f87a10dee022a047c2830ea263ac19889b1010e026c01a832b011e45d4049409b831e041a049c003050604344d898eb010e09c4085812f034200d420083750662020c19c85e31a5210a43769856810f021c4fb408b8bde2312043c00313620a0cc75833101060ce471f8f390f1608ac78d832b0ea215bc00d860b04e201b43458c1f0de2556409e8f99118a3cac5fe96d68107068cb0c956501ea032a01ac035050501f63d9819a80ef02b4c4c406f8a7e03aa01cc10b0d6a040401c972700fa0a5c74240658d6a096c15a87350e5e5dbc0f18b9d2fdd013e08180b0809758647c3971b1fb1010e04980af010500eed43846509121e7a002c3ad000a01da007c00f008900d6bff817e801f269c200400b9986049464580431a4500060c3800b00020474000803501b6003c08d803b0aa21b041f09425129a21ac4d281fb022a147c025403b8002029c01d830d2f0e0fdc0a681152eea0994000803501b61ecc1ee94fd1922013c078920701fa2c9c24c93a304e2043a025d22f01f500ee0078001023606ac037803501b604541b6835305fa66542a8826507ee019201ac00102824aac005400f8016000400780db25560502007c0350002047412f87b3007608344e2899709fa03c46db80fb0ec21ae4053800f23f2043c4ac80fc8077000408e80f9093e1afc01a87d506c204fc07780a70bd2178c0be89e10ee247fc100811500de22343b2999507ba0d4c17e96772bb6252c9d289af01fa14e429d88791106053408c85b933d251a418f8c69072206f42279803327613ac0528550806b000408e80012e26036c053800f021e061c000971301b6005c08a806f0eca66541ee835305fa59dc4a580fd11064decc21400f84be1ecc000997b01f227144cb849901e24d5416586c107c61544bc6834c8003061c0078001014e00d4572825d0075003e0078001000a03545288919126e4404cca8a98801f002c12f80010f66003c02589c5132e5e3424c85510d8247b49aa8949157a200c00294468097000407280d51599003e00089f325d225240028803288e4ab4a108abd001e2bca01ac035153200043b283dd0096061c00587b3000a00d452880170ee201bc3a1809b017e0bf417181fb245e2bd4cf285a3242e080c04e8abd15e61544298808b2dd1012e0c380350002012c1ee8765123224dc880988333ca48c42a88af508c22b32025ca99006b00040538005007615ac90083dd12922a4c92a9261153d00060c3800b009602d401e8005014e00d452d8919126e48cc49f88630d3e1a9c18687b315f2000405b8aef173e248456b86730142021c4cb8ef90cb62de432a83d5123d02de4ac82312efe2b8a05ac00b25562b1c57c8005288e24dc919800b00960c343d99303276a06c2025c04b00de1d0c002800b25562a8c05a893d10f251a205ac06f000a4f5a039c6c70eda3042034d98d098900e601c805703c65fba01cc4d9041e19a2010c7b30ff200841bd8377016e5d8403493ef069a00e406385e680d30d340968787016a00e67eb8c0a804300e491580390f6600843bd87871a6500e6354825f0f660204039818a80431fe401085e702da1fe41a6825f0f66245402480eb04da00e41c080d700d2101a06bc74f0fc6199c2ac80571d9e044a010c7f904be1ecc3b880d7132e24542f481550042167206bc7f90ee20d3448a8049018e047c2ce40c78ee2097c3d985e914ea2714098945c816f0ddc1bd83bb0d52097c3d981770e6e035c34280e9018e4d2c02d8109016e627a074c2ef02a663c408491b680fb01f4278972681cb001407c40d784be1ecc4e289a7031902b634780ac81a70ddc03140d1830606941a640cb8ee216e4485874f02be) (ReplayFast.packedGroup 5 0x61c00f802d001214440cb8075026e05fc0128a74801300bc00180f702de020400f802d002204440c380130ea200243938731001616e49b29969091e4152005c01d030e040c2f18eec801300bc00180f702de020400f807900fe019c0088111003a061c0be80130ea200c4b5085e31ea242448718fe11f4600ac06c813900121dbc2b299f921ba002c05581ad10461dfc5e790f28013004c3a8800301ee0044088816f010201fc0178031003e00740048615182a030c0228a5c801300243ce40318ee24b342dc8008805f000c07b816f0102007c016807900fe0044088801d030e59f48bf992f0186011403a85111d42256452e402d8d4e136a00fc0032a1e03dc0088111002601243538040803b000cb8995d11df90046009810d01d60184009835d003a011409b801f029204343a88107030e00b400180592dea0564028996900221bc432a97cd00e900b635380993311007e00f86ed0dd2504200fc01d026e004c0228003021a00b4bda86cb05ad0076354801d00261d44001802f0de61b742f6801f0efe307200fc6a9003a00bc37985ed00061b744e4801300a21bd400f82ef01e603dc086804f01d60d040b3402f8d520074009835d0006052438f87a10dc20b5a00ec6a9003e004c1ae8751003a192c3b79638803f004c3a88073000500760a4818702fa004c1ae805f000600740cb819503224a2408680f3042e03ac619401d830e1aa400895650d52004c02c8003021a03dc00c80eb1e0a2e4200cc1870d961b2427d401180260d743a880030ee20144cb481270db202a460e400981fe1e7a001c187050600241938331000605743a88019002203ac3338549009219ec25884d500390046398855b066d002600182830012057401840098506000c00c815d0ea21e74141800301d6156c00c89770ace0434024801102ba1d44484879f0cba196c379845d0db21bc43258009294600bcab2890b00764b84013811308b6038404b98f9003e011404681f305b60cf412382fb0066038c06780df0182638c03d40338fa61ef449b915506d22acc675921719c900be0d180d10166100200cc283000603ac085804900220574393872d005e256400c9565020669340d1969d0802452c16a82cf00ca2fec136808c805f1cb43938283000603ac085804900221b1c029803d32c25594d2681a30fc20ff405184d3007200ca008c00305061d4402480eb02ba1a9c086802f020e00d400885230de265a42f14011800603ac141815d005e00642b3810d0a92012425880110e3e1a3422e8097026e0114023401180060a0c02486a701d60434017815d0ea2041c01a8019028e00445bc832b007d))) (q (q (ReplayFast.packedGroup 4 0xdf43bc876f02fa1ecc37086ed0dee19a44f590e5017246640ca819102a201740158f631e3a2e945e484e12d56208c408833920410046004800302da0df43d989970bc627ac37b9082801f1dec3bc877d0ee21dbc0028009030e4aac00187b301d60124007837d132e178c008802708d6420c00487b3132e09b435386e10cd21304ab2810d092e12ecc9440118012000c95587b306fa265c2f186a702c605940388057069e008c10c964f18be11a4ba18036801f1a9c00482792a6246bc03195370876280c63b40058012061c9558003061a1ecc1bb83f70326065c06980c50046003c3b78771000e05b44d98049258a0012007c00912ee051c0c380090006034c0cb8377079e0d040a590b280170024014854500de05b2004c00333fe000c07b80110222061c009875102de020403f80790012002c47c8cd51d9a006400786c90a52149c04489c50192021c4e7400f8012000c07b816f010201fc00588f919aa007c00881111d9a5a8400e81870bc66934200800f02fe297200cc003002203dc0b78081001201fc0058cd5022223e476696a10e060074655852d3256178c00c401f8026000cb4a804909aa1e82005c0030012004400987270e6217b437886f7001601dc0228ea12d2a01a4024400b867201f2004c00301ee05bc03c8081003a) (ReplayFast.packedGroup 3 0x2400381891016001c004830d000a003c3a88171000659f43054007801e0014004818700061d44003819502a22eb4011801330e601d40488db080271b240048bad061a1d443d986f10cb6192cc5792f71da2056c2874007800a001c3c99082800f061c0048007001e1d44009801f00321b1437e86a70092007200fc00901d6007604889ea803300240028187001e004c63b91af1946001c4bb800302ca0c343a8805500321e7c4f58179164e012200cc009001e25dc002855505ed004e0048751012200240318751002336c4001400f800a1df4007881f0012061c9558003000a1dc43be877b000e003c008978302da)) (q (ReplayFast.packedGroup 2 0x217c64a400780121ecc00283bb01da0c34062800300421fe400b812902d900160048003030e05941868751000a03b41be8377002a1514006806d0036016c6c481790d960bcc13140058012061c955800302c605943a88005001e25dc00386f300160244008400b80120c343d99531018a002a003c00f000a) (ReplayFast.packedGroup 1 0x2069c00487b300060c3400286a9273a0eec06980ed018a00843fc89e1002e0fdc0b680eb0092001cabb82e10082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41344 : (runProg 6 (evenMask 217) (s41344,get4 s41344 0) p41344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h74 h78 h91 h96 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s41344 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7379 u46 46),(R u1 Z5 1)⟩,⟨Z928,(R Z4627 u109 109),Z928,Z928⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5217 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6258,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3574,(R Z7701 u46 46),(R u65 Z219 65)⟩,⟨Z1104,(R Z4790 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1838 4),(R Z5425 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6532 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z4888 u78 78) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨(R u120 Z2910 120),(R Z6688 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4032 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1485,Z5016,Z1485,Z1485⟩,⟨Z2220,Z5862,Z2220,Z2220⟩,⟨(R u124 Z3087 124),(R Z6978 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7562 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z5284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6378,Z2611,Z2611⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3620,(R Z7747 u64 64),(R (R Z280 u66 66) u78 78)⟩,⟨Z1125,(R (R Z4811 u78 78) u91 91),Z1125,Z1125⟩,⟨(R u53 Z1888 53),(R Z5479 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z6556 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z517,Z3830,Z517,Z517⟩,⟨(R Z1313 u10 10),Z4927,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2056 u56 56),Z5723,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2932 121),Z6755,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4116,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1508,Z5049,Z1508,Z1508⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R u124 Z3103 124),(R Z7030 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,(R Z7640 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4751 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1749,Z5330,Z1749,Z1749⟩,⟨Z2670,Z6430,Z2670,Z2670⟩⟩,⟨⟨Z328,Z3680,(R Z7783 u46 46),Z328⟩,⟨Z1161,(R Z4843 u78 78),Z1161,Z1161⟩,⟨Z1955,Z5532,Z1955,Z1955⟩,⟨(R u53 Z2821 53),(R Z6590 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3878,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1344,(R Z4956 u91 91),Z1344,Z1344⟩,⟨(R u121 Z2119 121),(R Z5767 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2952 57),(R Z6852 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4288 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1544,(R Z5100 u91 91),Z1544,Z1544⟩,⟨(R u124 Z2284 124),Z6066,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3196,(R Z7237 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3530,(R Z7670 u47 47),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4770 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,Z5389,Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6486,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R (R Z7831 u47 47) u64 64),(R u68 Z361 68)⟩,⟨Z1181,(R Z4866 u78 78),Z1181,Z1181⟩,⟨Z1977,(R Z5564 u109 109),Z1977,Z1977⟩,⟨(R u120 Z2894 120),Z6646,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z623,(R (R Z3992 u78 78) u91 91),Z623,Z623⟩,⟨Z1447,Z4992,Z1447,Z1447⟩,⟨(R u74 Z2175 74),(R (R Z5817 u109 109) u112 112),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z3010 57),Z6909,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z892,Z4508,Z892,Z892⟩,⟨(R u32 Z1562 32),(R Z5158 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2447,Z6198,Z2447,Z2447⟩,⟨Z3244,(R (R Z7287 u46 46) u47 47),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R (R Z7394 u46 46) u64 64),(R u1 Z12 1)⟩,⟨Z941,(R Z4651 u112 112),Z941,Z941⟩,⟨(R u32 Z1607 32),(R Z5228 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,(R Z6280 u46 46),Z2576,Z2576⟩⟩,⟨⟨Z248,Z3581,(R Z7715 u47 47),Z248⟩,⟨Z1110,(R Z4794 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1854 68),(R Z5453 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6538,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u74 Z470 74),Z3787,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u57 Z1251 57),(R Z4897 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2023,(R Z5682 u109 109),Z2023,Z2023⟩,⟨(R u57 Z2917 57),(R Z6696 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4045 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1496,(R (R Z5029 u109 109) u112 112),Z1496,Z1496⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R u124 Z3091 124),Z6995,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3390,(R Z7577 u64 64),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z986 4),(R (R Z4736 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),(R Z5292 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨Z302,Z3637,(R Z7756 u47 47),Z302⟩,⟨Z1129,(R Z4816 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1907 117),(R (R Z5488 u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6562,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z532,Z3839,Z532,Z532⟩,⟨Z1319,(R Z4937 u91 91),Z1319,Z1319⟩,⟨(R u120 Z2066 120),(R Z5730 u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2936 121),(R Z6778 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4164 u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1512 32),(R Z5066 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2243,(R Z6018 u47 47),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7175,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3475,(R Z7648 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4756 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1762 u66 66),Z5334,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u124 Z2694 124),(R Z6446 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z333,Z3689,(R (R Z7791 u46 46) u47 47),Z333⟩,⟨Z1165,(R Z4849 u78 78),Z1165,Z1165⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6602,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3882,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1358,(R Z4961 u91 91),Z1358,Z1358⟩,⟨Z2136,(R Z5773 u112 112),Z2136,Z2136⟩,⟨(R u57 Z2956 57),(R Z6865 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4340 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5107 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6088 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3203,Z7251,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3539,(R Z7677 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4775 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R Z5401 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2727 53),Z6494,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3733,(R (R Z7841 u47 47) u64 64),(R u68 Z373 68)⟩,⟨(R Z1205 u56 56),(R Z4870 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2002 u47 47),(R Z5570 u112 112),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u120 Z2898 120),(R Z6658 u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4008 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1469,Z4997,Z1469,Z1469⟩,⟨(R u74 Z2181 74),(R Z5823 u109 109),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u57 Z3014 57),(R Z6916 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z901,(R Z4528 u112 112),Z901,Z901⟩,⟨Z1566,(R Z5172 u112 112),Z1566,Z1566⟩,⟨(R (R Z2451 u109 109) u112 112),Z6214,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3257,(R Z7316 u46 46),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7518 u46 46),(R u1 Z16 1)⟩,⟨(R Z964 u91 91),(R Z4669 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5257,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2582,Z6354,Z2582,Z2582⟩⟩,⟨⟨Z257,Z3593,(R (R Z7727 u46 46) u47 47),Z257⟩,⟨Z1117,(R (R Z4801 u78 78) u91 91),Z1117,Z1117⟩,⟨(R u68 Z1862 68),(R Z5462 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6545,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),Z3795,(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨(R u121 Z1271 121),Z4907,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2027,(R Z5692 u112 112),Z2027,Z2027⟩,⟨(R u57 Z2921 57),(R Z6702 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z744,Z4060,Z744,Z744⟩,⟨Z1500,(R Z5035 u109 109),Z1500,Z1500⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u124 Z3095 124),(R Z7000 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R Z7596 u64 64),Z88⟩,⟨(R u68 Z999 68),(R Z4741 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z5298,Z1729,Z1729⟩,⟨Z2649,Z6409,Z2649,Z2649⟩⟩,⟨⟨Z310,Z3644,(R Z7762 u64 64),Z310⟩,⟨Z1146,(R Z4820 u78 78),Z1146,Z1146⟩,⟨Z1924,(R Z5498 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z6568 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3861,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u74 Z1326 74),(R Z4944 u109 109),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2083,(R Z5736 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z6809,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4188,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 Z1516 32),(R Z5088 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2266 u60 60),Z6034,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3495,(R Z7657 u47 47),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R (R Z4760 u78 78) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R u124 Z2700 124),Z6454,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3710,(R Z7808 u46 46),(R u4 Z340 4)⟩,⟨Z1172,(R Z4853 u78 78),Z1172,Z1172⟩,⟨Z1969,Z5549,Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R Z6618 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z603,Z3886,Z603,Z603⟩,⟨Z1394,Z4968,Z1394,Z1394⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z5789 u109 109) u112 112),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6878 u46 46) u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z859,(R Z4368 u91 91),Z859,Z859⟩,⟨(R u32 Z1554 32),Z5114,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6100 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3207,(R Z7256 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3547,(R (R Z7684 u46 46) u64 64),(R u65 Z202 65)⟩,⟨Z1087,(R Z4779 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z5410,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6510,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3739,(R (R Z7847 u47 47) u64 64),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2007,Z5576,Z2007,Z2007⟩,⟨(R u120 Z2902 120),(R Z6670 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4016 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1473,(R Z5004 u109 109),Z1473,Z1473⟩,⟨Z2198,(R Z5837 u109 109),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6928 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z911 u66 66),(R Z4564 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1571,Z5182,Z1571,Z1571⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6226,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3261,(R Z7342 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R Z7542 u46 46),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z4691,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5270 u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2605,Z6364,Z2605,Z2605⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3613,Z7736,(R (R Z275 u66 66) u78 78)⟩,⟨Z1121,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1121,Z1121⟩,⟨Z1871,(R Z5471 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6550,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,⟨Z1288,(R Z4914 u112 112),Z1288,Z1288⟩,⟨Z2032,(R Z5710 u112 112),Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R Z6712 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z748,(R Z4092 u109 109),Z748,Z748⟩,⟨(R u32 Z1504 32),(R Z5041 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u124 Z3099 124),(R Z7018 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,(R Z7623 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4745 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1738,(R Z5318 u91 91),Z1738,Z1738⟩,⟨Z2661,Z6416,Z2661,Z2661⟩⟩,⟨⟨Z321,Z3671,(R (R Z7767 u47 47) u64 64),Z321⟩,⟨Z1156,(R Z4839 u78 78),Z1156,Z1156⟩,⟨(R Z1949 u46 46),Z5522,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z6582,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u74 Z1331 74),Z4950,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u57 Z2100 57),Z5752,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),(R Z6835 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4228 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1520,(R Z5093 u91 91),Z1520,Z1520⟩,⟨(R u124 Z2271 124),Z6054,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3180 u64 64),(R Z7212 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3503,(R Z7663 u46 46),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z4766 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1789,Z5376,Z1789,Z1789⟩,⟨(R u124 Z2707 124),Z6470,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3719,(R Z7819 u46 46),(R u4 Z347 4)⟩,⟨Z1177,(R Z4859 u78 78),Z1177,Z1177⟩,⟨Z1973,Z5553,Z1973,Z1973⟩,⟨(R u120 Z2890 120),Z6630,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z619,(R Z3984 u78 78),Z619,Z619⟩,⟨(R Z1418 u60 60),Z4973,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2167,(R Z5801 u112 112),Z2167,Z2167⟩,⟨(R u121 Z2980 121),Z6901,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z885,Z4416,Z885,Z885⟩,⟨(R u32 Z1558 32),(R Z5149 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6186,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7275 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3566,Z7692,(R u65 Z212 65)⟩,⟨Z1098,(R Z4785 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1833 4),(R Z5421 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6522 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3759,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1229 u96 96),(R (R Z4882 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2012,(R Z5656 u112 112),Z2012,Z2012⟩,⟨(R u120 Z2906 120),(R Z6680 u47 47),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u16 Z666 16),(R (R Z4024 u78 78) u112 112),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1478,Z5011,Z1478,Z1478⟩,⟨(R Z2215 u47 47),(R Z5845 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3083 124),(R Z6967 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z916 u66 66),(R Z4596 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1594,(R Z5201 u112 112),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6246,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7365,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R Z7384 u46 46),(R u1 Z7 1)⟩,⟨Z935,(R Z4632 u109 109),Z935,Z935⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5220 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6270,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3575,(R Z7702 u47 47),Z225⟩,⟨Z1105,(R (R Z4791 u78 78) u109 109),Z1105,Z1105⟩,⟨(R u68 Z1848 68),(R Z5429 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6533,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z4892 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2020,(R Z5673 u112 112),Z2020,Z2020⟩,⟨(R u120 Z2911 120),(R (R Z6690 u46 46) u47 47),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4041 u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1487,Z5019,Z1487,Z1487⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨(R u124 Z3088 124),(R Z6979 u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R (R Z7565 u47 47) u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4733 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),(R (R Z5285 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6382,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3632,(R Z7750 u46 46),Z281⟩,⟨Z1126,(R (R Z4812 u78 78) u91 91),Z1126,Z1126⟩,⟨(R u53 Z1891 53),(R Z5480 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6557 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z518,Z3833,Z518,Z518⟩,⟨Z1315,(R Z4929 u109 109),Z1315,Z1315⟩,⟨(R u120 Z2059 120),Z5724,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2933 121),(R Z6760 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4120,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1509,Z5050,Z1509,Z1509⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨(R u124 Z3104 124),(R (R Z7031 u46 46) u47 47),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3470,(R Z7642 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4752 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1755,Z5331,Z1755,Z1755⟩,⟨(R Z2690 u60 60),(R Z6434 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z329,Z3683,(R Z7786 u64 64),Z329⟩,⟨Z1162,(R Z4844 u78 78),Z1162,Z1162⟩,⟨Z1957,Z5533,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z6594,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R Z4957 u91 91),Z1346,Z1346⟩,⟨(R u121 Z2123 121),(R Z5768 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z6855 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4308,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5101 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2290 u112 112),Z6078,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3197,Z7243,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3531,(R Z7672 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4772 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R (R Z5390 u109 109) u112 112),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6490 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3727,(R (R Z7837 u46 46) u47 47),(R u68 Z366 68)⟩,⟨Z1182,(R Z4867 u78 78),Z1182,Z1182⟩,⟨Z1984,(R Z5565 u109 109),Z1984,Z1984⟩,⟨(R u120 Z2895 120),(R Z6650 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z637,(R Z3996 u78 78),Z637,Z637⟩,⟨Z1450,(R Z4994 u109 109),Z1450,Z1450⟩,⟨(R u74 Z2177 74),(R (R Z5818 u109 109) u112 112),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3011 57),Z6910,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z895,Z4512,Z895,Z895⟩,⟨(R u32 Z1563 32),Z5163,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6202,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3246,(R (R Z7289 u46 46) u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R (R Z7396 u47 47) u64 64),(R u1 Z13 1)⟩,⟨Z942,(R Z4653 u112 112),Z942,Z942⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5233,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2579,(R Z6282 u47 47),Z2579,Z2579⟩⟩,⟨⟨Z249,Z3586,(R Z7719 u46 46),Z249⟩,⟨Z1113,(R Z4797 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1857 68),(R Z5455 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6541,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u74 Z476 74),Z3789,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1253 57),(R Z4903 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2024,(R Z5685 u109 109),Z2024,Z2024⟩,⟨(R u57 Z2918 57),(R (R Z6697 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z716,(R Z4047 u78 78),Z716,Z716⟩,⟨Z1497,(R Z5030 u109 109),Z1497,Z1497⟩,⟨Z2225,Z5962,Z2225,Z2225⟩,⟨(R u124 Z3092 124),Z6996,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z7591,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4737 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1703 65),(R Z5293 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z6398 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z303,Z3639,(R Z7758 u64 64),Z303⟩,⟨Z1134,(R Z4817 u78 78),Z1134,Z1134⟩,⟨(R u117 Z1909 117),(R (R Z5489 u91 91) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6564,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3840,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u74 Z1320 74),Z4938,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u120 Z2068 120),(R Z5731 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2937 121),Z6798,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4167,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 Z1513 32),Z5074,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7177,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,(R Z7649 u47 47),(R u4 Z156 4)⟩,⟨(R u53 Z1030 53),(R Z4757 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1763 u66 66),Z5338,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6448 u64 64),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z334,Z3691,(R (R Z7793 u46 46) u64 64),Z334⟩,⟨Z1166,(R Z4850 u78 78),Z1166,Z1166⟩,⟨Z1965,Z5541,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6606,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3883,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R Z4964 u91 91),Z1363,Z1363⟩,⟨Z2138,Z5778,Z2138,Z2138⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6866 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4344 u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1551 u78 78),(R Z5108 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2320 u46 46),(R Z6090 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3204,Z7252,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3540,(R Z7678 u46 46),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R Z5402 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6498,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3735,(R (R Z7843 u46 46) u47 47),(R u68 Z379 68)⟩,⟨Z1209,(R Z4871 u78 78),Z1209,Z1209⟩,⟨(R Z2003 u47 47),(R Z5571 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2899 120),(R Z6662 u47 47),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4012 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1470,Z5000,Z1470,Z1470⟩,⟨(R u74 Z2182 74),(R Z5826 u109 109),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u57 Z3015 57),Z6921,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z903,Z4548,Z903,Z903⟩,⟨Z1567,(R Z5176 u112 112),Z1567,Z1567⟩,⟨(R Z2452 u112 112),(R Z6218 u46 46),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3258,Z7323,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R Z7527 u46 46),(R u1 Z17 1)⟩,⟨Z966,(R Z4672 u112 112),Z966,Z966⟩,⟨(R u32 Z1617 32),(R Z5261 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,Z6358,Z2585,Z2585⟩⟩,⟨⟨Z258,Z3594,(R Z7728 u46 46),Z258⟩,⟨Z1118,(R (R Z4802 u78 78) u91 91),Z1118,Z1118⟩,⟨(R u68 Z1863 68),(R Z5463 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6546,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3799,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨(R u121 Z1279 121),Z4910,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2028,Z5701,Z2028,Z2028⟩,⟨(R u57 Z2922 57),(R (R Z6706 u47 47) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z745,(R Z4061 u91 91),Z745,Z745⟩,⟨(R u32 Z1501 32),(R Z5036 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2232,Z5982,Z2232,Z2232⟩,⟨(R u124 Z3096 124),(R Z7005 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,(R Z7601 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4742 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z5302,Z1734,Z1734⟩,⟨Z2658,Z6410,Z2658,Z2658⟩⟩,⟨⟨Z315,Z3645,(R (R Z7763 u46 46) u47 47),Z315⟩,⟨Z1151,(R Z4821 u78 78),Z1151,Z1151⟩,⟨Z1937,(R Z5501 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z6570,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3866,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u74 Z1328 74),(R Z4945 u112 112),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u57 Z2086 57),(R Z5737 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),(R Z6814 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z771 16),Z4216,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1517,(R Z5090 u91 91),Z1517,Z1517⟩,⟨(R Z2267 u60 60),Z6038,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7185 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3498,(R Z7659 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4761 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1782,(R Z5366 u112 112),Z1782,Z1782⟩,⟨(R u124 Z2701 124),Z6458,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3712,(R (R Z7812 u46 46) u47 47),(R u4 Z341 4)⟩,⟨Z1174,(R Z4854 u78 78),Z1174,Z1174⟩,⟨Z1970,Z5550,Z1970,Z1970⟩,⟨(R u117 Z2846 117),Z6622,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z609,(R Z3976 u78 78),Z609,Z609⟩,⟨(R u32 Z1395 32),Z4969,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5796 u112 112),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 Z2977 121),(R Z6879 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z864,(R Z4396 u112 112),Z864,Z864⟩,⟨(R u32 Z1555 32),(R Z5131 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6170,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3209,(R Z7261 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3550,(R (R Z7686 u47 47) u64 64),(R u65 Z206 65)⟩,⟨Z1088,(R Z4782 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5411,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3741,(R (R Z7849 u46 46) u47 47),(R u1 Z405 1)⟩,⟨(R u120 Z1218 120),(R (R Z4877 u78 78) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2008,Z5579,Z2008,Z2008⟩,⟨(R u120 Z2903 120),(R Z6672 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4020 u78 78) u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1474,(R Z5005 u112 112),Z1474,Z1474⟩,⟨(R Z2210 u47 47),(R Z5838 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6929 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z913 u66 66),Z4567,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1572,Z5185,Z1572,Z1572⟩,⟨Z2507,(R Z6232 u64 64),Z2507,Z2507⟩,⟨Z3263,(R Z7349 u46 46),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R Z7548 u46 46),(R u65 Z26 65)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨(R (R u32 Z1628 32) u64 64),Z5275,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2607,Z6366,Z2607,Z2607⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3614,(R Z7737 u46 46),(R (R Z276 u66 66) u78 78)⟩,⟨Z1122,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1122,Z1122⟩,⟨(R u53 Z1874 53),(R Z5472 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6552,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z512,Z3808,Z512,Z512⟩,⟨Z1310,Z4916,Z1310,Z1310⟩,⟨Z2035,Z5712,Z2035,Z2035⟩,⟨(R u57 Z2929 57),Z6719,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z749,(R Z4096 u112 112),Z749,Z749⟩,⟨Z1505,Z5042,Z1505,Z1505⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨(R u124 Z3100 124),(R Z7021 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,(R (R Z7627 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4746 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1743,(R (R Z5320 u91 91) u112 112),Z1743,Z1743⟩,⟨Z2663,Z6418,Z2663,Z2663⟩⟩,⟨⟨Z322,Z3674,(R Z7768 u64 64),Z322⟩,⟨Z1157,(R Z4840 u78 78),Z1157,Z1157⟩,⟨Z1951,(R Z5524 u109 109),Z1951,Z1951⟩,⟨(R u53 Z2818 53),Z6584,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3875,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u74 Z1334 74),Z4951,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u57 Z2102 57),(R Z5754 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z6844 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4248,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1531,(R (R Z5094 u91 91) u109 109),Z1531,Z1531⟩,⟨(R u124 Z2276 124),Z6058,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7224 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3505,Z7665,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z4767 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,Z5381,Z1799,Z1799⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6474,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3721,(R Z7823 u46 46),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1178,(R (R Z4860 u78 78) u109 109),Z1178,Z1178⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨(R u120 Z2891 120),Z6634,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z620,(R Z3985 u78 78),Z620,Z620⟩,⟨(R u124 Z1435 124),Z4977,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u74 Z2169 74),Z5809,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z2981 121),Z6906,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z887,Z4420,Z887,Z887⟩,⟨(R u32 Z1559 32),(R Z5150 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2444,Z6190,Z2444,Z2444⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7279 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3568,(R Z7693 u46 46),(R u65 Z213 65)⟩,⟨Z1100,(R Z4787 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1834 4),(R Z5422 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6526,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3762,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1235,(R (R Z4883 u78 78) u112 112),Z1235,Z1235⟩,⟨Z2013,Z5661,Z2013,Z2013⟩,⟨(R u120 Z2907 120),Z6682,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4028 u78 78),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨Z1479,(R Z5013 u109 109),Z1479,Z1479⟩,⟨Z2216,(R Z5846 u112 112),Z2216,Z2216⟩,⟨(R u124 Z3084 124),(R Z6968 u47 47),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z917,Z4616,Z917,Z917⟩,⟨Z1595,Z5207,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6250,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7366 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R Z7388 u46 46),(R u1 Z8 1)⟩,⟨Z938,(R Z4644 u109 109),Z938,Z938⟩,⟨(R Z1603 u96 96),(R Z5221 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z6274,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3577,(R Z7704 u64 64),Z228⟩,⟨Z1107,(R (R Z4792 u78 78) u112 112),Z1107,Z1107⟩,⟨(R u68 Z1851 68),(R Z5430 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6534,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3782,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4893 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2021,Z5678,Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R (R Z6692 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4043 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1490,Z5020,Z1490,Z1490⟩,⟨Z2222,Z5914,Z2222,Z2222⟩,⟨(R u124 Z3089 124),(R Z6981 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R Z7574 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4734 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),(R Z5290 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6386 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z297,Z3633,(R Z7753 u64 64),Z297⟩,⟨Z1127,(R Z4814 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1900 117),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6558 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z523,Z3835,Z523,Z523⟩,⟨Z1316,(R Z4930 u112 112),Z1316,Z1316⟩,⟨Z2060,(R (R Z5725 u109 109) u112 112),Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R Z6761 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4136,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1510,Z5056,Z1510,Z1510⟩,⟨Z2241,(R Z6014 u46 46),Z2241,Z2241⟩,⟨Z3105,(R (R Z7033 u46 46) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3471,Z7646,(R u4 Z152 4)⟩,⟨Z1018,(R (R Z4753 u78 78) u91 91),Z1018,Z1018⟩,⟨(R Z1760 u66 66),(R Z5332 u109 109),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6438 u47 47),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z330,Z3684,(R Z7787 u46 46),Z330⟩,⟨Z1163,(R Z4847 u78 78),Z1163,Z1163⟩,⟨Z1959,(R Z5534 u109 109),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6598 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,(R (R Z4958 u91 91) u109 109),Z1347,Z1347⟩,⟨(R u121 Z2125 121),(R Z5769 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z6856,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z5105,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6082,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3199,(R Z7244 u46 46),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3534,(R Z7674 u46 46),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1064 117),(R Z4773 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z5396 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z6492 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3729,(R Z7838 u46 46),(R u68 Z367 68)⟩,⟨(R u32 Z1184 32),(R (R Z4868 u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1998 u47 47),(R Z5566 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2896 120),(R Z6652 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z639,(R Z4003 u78 78),Z639,Z639⟩,⟨Z1453,(R Z4995 u112 112),Z1453,Z1453⟩,⟨(R u74 Z2178 74),(R (R Z5821 u109 109) u112 112),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u57 Z3012 57),(R Z6913 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z897,Z4516,Z897,Z897⟩,⟨Z1564,(R (R Z5165 u109 109) u112 112),Z1564,Z1564⟩,⟨(R (R Z2449 u109 109) u112 112),Z6206,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3247,(R Z7290 u47 47),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z7508 u46 46),(R u1 Z14 1)⟩,⟨Z950,(R Z4656 u112 112),Z950,Z950⟩,⟨(R u32 Z1611 32),Z5234,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2580,(R Z6290 u64 64),Z2580,Z2580⟩⟩,⟨⟨Z250,Z3589,(R Z7723 u46 46),Z250⟩,⟨Z1114,(R Z4798 u78 78),Z1114,Z1114⟩,⟨(R u68 Z1859 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6542,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u74 Z482 74),Z3792,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1268 121),Z4905,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2025,(R Z5688 u112 112),Z2025,Z2025⟩,⟨(R u57 Z2919 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z722,(R Z4048 u78 78),Z722,Z722⟩,⟨Z1498,(R Z5031 u109 109),Z1498,Z1498⟩,⟨Z2226,Z5966,Z2226,Z2226⟩,⟨(R u124 Z3093 124),(R Z6997 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,Z7592,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z4739 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1706,(R Z5296 u112 112),Z1706,Z1706⟩,⟨Z2646,Z6402,Z2646,Z2646⟩⟩,⟨⟨Z306,Z3641,(R Z7759 u46 46),Z306⟩,⟨Z1135,(R (R Z4818 u78 78) u109 109),Z1135,Z1135⟩,⟨(R u117 Z1913 117),(R (R Z5492 u91 91) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z6565 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,Z3841,Z541,Z541⟩,⟨(R u74 Z1322 74),Z4941,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u120 Z2072 120),(R Z5732 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2938 121),(R Z6802 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z762 16),Z4172,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u32 Z1514 32),(R Z5081 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2249,(R Z6026 u64 64),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7179,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,(R Z7651 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z4758 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1764 u66 66),Z5339,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u120 Z2698 120),Z6450,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R (R Z7795 u47 47) u64 64),(R u4 Z335 4)⟩,⟨Z1167,(R (R Z4851 u78 78) u109 109),Z1167,Z1167⟩,⟨Z1966,(R Z5543 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z6610,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,⟨Z1364,(R Z4965 u91 91),Z1364,Z1364⟩,⟨Z2150,Z5782,Z2150,Z2150⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6870 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4352 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5109,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2321 u47 47),Z6094,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3205,(R Z7253 u46 46),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3543,(R Z7681 u64 64),(R u1 Z186 1)⟩,⟨Z1070,(R (R Z4777 u78 78) u112 112),Z1070,Z1070⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6502,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3737,(R Z7844 u46 46),(R Z384 u80 80)⟩,⟨Z1211,(R Z4874 u78 78),Z1211,Z1211⟩,⟨Z2004,Z5572,Z2004,Z2004⟩,⟨(R u120 Z2900 120),(R Z6664 u47 47),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4013 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨Z2183,(R Z5830 u109 109),Z2183,Z2183⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6923,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z905,Z4552,Z905,Z905⟩,⟨Z1568,(R Z5177 u112 112),Z1568,Z1568⟩,⟨(R Z2453 u109 109),(R Z6222 u47 47),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3259,(R Z7328 u46 46),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7530 u64 64),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z4676,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5267,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2601,Z6361,Z2601,Z2601⟩⟩,⟨⟨Z264,Z3595,(R (R Z7729 u46 46) u64 64),Z264⟩,⟨Z1119,(R (R Z4803 u78 78) u91 91),Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),Z3801,(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨(R u121 Z1280 121),Z4911,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2029,Z5707,Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R (R Z6708 u47 47) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z746,Z4080,Z746,Z746⟩,⟨(R u32 Z1502 32),(R Z5037 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨(R u124 Z3097 124),(R Z7006 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R Z7602 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4743 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨Z2659,Z6412,Z2659,Z2659⟩⟩,⟨⟨Z316,Z3647,(R Z7764 u46 46),Z316⟩,⟨Z1153,(R Z4824 u78 78),Z1153,Z1153⟩,⟨(R Z1945 u46 46),(R Z5502 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),Z6578,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨Z1329,Z4946,Z1329,Z1329⟩,⟨(R u57 Z2089 57),Z5742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),(R Z6825 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z4220,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1518,(R Z5091 u91 91),Z1518,Z1518⟩,⟨(R Z2268 u60 60),Z6046,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3158,(R Z7187 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3500,Z7661,(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R Z4762 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1787,Z5372,Z1787,Z1787⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6462,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3713,(R (R Z7814 u46 46) u64 64),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1175,(R Z4857 u78 78),Z1175,Z1175⟩,⟨Z1971,(R Z5551 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R Z6626 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z615,(R Z3977 u78 78),Z615,Z615⟩,⟨(R u32 Z1399 32),(R Z4971 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2163,(R Z5797 u112 112),Z2163,Z2163⟩,⟨(R u121 Z2978 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z877,Z4400,Z877,Z877⟩,⟨(R u32 Z1556 32),(R Z5141 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6178,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3211,(R Z7262 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3563,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨Z1090,(R Z4783 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R Z6518 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3756,(R (R (R Z7850 u46 46) u47 47) u64 64),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u120 Z1221 120),(R (R Z4878 u78 78) u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2010,Z5586,Z2010,Z2010⟩,⟨(R u120 Z2904 120),(R Z6674 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4021 u78 78) u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1475,Z5007,Z1475,Z1475⟩,⟨(R Z2212 u47 47),(R Z5841 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),(R Z6931 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z914 u66 66),Z4584,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1573,Z5186,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6238,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3291 124),(R Z7358 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7557 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,Z5276,Z1659,Z1659⟩,⟨Z2608,Z6370,Z2608,Z2608⟩⟩,⟨⟨(R Z277 u66 66),Z3615,(R Z7740 u64 64),(R Z277 u66 66)⟩,⟨Z1123,(R (R Z4807 u78 78) u91 91),Z1123,Z1123⟩,⟨(R u53 Z1879 53),(R (R Z5474 u91 91) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z6553 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z514,Z3809,Z514,Z514⟩,⟨(R Z1311 u10 10),Z4921,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2052,Z5715,Z2052,Z2052⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z750,Z4100,Z750,Z750⟩,⟨Z1506,Z5045,Z1506,Z1506⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨(R u124 Z3101 124),(R Z7023 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,(R (R Z7631 u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4749 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1744,(R Z5326 u91 91),Z1744,Z1744⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨Z323,Z3675,(R Z7775 u64 64),Z323⟩,⟨Z1158,(R (R Z4841 u78 78) u109 109),Z1158,Z1158⟩,⟨Z1952,(R Z5525 u112 112),Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R Z6586 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z3876,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1336,(R Z4954 u91 91),Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R (R Z5761 u109 109) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2946,(R Z6845 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),Z4252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1533,(R (R Z5095 u91 91) u112 112),Z1533,Z1533⟩,⟨(R u124 Z2278 124),Z6061,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7234 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3527,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4768 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,(R Z5383 u112 112),Z1802,Z1802⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6478 u46 46),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3722,(R (R Z7827 u46 46) u47 47),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1179,(R (R Z4861 u78 78) u112 112),Z1179,Z1179⟩,⟨Z1975,(R (R Z5559 u109 109) u112 112),Z1975,Z1975⟩,⟨(R u120 Z2892 120),(R Z6638 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z621,(R Z3987 u78 78),Z621,Z621⟩,⟨(R u124 Z1436 124),Z4978,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u74 Z2171 74),Z5810,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2982 121),Z6907,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z888,(R Z4488 u112 112),Z888,Z888⟩,⟨(R u32 Z1560 32),Z5155,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2445,Z6193,Z2445,Z2445⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7280 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3570,(R Z7694 u47 47),(R u65 Z214 65)⟩,⟨Z1101,(R Z4788 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R Z6529 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z4884 u78 78) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2014,(R Z5665 u112 112),Z2014,Z2014⟩,⟨(R u120 Z2908 120),(R Z6685 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z705,(R Z4029 u78 78),Z705,Z705⟩,⟨Z1481,(R Z5014 u112 112),Z1481,Z1481⟩,⟨Z2217,(R Z5852 u112 112),Z2217,Z2217⟩,⟨(R u124 Z3085 124),(R Z6970 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z922,Z4620,Z922,Z922⟩,⟨Z1599,(R Z5208 u91 91),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6253,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R Z7367 u47 47),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R (R Z7392 u46 46) u47 47),(R u1 Z11 1)⟩,⟨Z940,(R Z4648 u109 109),Z940,Z940⟩,⟨(R (R Z1604 u91 91) u96 96),Z5225,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2575,(R Z6278 u46 46),Z2575,Z2575⟩⟩,⟨⟨Z242,Z3579,(R Z7708 u46 46),Z242⟩,⟨Z1108,(R Z4793 u78 78),Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R (R Z5447 u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6537,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u74 Z469 74),Z3786,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1250 57),(R Z4896 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2022,(R (R Z5680 u109 109) u112 112),Z2022,Z2022⟩,⟨(R u57 Z2916 57),(R Z6694 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4044 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1495,(R Z5022 u112 112),Z1495,Z1495⟩,⟨Z2223,Z5915,Z2223,Z2223⟩,⟨(R u124 Z3090 124),(R Z6991 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R Z7575 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4735 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R Z5291 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6390 u47 47),Z2634,Z2634⟩⟩,⟨⟨Z301,Z3635,(R Z7755 u46 46),Z301⟩,⟨Z1128,(R Z4815 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R (R Z5487 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6561,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z526,Z3837,Z526,Z526⟩,⟨(R u74 Z1317 74),Z4936,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u120 Z2062 120),(R Z5726 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2935 121),(R Z6775 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z755 u80 80),Z4143,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1511 32),(R Z5058 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2242,(R Z6016 u46 46),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7035 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3472,Z7647,(R u4 Z153 4)⟩,⟨Z1023,(R Z4754 u78 78),Z1023,Z1023⟩,⟨(R Z1761 u66 66),(R Z5333 u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u120 Z2693 120),Z6442,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z332,Z3686,(R Z7790 u64 64),Z332⟩,⟨Z1164,(R Z4848 u78 78),Z1164,Z1164⟩,⟨Z1961,(R Z5535 u112 112),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6600 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3881,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1349,(R (R Z4959 u91 91) u112 112),Z1349,Z1349⟩,⟨(R Z2131 u109 109),(R Z5772 u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2955 57),(R Z6859 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4328 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5106,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6086 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3200,(R Z7245 u47 47),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z175,Z3538,Z7676,Z175⟩,⟨(R u117 Z1065 117),(R Z4774 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R Z5398 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6493,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3732,(R (R Z7839 u46 46) u64 64),(R u68 Z372 68)⟩,⟨(R u32 Z1193 32),(R (R Z4869 u78 78) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2001 u47 47),(R Z5567 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2897 120),Z6654,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4004 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1464,Z4996,Z1464,Z1464⟩,⟨(R u74 Z2180 74),(R (R Z5822 u109 109) u112 112),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3013 57),(R Z6914 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z899,Z4520,Z899,Z899⟩,⟨Z1565,(R Z5171 u109 109),Z1565,Z1565⟩,⟨(R (R Z2450 u109 109) u112 112),Z6210,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3256,(R (R Z7291 u47 47) u64 64),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z7511 u64 64),(R u1 Z15 1)⟩,⟨Z956,(R Z4668 u112 112),Z956,Z956⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5251 u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2581,Z6350,Z2581,Z2581⟩⟩,⟨⟨Z254,Z3591,(R Z7724 u47 47),Z254⟩,⟨Z1116,(R (R Z4799 u78 78) u91 91),Z1116,Z1116⟩,⟨(R u68 Z1860 68),(R (R Z5457 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6544,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3794,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u121 Z1270 121),(R Z4906 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,(R Z5691 u112 112),Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z743,Z4052,Z743,Z743⟩,⟨Z1499,(R Z5034 u109 109),Z1499,Z1499⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨(R u124 Z3094 124),(R Z6998 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,(R Z7593 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4740 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1712,(R Z5297 u112 112),Z1712,Z1712⟩,⟨Z2648,Z6406,Z2648,Z2648⟩⟩,⟨⟨Z309,Z3642,(R Z7760 u47 47),Z309⟩,⟨Z1137,(R (R Z4819 u78 78) u112 112),Z1137,Z1137⟩,⟨(R Z1919 u109 109),(R (R Z5493 u91 91) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2786 117),(R Z6566 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3854,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1325,Z4942,Z1325,Z1325⟩,⟨(R Z2078 u112 112),(R Z5733 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2939 121),(R Z6805 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4184,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 Z1515 32),Z5087,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2264,(R Z6028 u64 64),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7180,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3491,(R Z7656 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),(R Z4759 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1765,(R Z5356 u112 112),Z1765,Z1765⟩,⟨(R u120 Z2699 120),Z6453,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3707,Z7797,(R u16 (R u4 Z339 4) 16)⟩,⟨Z1169,(R (R Z4852 u78 78) u112 112),Z1169,Z1169⟩,⟨Z1968,(R Z5544 u112 112),Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z6614 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z602,Z3885,Z602,Z602⟩,⟨Z1367,Z4967,Z1367,Z1367⟩,⟨(R Z2157 u46 46),Z5788,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6874 u46 46),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4364 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1553,Z5113,Z1553,Z1553⟩,⟨Z2391,(R Z6098 u64 64),Z2391,Z2391⟩,⟨Z3206,(R Z7254 u47 47),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3545,(R (R Z7682 u46 46) u47 47),(R u1 Z192 1)⟩,⟨Z1076,(R Z4778 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5407,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6506,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z387,Z3738,(R (R Z7845 u46 46) u64 64),Z387⟩,⟨(R u120 Z1212 120),(R Z4875 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2005,Z5575,Z2005,Z2005⟩,⟨(R u120 Z2901 120),Z6666,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4015 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1472,Z5002,Z1472,Z1472⟩,⟨Z2189,(R Z5831 u109 109),Z2189,Z2189⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6924,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z908,(R Z4560 u109 109),Z908,Z908⟩,⟨Z1569,Z5181,Z1569,Z1569⟩,⟨(R u16 Z2472 16),(R Z6224 u47 47),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3260,(R Z7339 u46 46),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7538 u64 64),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),Z4688,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5269 u109 109),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2602,Z6362,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3596,(R (R Z7731 u47 47) u64 64),Z270⟩,⟨Z1120,(R (R Z4804 u78 78) u91 91),Z1120,Z1120⟩,⟨Z1865,(R (R Z5466 u91 91) u112 112),Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z6549,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),Z3803,(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨(R Z1282 u91 91),(R Z4913 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2030,(R Z5709 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z6710 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z747,Z4084,Z747,Z747⟩,⟨(R u32 Z1503 32),(R Z5040 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2234,Z5989,Z2234,Z2234⟩,⟨(R u124 Z3098 124),(R Z7008 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,(R Z7619 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4744 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,(R Z5317 u91 91),Z1736,Z1736⟩,⟨Z2660,Z6414,Z2660,Z2660⟩⟩,⟨⟨Z317,Z3651,(R (R Z7765 u46 46) u64 64),Z317⟩,⟨Z1155,(R Z4825 u78 78),Z1155,Z1155⟩,⟨(R Z1948 u46 46),(R Z5508 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3873,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u74 Z1330 74),Z4947,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u57 Z2095 57),Z5746,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z6828 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4224 u109 109),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1519,(R Z5092 u91 91),Z1519,Z1519⟩,⟨Z2270,Z6050,Z2270,Z2270⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7211 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3501,Z7662,(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4763 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1788,(R Z5375 u112 112),Z1788,Z1788⟩,⟨(R u124 Z2706 124),Z6466,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3718,Z7818,(R u4 Z346 4)⟩,⟨Z1176,(R Z4858 u78 78),Z1176,Z1176⟩,⟨Z1972,(R Z5552 u112 112),Z1972,Z1972⟩,⟨(R u117 Z2848 117),(R Z6628 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z618,(R Z3980 u78 78),Z618,Z618⟩,⟨(R u32 Z1400 32),(R Z4972 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u74 Z2166 74),(R Z5800 u112 112),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2979 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z882,Z4404,Z882,Z882⟩,⟨(R u32 Z1557 32),Z5146,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6182,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7269 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3564,Z7691,(R u65 Z208 65)⟩,⟨Z1093,(R (R Z4784 u78 78) u91 91),Z1093,Z1093⟩,⟨(R u4 Z1831 4),(R Z5419 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R Z6520 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3758,(R (R Z7852 u47 47) u64 64),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u120 Z1224 120),(R (R Z4881 u78 78) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2011,(R Z5655 u109 109),Z2011,Z2011⟩,⟨(R u120 Z2905 120),(R Z6678 u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z660,(R (R Z4023 u78 78) u112 112),Z660,Z660⟩,⟨Z1476,Z5010,Z1476,Z1476⟩,⟨Z2213,(R Z5842 u112 112),Z2213,Z2213⟩,⟨(R u121 Z3039 121),Z6961,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z915 u66 66),Z4588,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1593,Z5192,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6242,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u120 Z3292 120),(R Z7361 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,(R (R Z7561 u46 46) u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R Z5278 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6374,Z2610,Z2610⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3619,(R Z7744 u46 46),(R (R Z279 u66 66) u78 78)⟩,⟨Z1124,(R (R Z4808 u78 78) u91 91),Z1124,Z1124⟩,⟨(R u53 Z1885 53),(R Z5476 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z6554 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,Z3823,Z515,Z515⟩,⟨(R Z1312 u10 10),Z4926,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R Z2055 u56 56),(R Z5718 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2931 121),Z6751,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,⟨Z1507,Z5046,Z1507,Z1507⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R u124 Z3102 124),(R Z7027 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3458,(R Z7639 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4750 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1746,Z5328,Z1746,Z1746⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨Z327,Z3677,(R Z7778 u46 46),Z327⟩,⟨Z1160,(R (R Z4842 u78 78) u112 112),Z1160,Z1160⟩,⟨Z1954,Z5530,Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R Z6588 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z3877,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1343,(R Z4955 u91 91),Z1343,Z1343⟩,⟨(R u121 Z2117 121),(R Z5766 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2951 57),(R Z6847 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4260,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1535,(R Z5097 u91 91),Z1535,Z1535⟩,⟨(R u124 Z2282 124),Z6062,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3183 u46 46),(R Z7235 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3528,(R Z7669 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,Z5388,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z6480 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R (R Z7829 u46 46) u64 64),(R u4 Z353 4)⟩,⟨Z1180,(R Z4863 u78 78),Z1180,Z1180⟩,⟨Z1976,(R Z5560 u109 109),Z1976,Z1976⟩,⟨(R u120 Z2893 120),(R Z6642 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z622,(R Z3988 u78 78),Z622,Z622⟩,⟨(R (R Z1441 u91 91) u96 96),Z4991,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2173,Z5816,Z2173,Z2173⟩,⟨Z2999,Z6908,Z2999,Z2999⟩⟩,⟨⟨Z890,Z4491,Z890,Z890⟩,⟨(R u32 Z1561 32),Z5156,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2446,Z6194,Z2446,Z2446⟩,⟨(R Z3237 u47 47),(R Z7283 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3572,(R Z7696 u64 64),(R u65 Z218 65)⟩,⟨Z1103,(R Z4789 u78 78),Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R (R Z5424 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4887 u78 78) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z5670,Z2016,Z2016⟩,⟨(R u120 Z2909 120),(R Z6686 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4031 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1484,Z5015,Z1484,Z1484⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨(R u124 Z3086 124),Z6976,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z924,(R (R Z4624 u109 109) u112 112),Z924,Z924⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5215 u91 91) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6254,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3319,(R Z7373 u46 46),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41344 ok41344)

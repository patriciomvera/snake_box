import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7674701309857208188966) (lf 90117)) (node (lf 8486322021408760414342) (lf 1080989263820882020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750240546992) (lf 1035940072535146572) (lf 140750240546992) (lf 140750240546992)) (node (lf 132506789388489) (lf 1130525565549002822) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 17181671484) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 918828890037256236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980235) (lf 140752723214348) (lf 13758980235) (lf 13758980235)) (node (lf 16175194287) (lf 999917873928060940) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 981880385204600878) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9371927869829187059758) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 124809066528794) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 936830091722719252) (lf 17114783975) (lf 17114783975))) (node (node (lf 10335977612) (lf 963872583764852794) (lf 10335977612) (lf 10335977612)) (node (lf 94300641405253634983526424) (lf 8043744286519220420662) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376087639) (lf 1022424879364341808) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 14496006176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3391829) (lf 855780690384879664) (lf 1597575)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 9371981935014948159574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 16846127320) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 1153043563148984382) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 9371972904725949218860) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849485) (lf 1044959917650018318) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419347121) (lf 747675607495917582) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84023517546404981246148614) (lf 837768495663366196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 819754096281436212) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 124807723647008) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3113068) (lf 738672806287671318) (lf 3113068) (lf 3113068))) (node (node (lf 104463940632718) (lf 1144016568389681159) (lf 104463940632718) (lf 104463940632718)) (node (lf 11584834534455804051482) (lf 1035927977907241014) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 811075) (lf 1022431476971077688) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 140751447654432) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3408225) (lf 118759604322360) (lf 1613957)) (node (lf 12550774955) (lf 8412499018511429255212) (lf 12550774955) (lf 12550774955)) (node (lf 118210990497987) (lf 9371981942711529554020) (lf 118210990497987) (lf 118210990497987)) (node (lf 1663147) (lf 972855594232954892) (lf 1663147) (lf 1663147))) (node (node (lf 11745239183) (lf 837764097616855084) (lf 140752254009424) (lf 11745239183)) (node (lf 62125695688721) (lf 6863008546213539004462) (lf 62125695688721) (lf 62125695688721)) (node (lf 6376005703) (lf 124809334915092) (lf 6376005703) (lf 6376005703)) (node (lf 811059) (lf 972881982646632462) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 98964972961844) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680295) (lf 8043744285419708792884) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 1022413883442593828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 120960775798806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 963872582892437562) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 15235481660) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 828752495416639524) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3359083) (lf 140750239547452) (lf 598057)) (node (lf 90671650296583557193433100) (lf 8412535047308448284716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 1022408384273760268) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 8191102043237306908684) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 1080958477629521964) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 9371783754641110941742) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1130517865746268182) (lf 5436448841) (lf 5436448841)) (node (lf 1859763) (lf 1153049057485979662) (lf 1859763) (lf 1859763))) (node (node (lf 1794203) (lf 1026920779524898870) (lf 1794203) (lf 1794203)) (node (lf 135802505322647) (lf 1080962874669400116) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 91266109374502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 999917874867585050) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 1035947767908483077) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 1144016568390189114) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500755045) (lf 124809066823742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178809) (lf 1153049058962374692) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 972886382303821862) (lf 155659)) (node (lf 2751782949) (lf 125353386246244) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 1144026463994839116) (lf 13356277955) (lf 13356277955)) (node (lf 8855486620552901755048) (lf 138003206504528) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 3506553) (lf 990900782423916606) (lf 2885787659)) (node (lf 34637904994343) (lf 8486466138791496826924) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 1022407284896333838) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1153002877996924942) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1035923578652311557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9371972905825460846638) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 124805575901216) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7674728321559367811092) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 1026922976333217797) (lf 120956615032972) (lf 120956615032972)) (node (lf 12416639145) (lf 963870383869182006) (lf 12416639145) (lf 12416639145)) (node (lf 140202699612375) (lf 124809335144496) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 140750239547424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7674737344151785357360) (lf 1335443)) (node (lf 15637749925) (lf 131950456012912) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 8486529214475047567450) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 17181638755) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 1153035867104346182) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 1080958476622889004) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 1022407285298987028) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1153012773601722382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 918833285130780679) (lf 12282159251) (lf 12282159251)) (node (lf 828761849185206420) (lf 8043618184630142189620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 124808529051680) (lf 122610110881943) (lf 122610110881943)) (node (lf 25502253116) (lf 1153018271696814102) (lf 25502253116) (lf 25502253116))) (node (node (lf 122058542596238) (lf 1026932871938015237) (lf 122058542596238) (lf 122058542596238)) (node (lf 1126004372998078634) (lf 1144014369366933558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859779) (lf 1130525564609478712) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 122060555403296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3375461) (lf 972881985465204792) (lf 319495)) (node (lf 11745452171) (lf 6862999537914772619308) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 1080990362460094566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 925805) (lf 7674512144379207122956) (lf 925805) (lf 925805))) (node (node (lf 1140973581) (lf 918828887084204039) (lf 127558114541672) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 8412535048407959912494) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6375923727) (lf 140752723279892) (lf 6375923727) (lf 6375923727)) (node (lf 2056437) (lf 990900779202691086) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 9371909858729212428340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376728) (lf 1022421580024102948) (lf 14564376728) (lf 14564376728)) (node (lf 17249059056) (lf 1153049058022850582) (lf 17249059056) (lf 17249059056))) (node (node (lf 88253503491431971867082756) (lf 1035945568885194757) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325111) (lf 8855419042361449857082) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 124809468690492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522863) (lf 1153022670682914852) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384583) (lf 3375473) (lf 120959567183932) (lf 1384583)) (node (lf 97318390292645) (lf 9371765739143089799212) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 124803965485068) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 1153018271025725452) (lf 7584211047) (lf 7584211047))) (node (node (lf 936845489248256140) (lf 1144008872412823596) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 8855355985369596788782) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1044959918186889238) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443539636) (lf 140747420729364) (lf 16443539636) (lf 16443539636))) (node (node (lf 14698111115) (lf 1035927978779656246) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 8043618185729653817398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1022425978204897318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 140748494503968) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 1080983766396960858) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 8855401037858544992332) (lf 12819292335) (lf 12819292335)) (node (lf 66527500754985) (lf 1022425980218163268) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309881) (lf 1153018272770555942) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 981902374564741206) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 1130525566220091472) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3391869) (lf 990906279982137406) (lf 9597722763)) (node (lf 25841409253391) (lf 8412697176895033917484) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 124804099702798) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 78069352366094) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 1080959577141149742) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286613) (lf 9372026949020989390894) (lf 33538930286613) (lf 33538930286613)) (node (lf 22817685572) (lf 138000520839200) (lf 22817685572) (lf 22817685572)) (node (lf 206716307161192) (lf 1153035863748902932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966546583) (lf 1035930177802911802) (lf 14966546583) (lf 14966546583)) (node (lf 833265998702641304) (lf 8855419040162426601526) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139652943790294) (lf 140752723509296) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293463) (lf 140750642249760) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1153035865627951152) (lf 1089541)) (node (lf 1400875) (lf 1144046255808168048) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 8855473103149164445786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958115) (lf 138003609256030) (lf 1958115) (lf 1958115))) (node (node (lf 112711552835723) (lf 125353386082309) (lf 999920076843630662) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 6862999539014284247086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 124804502355988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8892402629997261095088) (lf 1153018271159943182) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 1026919677798285319) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 9371783757939645825076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 15235514400) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563509310) (lf 140747555176470) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2617548835) (lf 1080976069681348684) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 8486421110491804434490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134568226422340206660) (lf 107758783856700) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309861) (lf 747687702123823140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3506533) (lf 990906279579484216) (lf 1368199)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 16845135932) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1153006176397639692) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 981879285692973100) (lf 140753059381352) (lf 2214731789)) (node (lf 11879702701) (lf 9371765740242601426990) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879004368910) (lf 1022407285433204758) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2056439) (lf 1153035863346249742) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707979) (lf 837769590141796359) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107957911) (lf 9371927873127721943092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1022431475628900388) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1153012774407028762) (lf 3293443) (lf 3293443))) (node (node (lf 99517145063587) (lf 1080981567373705302) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819292335) (lf 8855464078357723643962) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 17180680252) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260721) (lf 7674701308757696561188) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384581) (lf 3482023) (lf 118761215098940) (lf 1384581)) (node (lf 130304007577765) (lf 8412553061706957799468) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 140746884087820) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422724115) (lf 819750793317302279) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 8412679163596036030510) (lf 3691405331) (lf 3691405331)) (node (lf 131955422757008) (lf 1022407285701640218) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147479) (lf 747678906030800916) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1080963973643681799) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 837769594302578742) (lf 1515577) (lf 1515577)) (node (lf 14832845004) (lf 1022439172344627238) (lf 14832845004) (lf 14832845004)) (node (lf 3162383) (lf 118759067353120) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 1144034161046044762) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819308721) (lf 8486484170782192386124) (lf 12819308721) (lf 12819308721)) (node (lf 66527500738601) (lf 124809335308356) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440955) (lf 990893084231794726) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 140752253665318) (lf 1597573)) (node (lf 7046832169) (lf 126451891093509) (lf 7046832169) (lf 7046832169)) (node (lf 5167947843) (lf 1026938370838528086) (lf 5167947843) (lf 5167947843)) (node (lf 909411) (lf 140752723771472) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3506557) (lf 999917877283504190) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 9371927868729675431980) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124497688531337228) (lf 936826794463068174) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419363505) (lf 999877188910317582) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 1144009971319816199) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 7896026217641687826484) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 15234203680) (lf 1761367) (lf 1761367)) (node (lf 206716307046456) (lf 1153006177068728342) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 12819030159) (lf 102263507845178) (lf 12819030159) (lf 12819030159)) (node (lf 33539064487963) (lf 8855464076158700388406) (lf 33539064487963) (lf 33539064487963)) (node (lf 23622975520) (lf 138001057808440) (lf 23622975520) (lf 23622975520)) (node (lf 3244315) (lf 1044943972181000224) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3473755) (lf 140752253747248) (lf 565253)) (node (lf 3154468875) (lf 139647037456504) (lf 3154468875) (lf 3154468875)) (node (lf 6912811079) (lf 9372026973210245202010) (lf 6912811079) (lf 6912811079)) (node (lf 1859787) (lf 140754334498910) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 783720902222528556) (lf 120960776274000) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 8412526041208705155118) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 936830092997951508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 936826793187835918) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1035926877187244039) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 8486421107193269551156) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 138004279394336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358887647) (lf 972886381230080022) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 1144026464598868044) (lf 11476967587) (lf 11476967587)) (node (lf 4094074925) (lf 8043744288718243676218) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 114355853721660) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 7674638258362913259556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3457383) (lf 140751985377336) (lf 335889)) (node (lf 33538393350181) (lf 6863008545114027376684) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416069) (lf 1022401787203895308) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 972867688861040652) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 1035922479140667397) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 8412553062806469427246) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 124804636573718) (lf 7583965261) (lf 7583965261)) (node (lf 2056419) (lf 140751985033230) (lf 2056419) (lf 2056419))) (node (node (lf 1270064576834265098) (lf 963870384741597238) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 135802102669463) (lf 9371972909123995729972) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 140752723410980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 972891879056736282) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1144031962022789206) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 1035930176930496570) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 1022425979815510078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 1153030367264423972) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646737) (lf 3473779) (lf 14765719612) (lf 1646737)) (node (lf 1062946280693907620) (lf 9371783753541599313964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 745547) (lf 124809334849548) (lf 745547) (lf 745547)) (node (lf 8523735087) (lf 1153030365653811212) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570256915) (lf 837765197262700590) (lf 5570256915) (lf 5570256915)) (node (lf 12148170915) (lf 8412697177994545545262) (lf 12148170915) (lf 12148170915)) (node (lf 712787) (lf 124804905009178) (lf 712787) (lf 712787)) (node (lf 8523800631) (lf 7674674278363839266836) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 1144014369366392839) (lf 10403094669) (lf 10403094669)) (node (lf 66524279136281) (lf 8412634131997808754742) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523604059) (lf 1022418282294476848) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 118759604289568) (lf 3293455) (lf 3293455))) (node (node (lf 127005338427555) (lf 1035953267547095140) (lf 127005338427555) (lf 127005338427555)) (node (lf 12752191664) (lf 8855464088253328293964) (lf 12752191664) (lf 12752191664)) (node (lf 108807751456828358694338600) (lf 140752723673156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244349) (lf 120957419618342) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 990896382766727206) (lf 155653)) (node (lf 8486322024707362447494) (lf 1080989262411497479) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 17181376688) (lf 9371981929517390020684) (lf 17181376688) (lf 17181376688)) (node (lf 132506789388457) (lf 1044959921408114758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3424633) (lf 140752387293244) (lf 1138699)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 140754333827084) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 140751985016844) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 981880385338818606) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8486529190285791756334) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1130525562596212762) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 120956211658772) (lf 17114783959) (lf 17114783959))) (node (node (lf 120956615032972) (lf 963872583899070522) (lf 120956615032972) (lf 120956615032972)) (node (lf 11511308765289750265880) (lf 8412679167994082541622) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 936845486160740400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 17180360736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3424597) (lf 118759067451440) (lf 1204363)) (node (lf 15637749927) (lf 1144040757645852679) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342723) (lf 1080981566367072342) (lf 112713432342723) (lf 112713432342723)) (node (lf 614443) (lf 124809469689950) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3441023) (lf 8560226106682844512324) (lf 1155085)) (node (lf 105015240155303) (lf 8855473077860397006892) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 140754333843470) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057660081) (lf 7010510423617259749390) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238889312262) (lf 837768490630152199) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 9371765743541136310324) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 124807857881120) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502253116) (lf 1153011674626949142) (lf 25502253116) (lf 25502253116))) (node (node (lf 122056126677134) (lf 1144016568994218042) (lf 122056126677134) (lf 122056126677134)) (node (lf 11584834534455803985946) (lf 9371981917422762115126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 811043) (lf 1130517868027969592) (lf 811043) (lf 811043)) (node (lf 3293473) (lf 14765719584) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1105927) (lf 3440993) (lf 120958627577912) (lf 1105927)) (node (lf 11611234443) (lf 783720901215895596) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 1080989262948466788) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 1152999579327774732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 837764097751072812) (lf 1153043564356943952) (lf 11745222795)) (node (lf 62125695672361) (lf 7527091332868290822190) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436399631) (lf 1022439171136667668) (lf 5436399631) (lf 5436399631)) (node (lf 679987) (lf 990896381156114446) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 98964099989511) (lf 14563877015) (lf 14563877015)) (node (lf 30239992635415) (lf 8486466143189543338036) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1022418281489170468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 140751985098774) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 1026938371710943318) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 9371909862027747311674) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 16846094396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 7674674287159932289060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 936856480001851452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 8486322023603420708908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 1153012773467504652) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 94566926450732) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 7896125293534955274286) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 124809066496022) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 1153003977911222292) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1026920777309929479) (lf 12550627475) (lf 12550627475)) (node (lf 135801968320663) (lf 9372026952319524274228) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 124805710315558) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 1044953871141371930) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 1035947769988956250) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 8043744298613848326220) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 138003206357054) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211577) (lf 6789194543922755797030) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 1153030367398641702) (lf 286731)) (node (lf 3288670247) (lf 1144039658134208517) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 8412697199984778100822) (lf 13624713411) (lf 13624713411)) (node (lf 1049465172316979368) (lf 124809335406672) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3187075) (lf 8191246185913173721150) (lf 1812062219)) (node (lf 26941189316623) (lf 8855401020266358947884) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 1022408384407977998) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1153003977508569102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 8855473078959908634670) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 124805710135328) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1153029266679037972) (lf 16577650871) (lf 16577650871))) (node (node (lf 14765162636) (lf 1026922978548154426) (lf 14765162636) (lf 14765162636)) (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 1130525564072607792) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 891820483057057824) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1153030368069730352) (lf 1597587)) (node (lf 12416589993) (lf 1144046255204073477) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 8855464095949909688410) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056429) (lf 17181728984) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 94567060045829) (lf 120960776192070) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 9372026947921477763116) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 1022408384810631188) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419117745) (lf 7674638246268285353998) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429642899) (lf 963869285229969460) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 8412553066105004310580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 138002668584992) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 972878684648570902) (lf 2089087) (lf 2089087))) (node (node (lf 999903581216882830) (lf 1026932874152804428) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1126004372998078618) (lf 7896125300132025040954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859747) (lf 1044959920468590648) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 17181671456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3391845) (lf 990896383974686776) (lf 581639)) (node (lf 12550758563) (lf 7527082324569524437036) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 9372026979807314968678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 1153002877862707212) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 918828891043889196) (lf 17181671640) (lf 2214731791)) (node (lf 11216124826914795126800) (lf 8486322024702932336686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12322920488879407054918) (lf 1022401787874983958) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007267) (lf 1153030365788028942) (lf 2007267) (lf 2007267))) (node (node (lf 972878684850667668) (lf 1144013269854748679) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104703966975552176150) (lf 8486484157588052852788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374549144) (lf 1022424878559035428) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162371) (lf 999883785980084250) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 1035945570965700694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 981886981401952314) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 138003608223804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 118758262145060) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646727) (lf 3408241) (lf 999907975236206652) (lf 1646727)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 137998105018380) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 7674674273965792755724) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 810743599364210734) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 918829989548884014) (lf 3691421747) (lf 3691421747)) (node (lf 131955422757064) (lf 140754333909014) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1035927978913873974) (lf 14698373275) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 8412553067204515938358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 936839988602601510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 118758396182560) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 119855693889626) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833775) (lf 963882478497087564) (lf 140200551833775) (lf 140200551833775)) (node (lf 66528037642341) (lf 1022431477776384068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326265) (lf 828753594928267302) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1153035864956862502) (lf 1138821)) (node (lf 3825541157) (lf 1080990361923141637) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 9371927891819419615318) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 1044959922079203408) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3416479) (lf 8191291221909447508030) (lf 10403029131)) (node (lf 34637770743823) (lf 8486484153190006341676) (lf 34637770743823) (lf 34637770743823)) (node (lf 12248998395249496195084) (lf 1022421578547707918) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192074449) (lf 891790796242812942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925139) (lf 95666438078510) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 1144009971320422446) (lf 31339638464533) (lf 31339638464533)) (node (lf 22817685524) (lf 124806918242336) (lf 22817685524) (lf 22817685524)) (node (lf 1693419988264484920) (lf 999917874464931860) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12819062927) (lf 1035930175722176519) (lf 12819062927) (lf 12819062927)) (node (lf 1531963) (lf 981884782378696758) (lf 1531963) (lf 1531963)) (node (lf 6376005665) (lf 140754334122032) (lf 6376005665) (lf 6376005665)) (node (lf 3326231) (lf 936857579513495584) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3359067) (lf 120960776011824) (lf 106501)) (node (lf 3154485291) (lf 139646433427461) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878649892996) (lf 1035947769116541018) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056431) (lf 127558584336488) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 131950455947269) (lf 140752253927494) (lf 11611021453)) (node (lf 8781505959783715651750) (lf 7527082325669036064814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1022421578950361108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107209818288) (lf 828740400788733966) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 1026919680147488820) (lf 1677910037) (lf 1677910037)) (node (lf 1098979476296204436) (lf 7896125296833490157620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 16846127136) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884026638398) (lf 990896381692985366) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2885984291) (lf 112159112495180) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 8855355991966666555450) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134568226422340206628) (lf 124807723647036) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1153035866164822072) (lf 1630343)) (node (lf 26941055131661) (lf 8855247897879028072492) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 1022395190134030348) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 936825693675978764) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 981879285827190828) (lf 140752388325470) (lf 3288473613)) (node (lf 132503030849709) (lf 7527109347266800336942) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 120960775733262) (lf 2023651) (lf 2023651))) (node (node (lf 1270046982567772170) (lf 837769595309211702) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015777091751) (lf 8486529193584326639668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 124809066610724) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3416479) (lf 1153018271965249562) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499043) (lf 117656670634070) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564855) (lf 1026922977675739194) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266394310) (lf 17181728828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 1153025969217847332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3359091) (lf 999913472794427452) (lf 1646725)) (node (lf 130304007577741) (lf 8486340038001930223660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 909415) (lf 7674701295563557027852) (lf 909415) (lf 909415))) (node (node (lf 5570207763) (lf 819750798753185838) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 8855401021365870575662) (lf 3959840787) (lf 3959840787)) (node (lf 131955422724240) (lf 1022408385213284378) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121147447) (lf 1153012774004375572) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 100064484589622) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813337) (lf 9371783759039157452854) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 1044959919260631078) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 999895880608120864) (lf 3211535) (lf 3211535))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987719) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248542905) (lf 8855419052257054507084) (lf 17248542905) (lf 17248542905)) (node (lf 66528037642313) (lf 1022439174357893188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1153049059096592422) (lf 1138823)) (node (lf 7046897705) (lf 126452763656294) (lf 7046897705) (lf 7046897705)) (node (lf 5167980613) (lf 9371972927815693402198) (lf 5167980613) (lf 5167980613)) (node (lf 909387) (lf 140754334384208) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 3539325) (lf 1044953873557291070) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 8486529189186280128556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301387) (lf 1022431474152505358) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 140747018076174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832446984211) (lf 1144009971924451374) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464594523139899412) (lf 8043600170231632674868) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 52232641372183) (lf 16844816416) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 118757322391574) (lf 2089211) (lf 2089211))) (node (node (lf 14966513807) (lf 102263642062906) (lf 14966513807) (lf 14966513807)) (node (lf 33539064422427) (lf 1026920778652483638) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859683) (lf 1022421581366280248) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 140750776483872) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3490139) (lf 1153043562209460272) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 6641611587432091074604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687899719) (lf 1144034160576233562) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859755) (lf 140753059471464) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 810742499852582956) (lf 999917878491463760) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8855247898978539700270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1022431474555158548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 118756785750030) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 1035926879402246196) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 8855355988668131672116) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 17181728800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358756543) (lf 1153030366324899862) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 981902372551442437) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464044) (lf 8412679170193105797178) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074085041039229124) (lf 124808529051708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 972874287541518372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3539303) (lf 999920075904106552) (lf 598033)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 124803965255692) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 1153011673955860492) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1035922479140667399) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 8486340039101441851438) (lf 11879686313) (lf 11879686313)) (node (lf 663625) (lf 1022424877619511318) (lf 663625) (lf 663625)) (node (lf 2056403) (lf 999920073085534222) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 981884783251111990) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 8855473082258443518004) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 1022413883576811558) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 8191291202118238208026) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1144031961552699399) (lf 125906229469349) (lf 125906229469349)) (node (lf 2089151) (lf 9371981919621785370682) (lf 2089151) (lf 2089151)) (node (lf 9076870067985174806694) (lf 936853182742134846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 1153035864822644772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3506547) (lf 122060286967868) (lf 1384601)) (node (lf 8707655931444491223180) (lf 7896125292435443646508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 614411) (lf 1022439170599796748) (lf 614411) (lf 614411)) (node (lf 909359) (lf 8191291194421656813580) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 918829990421299246) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8486484154289517969454) (lf 12148170899) (lf 12148170899)) (node (lf 745555) (lf 1022424877887946778) (lf 745555) (lf 745555)) (node (lf 7986798679) (lf 972878684514353172) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328853) (lf 1144014369970962486) (lf 14832328853) (lf 14832328853)) (node (lf 66524279119897) (lf 8855355989767643299894) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 96763667513392) (lf 778327) (lf 778327)) (node (lf 3326223) (lf 140749836845088) (lf 3326223) (lf 3326223))) (node (node (lf 127005875364007) (lf 1035953265466703879) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750240546992) (lf 1026932873280389196) (lf 140750240546992) (lf 140750240546992)) (node (lf 108807751488355205487591464) (lf 1130517868967493702) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309885) (lf 1044926379994873894) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 8191210143922015158310) (lf 155655)) (node (lf 8486322024707295297670) (lf 1080989263955099748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 1080976068808933452) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461640) (lf 118761215254608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3449251) (lf 140753058463804) (lf 1006739467)) (node (lf 26941189349415) (lf 8043744281021662281772) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698504331) (lf 1022399588314824718) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1153049057351761932) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1026916381478387758) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8855464071760653877294) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 140747420958740) (lf 17114783927) (lf 17114783927))) (node (node (lf 14765211796) (lf 981886982274367546) (lf 14765211796) (lf 14765211796)) (node (lf 11511308765289616048152) (lf 8486466144289054965814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604059) (lf 1022431476434206768) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 118760006991904) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3473749) (lf 140749300006960) (lf 1335435)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 125907571876035) (lf 9372026971011221946454) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355938164704931299370) (lf 138003609223262) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 42334217674763) (lf 3473791) (lf 1044953873959944260) (lf 42334217674763)) (node (lf 97318524477583) (lf 1035922480349102124) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 124804502126612) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 7674593210272011567118) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282175639) (lf 918833285130780677) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025301) (lf 7527109350565335220276) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 138001997414432) (lf 122610110881991) (lf 122610110881991)) (node (lf 3113020) (lf 990883187553255446) (lf 3113020) (lf 3113020))) (node (node (lf 122058542629014) (lf 963882479369502796) (lf 122058542629014) (lf 122058542629014)) (node (lf 11584825526706189451290) (lf 1080963974181027894) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876195) (lf 124809066774584) (lf 1876195) (lf 1876195)) (node (lf 3424547) (lf 122060286967840) (lf 3424547) (lf 3424547)))) (node (node (node (lf 122887) (lf 3490145) (lf 999900278654730296) (lf 122887)) (node (lf 11745452195) (lf 9371729710346070769708) (lf 11745452195) (lf 11745452195)) (node (lf 127008023044291) (lf 9372026978707803340900) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 918828887084204037) (lf 1153049061915164752) (lf 783705509597364358)) (node (lf 62125695672337) (lf 7896026214343152943150) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376005647) (lf 1130525562193559572) (lf 6376005647) (lf 6376005647)) (node (lf 1666396739890462770) (lf 1153025967741452302) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393365) (lf 98965107179572) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 8855401024664405458996) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376776) (lf 90166597746724) (lf 14564376776) (lf 14564376776)) (node (lf 9408965512754617893054) (lf 999920073622405142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528357404707) (lf 1026938369496236039) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216672815) (lf 8412697184591615311930) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 14764761148) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 990893084097576996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3457387) (lf 140750642249788) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 8855256905078282829868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1022418279878557708) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 7674638245168773726220) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 94567060668460) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8043699246124900122670) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 124809334931478) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056518695862450) (lf 1153006176934510612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 1026920779659116598) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 1144013269855305780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1022421580158320678) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 140751985131546) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 1035947770123173978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 8412679180088710447180) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642343) (lf 124809335259198) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227961) (lf 972874287675736102) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 972891879862042662) (lf 286739)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 8486484176279750525014) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110232232) (lf 138003474939984) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2885804043) (lf 3219847) (lf 1153030369009254462) (lf 2885804043)) (node (lf 34637904994319) (lf 963864886311043116) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 1022418280012775438) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 1153006176531857422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556974613) (lf 1035923580867362862) (lf 3556974613) (lf 3556974613)) (node (lf 33538661834773) (lf 9371981913024715604014) (lf 33538661834773) (lf 33538661834773)) (node (lf 981902380672499858) (lf 137999849668640) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1144050110474928310) (lf 1153030366190682132) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10403111055) (lf 1026922976333217799) (lf 10403111055) (lf 10403111055)) (node (lf 12416622761) (lf 8412697182392592056374) (lf 12416622761) (lf 12416622761)) (node (lf 17114587355) (lf 1044959919931719728) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 118760409694240) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3424599) (lf 972891880533131312) (lf 1597603)) (node (lf 15637815465) (lf 1144046255673950320) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 1026940569861783642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 17181925592) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 95666437472263) (lf 999917877820375110) (lf 11610988683)) (node (lf 105015105872015) (lf 1144008871808794668) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1022418280415428628) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014928) (lf 972874286065123342) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429905047) (lf 981883683739484212) (lf 14429905047) (lf 14429905047)) (node (lf 1098979476296319124) (lf 8855274923874838855732) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 15235481632) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640414) (lf 990893083158052886) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 158331889188880) (lf 1026932871938015239) (lf 158331889188880) (lf 158331889188880)) (node (lf 1126004372998013082) (lf 8043699252721969889338) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 140752723574840) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 140752387293216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3424613) (lf 1153030368606601272) (lf 1171591)) (node (lf 12550758539) (lf 7896017206044386557996) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575462789254) (lf 1144040757646000230) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194605) (lf 8191029985643268849676) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 963864887183458348) (lf 1044957173837004894) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 8855256906177794457646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182422974478) (lf 124804636344342) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007251) (lf 972891878251429902) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 8855419039062914973748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374549144) (lf 1022425978070679588) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 140747823382554) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 1035945571099918422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564859) (lf 9371927876426256826426) (lf 1564859) (lf 1564859)) (node (lf 108203214782563297027211302) (lf 127550328954940) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211569) (lf 120957285400612) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3441009) (lf 1044943972181000252) (lf 1187973)) (node (lf 95119232770189) (lf 7896044227642150830124) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 1022421578413490188) (lf 14564335817) (lf 14564335817)) (node (lf 925807) (lf 1153022669072302092) (lf 925807) (lf 925807))) (node (node (lf 1543675923) (lf 810743599498428462) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9371864819434403758126) (lf 3959857203) (lf 3959857203)) (node (lf 114912656949392) (lf 124804904779802) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523817079) (lf 990882087907393556) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 1080963973643681797) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 8486340043499488362550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1022431475763118118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 140748628738080) (lf 3244301) (lf 3244301))) (node (node (lf 30239724199971) (lf 119855828107354) (lf 30239724199971) (lf 30239724199971)) (node (lf 17114325175) (lf 9371909871923351961676) (lf 17114325175) (lf 17114325175)) (node (lf 62129454227529) (lf 1130517868833275972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 7674674288259443916838) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 120960775929894) (lf 1204357)) (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 1130531063778312272) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3441021) (lf 1153035866567475262) (lf 11476770955)) (node (lf 34637770711055) (lf 8855419034664868462636) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386380) (lf 1022424877082640398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192074417) (lf 936826793187606542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957909) (lf 95666572296238) (lf 12147957909) (lf 12147957909)) (node (lf 33538661720085) (lf 6863008549512073887796) (lf 33538661720085) (lf 33538661720085)) (node (lf 186922480205844) (lf 138001057775648) (lf 186922480205844) (lf 186922480205844)) (node (lf 206716307161144) (lf 1044953870738718740) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 14966546575) (lf 1080966174076698682) (lf 14966546575) (lf 14966546575)) (node (lf 34638710399027) (lf 9371927874227233570870) (lf 34638710399027) (lf 34638710399027)) (node (lf 23623090256) (lf 101161714024504) (lf 23623090256) (lf 23623090256)) (node (lf 3162395) (lf 118760543928352) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3391835) (lf 999917876343980080) (lf 172037)) (node (lf 3959791659) (lf 139646903238776) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 9371981937213971415130) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 17181671523) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 9060679685) (lf 1153043563685855302) (lf 13758505101)) (node (lf 8781442908838841073806) (lf 7896017207143898185774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 1022424877485293588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464106941382832) (lf 972878684111699982) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797335) (lf 1035926877187244037) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 8043699249423435006004) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 138003608223776) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884494345342271550) (lf 1153025968278323222) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 87650737709102135901454371) (lf 112159246712908) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094124085) (lf 918836586618650682) (lf 4094124085) (lf 4094124085)) (node (lf 13134568224772871192612) (lf 108858295500860) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 139271) (lf 3408231) (lf 120960776077368) (lf 139271)) (node (lf 33538124898341) (lf 810742498980167724) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416071) (lf 1022398488668962828) (lf 5436416071) (lf 5436416071)) (node (lf 893005) (lf 140746883858444) (lf 893005) (lf 893005))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 140753059414120) (lf 5435957261)) (node (lf 11879702697) (lf 7896044228741662457902) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 1022418280549646358) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 999917874062278670) (lf 2023635) (lf 2023635))) (node (node (lf 1270064574753816586) (lf 918834388467810358) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015777091735) (lf 8855464075059188760628) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 124809335046180) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 1153022670011826202) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565667) (lf 117656804851798) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325175) (lf 9371972912422530613306) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266394278) (lf 17181925436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 7674728330355460833316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3391859) (lf 1044949469739221052) (lf 1253521)) (node (lf 130303739076749) (lf 8855274919476792344620) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 1130517865075179532) (lf 630859) (lf 630859)) (node (lf 7449927727) (lf 972881982512414732) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 837765197128482862) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 963865985822670894) (lf 12282405043) (lf 12282405043)) (node (lf 1080978823225868432) (lf 1130494776270176282) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800679) (lf 7674638249566820237332) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 100064618807350) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 7896125297933001785398) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087639) (lf 140752723427366) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 140749299908640) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120682653817520134) (lf 1144034161180262490) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248542897) (lf 9371927886321861476428) (lf 17248542897) (lf 17248542897)) (node (lf 66528037642281) (lf 1130525565414785092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 882796790993616934) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8560118009296671146032) (lf 1204359)) (node (lf 11342766245) (lf 126452897874022) (lf 11342766245) (lf 11342766245)) (node (lf 6778593349) (lf 8855473100950141190230) (lf 6778593349) (lf 6778593349)) (node (lf 909355) (lf 14765719651) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 3359103) (lf 140751985426494) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 8855464070661142249516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 1130517865209397262) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 7674584203072756809742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256632912558071889926) (lf 819754097153851444) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 8486322028001467220020) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 124807320944672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056411) (lf 120956345647126) (lf 2056411) (lf 2056411))) (node (node (lf 14966841495) (lf 1144016568389681157) (lf 14966841495) (lf 14966841495)) (node (lf 34638576115739) (lf 9371972910223507357750) (lf 34638576115739) (lf 34638576115739)) (node (lf 827491) (lf 1022424879901212728) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 118761215098912) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3318163) (lf 891813885987225656) (lf 1220741)) (node (lf 11745468587) (lf 6715398563727063498796) (lf 11745468587) (lf 11745468587)) (node (lf 6912925767) (lf 8855473108646722584676) (lf 6912925767) (lf 6912925767)) (node (lf 2056395) (lf 639588115048153100) (lf 2056395) (lf 2056395))) (node (node (lf 3154255887) (lf 819749699107340332) (lf 140751985573968) (lf 3154255887)) (node (lf 1450033) (lf 810743598491795502) (lf 1450033) (lf 1450033)) (node (lf 6376005707) (lf 1130517865612050452) (lf 6376005707) (lf 6376005707)) (node (lf 974899) (lf 999877188910546958) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1080962875541815348) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 918833288083767348) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 17181925408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 990906277297782806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476983971) (lf 981902375437156438) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 8486466146488078221370) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 138002668585020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244331) (lf 8560081973902582349860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 335897) (lf 3309929) (lf 140752253812792) (lf 335897)) (node (lf 33538393350157) (lf 7896026213243641315372) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 137998104789004) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 7674593209172499939340) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956877) (lf 1035922481355735084) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 8855274920576303972398) (lf 132503030833321) (lf 132503030833321)) (node (lf 925777) (lf 1022425977131155478) (lf 925777) (lf 925777)) (node (lf 2056371) (lf 140752253468686) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 981884783385329718) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 1035926878395613236) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350227) (lf 1022418281623388198) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178761) (lf 1153035864151556122) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309487) (lf 1080966173204283450) (lf 105015911309487) (lf 105015911309487)) (node (lf 1908841) (lf 1022431477373730878) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 140751985213476) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3252619) (lf 127557845188668) (lf 1646745)) (node (lf 1062946280693907596) (lf 8043699245025388494892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980291) (lf 1130525561656688652) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 1153035863212032012) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 963865986695086126) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8855419035764380090414) (lf 12550856883) (lf 12550856883)) (node (lf 680003) (lf 1022431474957811738) (lf 680003) (lf 680003)) (node (lf 7986798647) (lf 990893083023835156) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328845) (lf 918836587491065914) (lf 14832328845) (lf 14832328845)) (node (lf 11511025036863824265240) (lf 918834387595395126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 124806381404208) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 108856349261856) (lf 3178773) (lf 3178773))) (node (node (lf 6715398561535624495238) (lf 1035953267681312868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17181425848) (lf 9371972922318135263308) (lf 17181425848) (lf 17181425848)) (node (lf 132506789404901) (lf 124809066889286) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162431) (lf 140748628918310) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286727) (lf 3227973) (lf 1153029267886997542) (lf 286727)) (node (lf 1384489) (lf 125353252028516) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 9372026965513663807564) (lf 4765294659) (lf 4765294659)) (node (lf 1080992019110461608) (lf 124809066971216) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812045835) (lf 3473785) (lf 972886383914434622) (lf 1812045835)) (node (lf 26941189349391) (lf 8412679162496524402732) (lf 26941189349391) (lf 26941189349391)) (node (lf 981896882577490058) (lf 124804099473422) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114718383) (lf 7674512145478718750734) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 1026916381612605486) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1026916380605972526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 140754333941786) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153025968144105492) (lf 16577781975) (lf 16577781975))) (node (node (lf 14765211788) (lf 981886982408585274) (lf 14765211788) (lf 14765211788)) (node (lf 12416639157) (lf 8855401025763917086774) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 124809066709040) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 120959030247456) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1153025970023153712) (lf 1597579)) (node (lf 12416524453) (lf 131950321795184) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 1144031961552978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958125) (lf 127558584303720) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 990906280519008326) (lf 9887652990688889487364)) (node (lf 131403519221927) (lf 9371981911925203976236) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 137998641659924) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419314353) (lf 972868788506902542) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429659287) (lf 918833288956182580) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 7896044232040197341236) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653084887) (lf 114355853721632) (lf 135804653084887) (lf 135804653084887)) (node (lf 25502253116) (lf 1153012774138593302) (lf 25502253116) (lf 25502253116))) (node (node (lf 122058542629006) (lf 963882479503720524) (lf 122058542629006) (lf 122058542629006)) (node (lf 11584834533905444192282) (lf 9372026953419035902006) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892579) (lf 124809335210040) (lf 1892579) (lf 1892579)) (node (lf 3522851) (lf 17181638688) (lf 3522851) (lf 3522851)))) (node (node (node (lf 188423) (lf 3514795) (lf 140749836877880) (lf 188423)) (node (lf 12550791339) (lf 6715425585324827770924) (lf 12550791339) (lf 12550791339)) (node (lf 963880284776317062) (lf 1144039658134372452) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194661) (lf 666609714691473420) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 918828890909671468) (lf 122060556402782) (lf 1187857)) (node (lf 11215841098488869093392) (lf 8043600166933097791534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5033746447) (lf 1044959918052671508) (lf 5033746447) (lf 5033746447)) (node (lf 2023669) (lf 972886380693209102) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 1144013269854748677) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 963869284357554228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 124805576097828) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249067249) (lf 140752253534230) (lf 17249067249) (lf 17249067249))) (node (node (lf 55528894341157) (lf 1026938371845161046) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432213954964701230) (lf 8486484160886587736122) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273252903) (lf 122052435230780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3285391) (lf 936857579513495612) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 819749698234925100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 76972458213388) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 972874285930905612) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1144008872278605868) (lf 14027202705) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 8412634127599762243630) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 1130525562327777302) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443547829) (lf 118757188173844) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 1035927976698888197) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 7527109351664846848054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1022424878693253158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 1153043560733065242) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855876) (lf 1080983766262743130) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 8486466156383682871372) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755017) (lf 1044959920871243838) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277113) (lf 8560081975002093977638) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 990906278371524646) (lf 548883)) (node (lf 7046766631) (lf 1144039658134208519) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 8855419057754612645974) (lf 13624729795) (lf 13624729795)) (node (lf 1080992018976014504) (lf 999913473130086480) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5033385995) (lf 3375485) (lf 972891881472655422) (lf 5033385995)) (node (lf 61027123601455) (lf 9371909854331165917228) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162573) (lf 78071969841166) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992432) (lf 792711602964267022) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1080959576134516782) (lf 33538930286629) (lf 33538930286629)) (node (lf 5570600981) (lf 124806381305888) (lf 5570600981) (lf 5570600981)) (node (lf 66528440295481) (lf 972891878654083092) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12819062935) (lf 1035930175722176517) (lf 12819062935) (lf 12819062935)) (node (lf 12416622745) (lf 8486484158687564480566) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 140749300326448) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 1044942872669356064) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 8560226095687728234544) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1144046255204073479) (lf 15637881001) (lf 15637881001)) (node (lf 1026930679425286276) (lf 9371972930014716657754) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 124809469722718) (lf 1941675) (lf 1941675))) (node (node (lf 13758472331) (lf 112159246352389) (lf 140751985492038) (lf 13758472331)) (node (lf 131403384938639) (lf 6715425586424339398702) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 81370504724500) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464107210014896) (lf 990888684574605326) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7896026202252887867526) (lf 1026919680013271092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 837768494790950964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 16846094368) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563640382) (lf 1153022669743390742) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1335331) (lf 1035940071326973957) (lf 1335331) (lf 1335331)) (node (lf 1126002723126591642) (lf 8412634134196832010298) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 124807320944700) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 140753058463776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3457381) (lf 972891881070002232) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575395639430) (lf 1144046255204139120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 1153003977374351372) (lf 893029) (lf 893029))) (node (node (lf 5435957263) (lf 963864887317676076) (lf 140752388292702) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 819750797746552878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12322920488879407054862) (lf 137998775877654) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007219) (lf 990906276760911886) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 837769595174993974) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957927) (lf 981883682867068980) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564262040) (lf 936838889090973732) (lf 14564262040) (lf 14564262040)) (node (lf 3260675) (lf 1153011674895384602) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044227608580) (lf 1080981567239487574) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 8486529196882861523002) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 127558583386172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 140748494700580) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3457393) (lf 140750776483900) (lf 1253509)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1022424876948422668) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 118756651532300) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 819750798618968110) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8043744282121173909550) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 137999044313114) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147495) (lf 1153011674492731412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1080963975053443126) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 124809335062566) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 936845484885409824) (lf 3260685) (lf 3260685))) (node (node (lf 56628540203047) (lf 1144034160575987717) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 8412697194487219961932) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 124809066872900) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 972878685722312742) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 140751985229862) (lf 1335429)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 140751447810128) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3473789) (lf 120960776126526) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 981879284820557868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 1022425976594284558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363537) (lf 118756785520654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810731505810817156) (lf 1144009971790233646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363464596172608782372) (lf 7527091336166825705524) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 22817570836) (lf 6644269088) (lf 22817570836) (lf 22817570836)) (node (lf 1693419988264484920) (lf 140751985082388) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14966841499) (lf 1080966174210916410) (lf 14966841499) (lf 14966841499)) (node (lf 34638710399003) (lf 8486529194683838267446) (lf 34638710399003) (lf 34638710399003)) (node (lf 23623090208) (lf 124806918275128) (lf 23623090208) (lf 23623090208)) (node (lf 3195163) (lf 999907975236206624) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3440987) (lf 140751985311792) (lf 303109)) (node (lf 3959808043) (lf 139646433427463) (lf 3959808043) (lf 3959808043)) (node (lf 5839069255) (lf 1080983765390327898) (lf 5839069255) (lf 5839069255)) (node (lf 1958059) (lf 1130531064717836382) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 783720902088310828) (lf 1153049061244076102) (lf 13758734477)) (node (lf 8781505959783715651726) (lf 8043591159733843034158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 1022425976996937748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818463007429755056) (lf 1153022669206519822) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 8412634130898297126964) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 127558583386144) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953183) (lf 1153029266813255702) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11208532131) (lf 1144026464464650316) (lf 11208532131) (lf 11208532131)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 134705812644005) (lf 124807857881148) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227943) (lf 6789194542823244169252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204817) (lf 3424615) (lf 999917876880851000) (lf 204817)) (node (lf 24741897609229) (lf 9371756731943835041836) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028807) (lf 1022399588180606988) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 7674584201973245181964) (lf 892973) (lf 892973))) (node (node (lf 3288604689) (lf 1026915282100977708) (lf 1153049062854688862) (lf 3288604689)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 663629) (lf 82470016352278) (lf 663629) (lf 663629)) (node (lf 2023603) (lf 1044953870336065550) (lf 2023603) (lf 2023603))) (node (node (lf 1270064576834265106) (lf 918834388602028086) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101717107859607) (lf 1026919679140855860) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1044959919126413348) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 140747823611930) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 1144031961552699397) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564847) (lf 8855473085556978401338) (lf 1564847) (lf 1564847)) (node (lf 8781695141208057757862) (lf 1022424880303865918) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 1153029267752779812) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384593) (lf 3424627) (lf 140751447654460) (lf 1384593)) (node (lf 792728653582860428) (lf 837764096744439852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107537483) (lf 124809066414092) (lf 6107537483) (lf 6107537483)) (node (lf 1040495) (lf 1153025967607234572) (lf 1040495) (lf 1040495))) (node (node (lf 3422740499) (lf 837765192095219719) (lf 3422740499) (lf 3422740499)) (node (lf 12550840499) (lf 9371909855430677545006) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 84669039607834) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1153018271562596372) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 1144014369836744758) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 8043699250522946633782) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 140754334040102) (lf 778331) (lf 778331)) (node (lf 3260687) (lf 101159096746016) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120685952419553286) (lf 1035953265466703877) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 17248493745) (lf 8486529206778466173004) (lf 17248493745) (lf 17248493745)) (node (lf 108807456308923179341512744) (lf 1044959921273897028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195197) (lf 118758396362790) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1153022671488221232) (lf 1335431)) (node (lf 11879653543) (lf 1144040757645852677) (lf 11879653543) (lf 11879653543)) (node (lf 6778626117) (lf 1035945570093285462) (lf 6778626117) (lf 6778626117)) (node (lf 811083) (lf 15235514584) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3383707) (lf 999920076306759742) (lf 13624369291)) (node (lf 97318524510375) (lf 1026915281094344748) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 124809066430478) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347153) (lf 1153011674090078222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777027746147745798) (lf 819754097288069172) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 8855256909476329340980) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 138001460477984) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056379) (lf 140747554947094) (lf 2056379) (lf 2056379))) (node (node (lf 14966841487) (lf 1144016568860000314) (lf 14966841487) (lf 14966841487)) (node (lf 11584834534455804051498) (lf 8855473083357955145782) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 843875) (lf 936849884207251512) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 999913472794427424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3375457) (lf 936849882932019256) (lf 1351813)) (node (lf 11611234467) (lf 6862972516317008347180) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 1035953266674679908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 7674485122781442850828) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 819749699241558060) (lf 999920077514719312) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 9371756733043346669614) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436432399) (lf 124809066479636) (lf 5436432399) (lf 5436432399)) (node (lf 811091) (lf 140747018305550) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 98964099989509) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 9371864822732938641460) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1153035863883120662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013854883) (lf 981902372551442439) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 8855401027962940342330) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 14496325692) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 1153018272636338212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598041) (lf 3342697) (lf 1153043562746331192) (lf 598041)) (node (lf 33538124849165) (lf 8043600165833586163756) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1022407284762116108) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 972868788372684812) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 1080958477495304236) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 837765196256067630) (lf 11879686289) (lf 11879686289)) (node (lf 663569) (lf 1022431474689376278) (lf 663569) (lf 663569)) (node (lf 1859795) (lf 1153043559927758862) (lf 1859795) (lf 1859795))) (node (node (lf 1532059) (lf 1026920777309929477) (lf 1532059) (lf 1532059)) (node (lf 135802505322663) (lf 9371981916323250487348) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350219) (lf 1130504672680280102) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 120960775831578) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 1026940570734198874) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 62129454243941) (lf 118760007295038) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 1153043561404153892) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3375481) (lf 17181638716) (lf 1646761)) (node (lf 1062944631225090188) (lf 8412634126500250615852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698520779) (lf 1044959917515800588) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 120960775716876) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 963865986829303854) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 981880384332185646) (lf 12282388643) (lf 12282388643)) (node (lf 679955) (lf 1130517866014703642) (lf 679955) (lf 679955)) (node (lf 7986667575) (lf 1153022669609173012) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832279693) (lf 918836587625283642) (lf 14832279693) (lf 14832279693)) (node (lf 11511308765289750364184) (lf 9371864823832450269238) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1040479) (lf 1022421580829409328) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 114354578489376) (lf 3195157) (lf 3195157))) (node (node (lf 8486285992611741450374) (lf 1080989262411497477) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17181425840) (lf 8855473095452583051340) (lf 17181425840) (lf 17181425840)) (node (lf 132506789404873) (lf 124809335324742) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c902c88f0e45480e38f824707960eb2900c2470c8547fe422919d236547f60af91e4a3c31c7c12383e50d0e47828fcc66523f147ee12091f9816e09f28ced19d106547de44f8832a367155c2aa861b236547d633b8732a3e719fc3a151f18df21cc2422c89d11421d6c3a9888f106a47c23abc757108947c62ab91ef8c2a1c828f6c66b0df21cb28f5d1c9167947a632b8a54a35f1c7c8d751e786e245f28f2c71f05fa0f7c1d551e38cae15268ea872c8a8b151403e8548a2331c7c1f387448fdf1c7c1d7417782ee44645b286410fdd1f0e8bc87c2a23305dc31b871f22322d3c1e785730e8a1c0c2ba8b46a23305dc126824b0c8215cc38f8945128205d486f4177a23205dc5b285730e3e0f9c8f0c74507531b5c1d45119a3c22d1c0bb8b650ae61c7c31a8581169e05d41f39119076147860bb8b650e0615cc38f83e70e8a18d48ef8577169d477e38f817523591506385812d06dd05de38f83cd02ee0ea229dc5410daa14ea8eec6790df20f14397417786061fbc0bb91db8b0a2d3a3f7c71f0fdd476639087c923af1bd4338872e8b9b167c2e651d58f921c9a0bbc483090a190438f8945128205dc0178305076215fc1f38b64a3a70f9439f51d187d61cfa8e7c223043a16f28e6c5a70b5607fa431c75b10c218923e2c625052e218c44987c4a3971894447889f10c120ee3ab883aa39319548e251c78cae47162c28721111e1d6c419889d222d470e4498834a38312148df4177813e05dc8dfc483005d46f6240847d005d13c62788834a377137434851b9877a0f1459082fd22431c7c89051898cca46228dbc4dd0d1946d642b88a2a3671aec39651b18b5216ac01751af879a0eb28d6c5030b1615b28d5c6f70b0e1cb28d4c897234f21c440a51a58d1e468e448889310d546863329156a33f22748cec75b111e1c82878c70b025a0da23f7c5730b0a161c5a78b4702ea43c23e4d17911391d562cf87ef0fe61d4c3aa87c510aa219414e87c90b99466e37185428f93131c31247598eb21f228ccc3bd07f1215e4428856a32f18dc3138278a32b18dc31983a8a1df43bc3125193887a17328c8c85910e220ba8bad175052d463e3128839231b21c4432518b85c209e28c4c0b704fd461e177839ea30b185c3118691050e133a8c1c23705de0e9a8c0c5030e16162c0968542a2ff11a42a7517d857a0fe28bdc83322f3227c44747c790e21f1a8bbc23707860a7439a91758f8e21c4452517381f6045a8b8c38300c61f9c3b1c8670ec5173e2048448854f01442e782a703fd0cce01f821d036e078a194c3290d9e0cca8b7c051043e0a8c0fe516d911a1e720acc5030acd055e0ac800902ad45ae06881aca2d3040407f86e4a2cf0bdc1d4516585ea0da286ec70921b9458e09e8e96a2c31b5c3718538a2bf00f40a28080a29b1744232914ca2bb06dc0f081df0dce0cb28adc1b703c14566029915887430edc1d04f9980a208f411f81fe9f1f087c10e82789f173e2c7cc84531f1d3e2e22b845b1f1545662078446a1b7436c226845f08c212c28abc71f0482190a8a6c0512299455610b837c8003002c00082130391454e11e866522a311fc321514f911a1f328a6c201005a112a8a5c46109e5452623786a50c191eae44687aaa28701448a15147843a01440db8200a28b0a8c8a051438402005c040514180a2087c101480d9116203289fc68707b21cfa89ec46f010144ee89d8729111e1d6c3f68873073e1884362513b8c26185c362839f0fe321dc44287f0a2730f34889513780ea151a0b9c4f90a3905be0b78173005d44d6281871d0ada120c2245133913e1fb2898c38b0a9d44be17786f9074e44b6883872ea257443c2ca44f18ea62282275c4eb00f213c288dc4d708ea125288cc6e30ad9437e86f856ca2271c7c87b510b86e20fe2880c59d0ca64402551cc4b1546223c3ad8819106622742bf910b17fe446438e856f2225442e88d857f08ea43a461881610cee135c39984cf077a02ec0d34aa39546442c390865517fd44a617b8330a21702dc33287250e42193c61e85a5221644a45ad81dd0502170c2de822d08521832894c3b517ae447638f815f079a43da885c7210c9e30f439286cf0dce2d6c1da8bd702be442a88ac0a3038609fa551d11d1545444e0b091150afe159c28191128b7716942dd51278f1a21f43ba512587f2070c15e8262a2471c7423f856aa23b44743ad888f21c944766258833113a15fc88e512182be0eaa88ecc4b223619dc399872d077a1aec37b86f9223a30745cf911f825a069288ec14d02c21554618511b8ae6445488ccc31222f19dc23c872d0d76154a88ac5730b16444e60e86f7222319dc396510fa1ce20fa886c427005d442e38f83af0482439455143a38cae0ee439143a187421d6c44783a30fde1d4c45091098e66184439151079142441644987ee87431fb444e83a10d7a1cc2881c2ed073d44060e385b487470e8c30b8722a1ff1c7c1d450fd88d6183287dc833106a1d6c3a9888f114243e639086110e5943de12083aca1eb0dd438a50f390fe1c52878c5030ad943be4498862a1db0f6c3a150eb85de0e92874c4fb0aa5439e44f889ca1cb195c39050e38ad61b8c1d750e18ad6437e284850b005d43762d3868503f6176a86dc40f089d436638287448c0f15ec23a843d09951816302807f0c0d) (ReplayFast.packedGroup 6 0x169c2e941df807e077a0f3c03f03cd078e01f81e283cb00fc0f2442d808210b2215c041085510c60208430885f01042174433808210ca1d5c71f07550eb638f83ac8b7f16942df45c38b4a170a942c65f250948a638e9228a39b01448e652af84ba096472d52ad887a42da3a5c74b00214aae04e86428823112c2d484110dc9141e2828507005d4aa631d8639014246c2834c18b030a024c05c4ff9a0d2171c7fc52a78ce2172a952c40f08914a8e026805105694a8632981c704c54a7e029853aa53b11d426b84cea537118c2348414a533013c028836ea52f167c33a86fd252d4a4611b922f87864a42448d22f11214a5e0f785caa52b00ec01f9293117624841dc88c0a5270b8414052918cf21d42902c64f24094a3e32787229f630b84120827a9e433f04790833f1f611f5e3eb87bf90e21efa946cfcf1e0a0c4c823528b88f243a2903c79502a5440e11b9102a2f307a415e82968ea31c8c8bc8750903b21c440e47eda40e1fb2944c237077e0e7a943c03d007e44a2427c317109e21c43eb5285807600fc169823d04f54a0e31b86b28fe31fc43625281838e351a93fc2091ae5497e92f8062a4fb0a8415483b0a4f7018c92f80aaa4f304348b852778cfe1cfa93ac67d0ba949ce2c79214906720cc44f9271907e1652937c68105b21aba936c871109d49ae2bc91e28b9319c42e4476190fa1d84031524580c649140e45269909a221444a5267854607fa932c5250a5606a23c4c88b0f11494e42c883890eb224c43a86c4a29f494c3c6477f911a1dfa3b5c76b229e0b3a931ca57076a29e2930c063014e497e927875ea4bb03b408f525b8aee1c7438d92598afe15ec6095257835a45b68b6876aa4ab228c3edc8850fb521de44288770d891dc64458770a4a721f43cf52518df614748c885c8a49f22343b548bb876e0ed445d524d85c2100a925c76b111a1e2a924c4170a21491e40f8512a48b1eac3af5243809a0aea3d6c87d0f5949065068a11010148e60708080a46f0524040523585ca0b8c04052338d020ada8f8d1ef21d1476e2818411088d474e914856b0c86142c284824321ef08fc01750ed82be43da4a1c305060646f240ac71b0d0e474a1d4c71b0e021a0c39f4177878247c2052c815165e05dc5b280a50c5e18ac31383cf07521cfa416c8851059218607380808feb20043fa4815a1da20545b29235111e227c419858d12862d3a40ad0ed0ae6218452a865f16c219ac8ed88150e59476e4308a550cbe2d8433590ed0ae6476c40a8732a3b71bd45ae86f9164218bc31383bd07862af40fd913185a20aca876c0a510c229548768b6523b625148988b4724661be459083d3025a0ffc16882df034a06a40ae80c4a467218452a865f16c243b45b2866b102a1cba8edc3bd07862af48c6c2d107fd44c64308a550cbe2d848768b650cd620548d550ed814a18ac31390ec913b1f7442cc87110b12186430889f111e48d2312c625231a1fca430c3b70fda21845a7913116ca22748ed858b0cee46ac5a351db90c22d3c1db87ed22622d940b080a50c5a18ac8d68b470afa151486751878782461a898c2350b1a43ac91b8b2090c320cc3f68235076e0294315862710c22d944a18743246e0ef48c38b209287163c5a3893f88f248c2430c2350cee218432291c9167a19845ab859d08f21892052d23316ca02945a7893f16c219748f5493fa4662d9449f80a523b524fe9198b650cd605dc597862f0c4e2054396873324561bac37c86f7077a0f0c5ae8b21168e2af40fd812d05660fdc1b648158c8a467a052d233014a295432f87488ea322743f685fb8e5e071635e839e814b48cc5b28177165e08d41db9235112a2214411889710e220544278645128624fc898861b0c3219ac3388b610cba196c59e8b57083e12442d885b5092e117410a81c5014a17ec42e883d0ea2144427e84ff002144c6447889f0fda48cc5b28177165e18b43159239168e44c435e83a5029a46b2898c503113a1fb49198b6502ee2cbc316862b0e5a1cbc2b983bd078215b4590814d230204b438583a50a7a0ba4231913121e148e6447889f113a48cc8d58b64a46748cc91c8b4ea47f21042cb523da266223a91dc68f057a0aca91cc58d0c5a18ac313816107b648e2875c2ef0c5a18ac31390eb073e05341de92398ada1b543a252378c56189c1f690d8a46748d4447889f106611e491952358c8a1c82919c62b0c4e0f6c9188b470b1e1c0c3a252318a0215d42a9522f91262102916c16b2405444e0b591129033227c40c51938b3e464a915c6f50ce21cb2914c6390dbe15aa913c43d0b9146ce42291b282ef057c0bb9203157946e6299836ea35f1c7c17e83c90761438e2358080906b169c33e86428eb7134c2ee86ac82ef46e433c817723fa2c8437c8735113a1d6c4478753169e05d439091af0cae090452a43af8e3e43841d790e306060c148e0475389f605dc8dc867923fa2c8437c873511421d4c41a922588f2154a3cac88b0f29488e3d087638ec6018a870c71f0c82092c12690e0a4431e7c3f2c87d0fc9487e0af92028fd320f43f4521d8a02147a90dc65d0d594866335872ca42f1a04359486590ca189290ac67f0e79484e34082b2a4231c0c39e51bf8e3e1b8c1818305237e15b2907c71f0ace1b8c1d8520d8ea62242905c4d90d21482632a919ea40f)) (q (ReplayFast.packedGroup 6 0x229c44c87330c221c829cac4d717654e4e17e86e4a7230bf41e490fea71f071c2d9538d876a440a439c7050d0e21ca9c5c2ff03fd4e2611e82b6a70f03440555385836e46229c1c3b515754e060e38316a6ff193c32b8a9ca6fb1a1c1f28744a6f7107c2da44f189e2155a960c6e725814de639087c90e614dde37385baa6eb187c2a953738bba4a5a9b8c091005d4dbe343932e961719e4585535787964d5a9b6c7070bb54dae37c86f3189d4d76175935ca6d31bfc3798c22a6cf18dc8b35365a1f646ca9b1c1dd0b794d868da9296a6bf1bf40f79297113b22741a3535d8b3e1bf443b535b85ee0eaa422c8450e6145de33d9176a6b309341d65357848e459a9aac83d0e294d4e05b866526a308f4168827ca69f184c390534d8ff21e04087534b8ece223a9a4c0d92447488c0d6534780fe01ec2a753458de64b329a1c3b516994d0608a8080a67f13e428f533d8c8209f299dc22104054ce623c8556a32b1b1c36791950e7d4cde30c872ca66b1d5c444533385ee0cb2967d2cf0e894cc61fa8744a65f0f643a2532d8efe1d72995c1dd0cc6170a994c0750a9d44be949917b225d4c9e23f9304a64b05ac98f532389f21442990c24121fd4c7e23f856f0ad54c7639288910b2d4c6e411883d10ee144c1858714a6331bb497f5317a41a1c8298ac64f0e414c4e1209166a623074c13c530f89f64bfa986c6f726174c0c2cb53098e021a0c39e530787964b1a982c665016e12da97fd2b721f6154c45092fea607210441f920d21ce43e2980d0e70aa64bfe30d872ca5fb177421a85d2a5eb174c2ec86270d0a473c97a81fca5f71d7c3fe85f6a5f31a142e952f782d60eba97ac1b70b794bce2048446a5e34a4c26b927ba4f62262412c65109f2107c2888491234e2092362c8310d894b7e37892cb21d210d441b92df0ba54bbe341870108c611c42e952ed8d061c042ed85d30446183a975c3d907514ba67d08f9b09863a6a973c22303f94b963ff8062a5c72234970c711105221fa96fc83d25bb177438844298cc210a42dd52db90761b1296cd20d11014b5e0a4854ea5ab178438952d384821fba968c22f0c1948fe95b923ea59f18dc1d652cda56e220438a52cb8a0243a4964c51d105a20da963c24721fd4b163af87d305994b0e2f091d18ca24742960c1dd06554afe8bd8728a57b195c39452bb8436083443c52b98ade12c295bd1c3241a47c295ac1210f121d3a16bc2d705aa0202959c47724614ac61ec92a78d0e1d0a949c6550e4149ce381913e8c0f135c303519d8caa4674939527d903a20e293dc7570b2949ce28084770aa5499e1168608a4bb0b7c16d8080a4a3208c41b52278ebe1f4c16751d38caa47628e8c41f0b61461611b83a6a30708b4306481b903620b428e5177846621728aec409089544d62f08710a25f11dc87447558cf61d5288bc03324f5437e38e91d2a1b719ec8c24fb18b3e494244fc71d21bd224e01f915c911b1bec913488b8cf245da442c05321b5220e029913490fb161488b487b878244ba303c6730c0d21e62cf92a690e71c6c8e848718e3e49f2437c04724b917262cf85c890cf1c6c93948658cbe4a4a42fc65f1f61214e028926690970efc8c145b18b3a16c2087c035021d072e01b81ca839b00dc0e641c9806e0722210c0390841029e01980a6815300cc05440ab806602aa090c0470241047e023811e8247011c091411d808e047205fc045017d07ce02481f283eb01240fa41f1809207c20e7c037039d07de02481f6887f012c21f45cb8b3e172a410c8931041211e449884a8ecf227c3b34829913e214a403c89f1051004643380108f73219c3dc47af90ce1eba3b7c8670edd1f4643387d08eef219c3bb480190fa201a3dbc87d0f6d1e3643e878c8f0321f43c0476590021d923efc8010fbd1f0640087c09063211c4184827908e209a40bc847102d21764388864909b21c443741b5910a06d241ec88511051f5644287d490472214411480b910a21323ffc7ff1015204e3ff885e900b1ffc40947fd907a21723fdc83d0ff51f4e41e87d28f7720f43dd47b1907a1ec23a6c88d0e991fde44688048f7b22343fb4797911a1e5a3a5c88b0e951ece44587fc8f4f222c3d946c590f61b123d2c8790d891d9e43986c484771ef411d41b58f4a06d23b2c7a70369018e3b380628ebf1d94031475d8ebe018a3a7c75d00c500463a780108e9b1d3400845b38b3a16ca2dac59d0b694a9602992a4a53716a494d52778e3649da93ac5a724e947ee33291faa3b7014c8ed50ed8e3e43b28f9c71b23e5485638d9214a4231c6c90842a7843e0a9a8e7c5a5239d45ce01e91728b9f014c2e751ab8cee46aa8d6c71d2359056638e8158a2cf1c7c8b3515b843a456a8a6c223229945261179148a27f1c6c89f41fd80a207f20ffc05103fd08060288200840b0144102444b80a6112a227c053089d11260298448888f014c223444d80a611323a0c71b0e811cfe38d873e8e871c6c3a1473d8e361cf23a2c71b0e89436638d90d88407014410141e1807e07822b4c71d0ad1159e38e856687631c7c1d8456d8e3a15b22b2c71d0ac915ae38e856a838316ac0e044158b521052062c04d0189176e2d385da825f013c09740b9807602e208bc03d022d16f62d285bc8b8316942e045d98b4e17622ebc5a70bad17562d385d48ba7) (q (ReplayFast.packedGroup 6 0x9c062513780f244daa89c20903620732a88c65d0971543e04d82a101894bce22f92f2a27b039c89e550d854a07fc01280c4aa17119c251842aaa13022c05f48478b66211c42a5507813246c2a7fc63b29fd5416027805127a5540e02781032a0305748d84ca99952350c6cb83151959326e0658c9aa9ff09fc9e7827ca9fb1a2c69440ab891a035405554fb862204ec08754f9826603b408e54f786760df2a7ac84d107153ce2ef8c00a9e316942d394df96a62d5c2f28b54a9bb53746fb84591c2549fea6f927f1aad53be18a93b2a9db1a9c30254eb827232faa74c63b29ce1b7c37085a50b4e16ac36580511f1e080419991b1065a0d5c08454e7807e00ec13f54e581a2538e04380a6a79f16942d593cea997051c2a74cb1a9962d72654d4e319620c3c65454e386220c4c6a354e19ac60c4465554df842a083c69f54dd88ba116c6f5524583624912639c0d101b231ca9f2c77f27c9536e2558430a9b30c84a5554d78092011464554d581220312164c68b0591534ea698d8d041635caa69c219041e356aa5cc4632971534669694cf9c0e164c71154cd8292118c2a754b7a96e1e72a65c5df16c12d6e2f08b5aa9931dc405f54c7a81e1e6aa55c5a50b5652aaa62c5af1a41530e09a811ea983012c0238cdca97f035c91354bd8b4a16ac11481e28aab15d42808554a97716942d4842ea973169c2d4852508950b2614582c8a96f493c05354b58946119c21642dd85ba08bc35754a7807a529aa59c46701ca129427a54b19a8616bc6ce540181ca5002a57c0e509d952b63d3874ea957089c0f154a9843e07faa53c0fd012646c2a52c0e709e5528e33586ed0e5d4d8e3739362977315f45dc5499808e526474554a186665234a4fc6630b7552760a1852b025d526e204842ea933012c7658ed9292f050ca4ac52b2927118c2a554918a6214dc372548f844208028b9c13f22e552360db81de8bb3087c11685d8a78f14049e3548b8606092c87f52e78bb64b9c2e954898b8608a42dd54878cc2109c2e154858cca09faa41c0e707fd520632e84e7084612d2a3fc3fd0d560fe21d7c16b0ade0eba887c6ed221e165aa3ec6a30d36190a0d5c04f009a06aaa3bc175237e51daa3dd4750fdd51e63fe8784a8ef05d4a3a83b0a37f1b8c8df54758c82092c126889ea8e74d54451547189f64bfe2c292fea8df0b84357546d8df21cbaa15d42b10fd51ae23f8564a8d300a40f146b78dee140497f46b58d6e189c35a488d8b3e22322b1c6e30aba158c87083b0a8cf1c84a32d17b2449518e37894618e42517e96c8710a8bb0bac37f8766a8b716243a2544fa89e1a32971c66d0b3e179497148299052223aa2cc897109a1a328dfc56d090a46faa2bc5030a71477e8ef81750c820ec2a2ac5eb0e21514e0ba83aaa7271c7c9c95435a86a1c42a28c72f0c3a0e7aa27c83d10d9513617e90fea89717f433e86ac90a319fc90847a590ba1e9240bc81710a1512611481e6a57f4afc912544790861652a22c2f50dc9510e11a839ea88306dc0fe543f8dae0caaa1ec1dd0cc609e2a1dc84710d550e62f585b3286a1c4aa1bc5eb0b6150d64238880a867439c397543185f6044c196542f822a4972a16c28104fa074c121802ea857439c3965429876a1c8a887d10f0e59509e2e390d4a84b140c98f53638cc64d8a3efd29703de216c3ef834ca847032c0d6542186260722a0fc12f283b041c08286e48ef720143bd541b8d0a0aca25dc6270c6a12d2259c4bb0c5a12ca257c4af0942190a007c00f08415066181824b0fdd505e087837d0fd21e12a0ac5c703e5504e33185bca823050411083570721503e3c4811ca6db15142a7807b26da1832a06c03301aa1d3aa05c62f0c8212daa04c321022d501e238860b0b861834a02c65b0c15246637385c28f2720143c948f78d061d12164c75f0fa60b22478c91911ee0f04478540381ce13d2a00c4a709e94ffe08e800d03e14ff60b08566a64f15bc99353fb8c4e18d425b4aef8af615dc57753f980fe01dc27951a58c9246929fbc4570ec1466e385812d233615029fac7090d0a07ec2ea53f38c5a190413c53f1871a0fe29f7c49d0952190a1b6c213006e011c09b876286cb0db436b8364870306c402b80590f761fa43d881f5070217840e653ed90b21e929e5c0dd27954fae2dc842ea7d306ec0f153e7845200a48b483270b6f16dc0f153e5821e002405343598a32151a1a8c35906a21b929f1c12b005d4f860fa93df8f4e1ea29eec7b10f094f6e19f81b103e94f669278772a7af01d427653a9821e4ea408f53d5881210aa3ccc0f502aa047c3c687988ed305543ca87688bf7439c89985faa7a71b84369836aa7a31cbc883839ea79f08940f151a5a34a1c829e6c22703c121162bc8844a1c7010487153cb812202e29e4c58326314f1e37885750a394f1683d90710b263e029e1c6110e5d1fc63f89102a7831d9c43f53bf81ea04729dec0cd01963dba747c0d9019e3a3a9ddc035007200dc77553b9a5b21c929dbc6f523ae46d42e453b5846e0a6a8aec45f22b94ece0d881c8a76309bc0f053af8c9e195c54353ad89f2144a9d5c10f27531dfc3c553a78cf21cd29d2c7570b2d4e6e9cd933ea7470f3c1d583ad0dae18dc39f53a18ca24dea9cfc6ed0e614e760fd836ea737165c403883ea7331aec30d8552a72f) (ReplayFast.packedGroup 6 0x588612383aca8eb51d48df87eea21b1b9c88644ad876218dc32087450daa15b224fc49f095a190a23bc4fb08ed50e6323943888ef11dc2ac543ba8761a3ab0fc40b0c85587631386350961586e0c580e320d1443633085bb221a16f2b0cc1d7005d56161ee9584ac2f16f42e0845f0812198421556158de21c52b09c147022d58460298445005d583e03f854aac1b18d42b650ad887a42b2a0dc1fb28354e76384939cac171794620560989f61562907c04f009a06a2209c4130a1915a690786410ad1473e8e781fea89b513431b90d8ac0f12cc25b80412379581627d8874a1fb16f487e85c2a21b075c88654898b8652240ef5603848e0f8c1d8560185c257fe32f86b28fbb08dc17781ef068f0d1c14b87c70fb945e633e86b122f249d27e9cfd304be39daa1fc6c7287d4c4611f9310abfb1774347547b82ea51eaafdc0b7030d57e634082d30cbe1abc13c85dd038616caafbd3f521ba11948ed91590ad516ce32785b2a3831b8c17d91c10ad9159eafb816f0ace15a42858485005d57de28484830ac957d623f80b70cca12e2af9c47f234157c60af95ef85ee4b4aaf6c483090a05bc0178113030957a6af486e30ac957ae19493f304ee05e42b555e98ad2159436685090656074c0b755e7845e183aaf2c5e1252d48ee34293f503f6177491d55e38d0208f4169865f05660ccc13c55c9911e1874ae455e1847a197c32155dfa1ba55149fa55d982c215b2423c6470bbe211caec47c1877208cc15f83a325421f0444d55dda3aa1cba44ec6fd03de2274aec55dba85248f49c655d98bbe4a5aaebc3d707fd510e17683b3288557561ba86f30e254db6238936cab3b1924ace4325828a0c92a74c62929d14afe2bb92bea82f04eca0b52cb8de24b2a208c053082144b637c912caba71bb42a44bb98af22ee2ae8c13d2845501e11794068fbf1bf43ef53d588ce4f52ae6c575247d224e10e8892ab871a0cae6546d8cd651b2adcc1432b711a76116869cab5f00fcad755a588ce5692ac8c3872b2153de09d94f6a9df0824a77550d81be543216ec65f05b950561079414a843084ca1052d58dde4b520dac5a303691d962d18764ab771c04ae155b1828656eaaa7c2292b6116de11485b6aa5b11aca9654ff8446553a9d9c2092765520623e9480a86f191ca1b54c98c5253faa04c14528112236339888ca897196ca2553b1844a4ec29dec0cf27793a3e06d8e8ea5771bd495d537f8c924dfa43cc6f510f121be099886e8b931bd42e44853843e214a3e5c0cd059a53243e55441843a5102a87c0df2a1d52660229498a937117ca4d54d581ba5352ae7c469297523de38088f6a6571b9c99545cf88be173a8adc03f22b544b61e0912d230d573638092e6ab3b467ca3650f785f656720b2c0b70b4a11fc86f84b90c8605940b4842721ed572e3fa889b0e495726899839e8853180421454878dce07748c49487048608fc01782fb02260cc2ae3c47f0ade15a2433c70310cd5716308861727a14b0617a83872581570e2c788f6ab8311c42a751b9a1ba07ec8dc5237845648daadfc22503bd56f6116860eab7714b409755b986ae148c09755b788da152aadac07f00f209bc9d8802501714dde0ef937703c156ce0d881caa557037c062950f25551a7634e827105cd56c62dc81e2ab5f456ca4686e7085156b632f86b0ab5745b48b555a985165422ad3c4a709d9569602080e5094a0204010842cab471f443d055a181c20312ab5c0e52ad544f6116913cab3f039c11686a905cd567617c802eab3700b40f0550b8812542aaccc0e109d9455e381927682cf4b4c8ab816382ce058c8d8559788ea1242acac7150d761442ac9d1a30d21564617a832aab1f16a42d386df0da614e4ac6c46108910ae6004811c85630ae431b82b0ab17167c3348862915322a4399558985fa0f2499041c183aa0702ac3c89724da16d2ac2c2fd258d560e28185890ac956061c39164aaff1b3c1b452e38df64b8aabec649285155ee11b887aaaf33b5485d84c3215955de33e85d2aaeb19f435855738b1a1d02ab8c74724ed55be9279538aadb196c2de556b894a02e2910d221023955a604280c90151559e1368642aacb06c40f85563807211643b15561811604d42bb8798aabf118c040555d80660364a99c1352a65556e4028062aab31a2427542818056556213bc2770c5e0a02aacc52b088d555e042805b249e106c05455558f2610faaa9c3f3204155460a48390aa9f1744100554d8ba2552e2328448aa9311ac217549f83be527c0f15547829211c42a5554588ca111aa63d4c70359550ea9b810eaa83102422f842aaa7f1294276553d88d2151aa9dc0d5091a02a2a9cc087015148863f48790870706b49108382aa6f1dfc3ce81acaa6b1c143a053f780964fda00ec015003a02020ddc1bb060d006e009801b01014f9692793e4aa67011c9115531845e182a192c117063a0c943724097812a025c321552f88da050c2948546aa5b16e421653eb88d64faaa95c295017d523610e948caa531e7c0d6435d86ba45baa93c07700fe02e4013842a89eb11b427a55258de213e438a887f100e1482a91c3ed07de07f2a90c40d0861547e15082ab0c855476072849d012e02e2a7bc0ef0626043a133c20d29ed0986130861704cd546e3af95198fd20df2a8bc02d005210bc03e8116aa2b)))) (q (q (ReplayFast.packedGroup 6 0x1c8225cd3fb0972119c27957a58ae61d12bd1d1f72c115e862c68744af3f1d1cbcec15f27455e6e03a82e6af330b848fd579789ce108c2585795871e0e3491a808109d21aca9a5c59d26964c52bc9c04f009a0682bc8c3c52de95e3e1689778aed716ecaa092f4aeab0f0417785650ad615cc0a6976b0e61528ebaa94a2af1b08d489642dd844e465c16e578b824e5bca97ec4750d1a4bf42655375912a223c43b91f726e95e2627d92b7105622043799615067a147a0edc1db26ed5e1e94987c923555e16383858b0a06150c29c85d3024e57029e0c5e527815e0e0a0812eaf0311bc2765483a90613caacec66b2b395dfe2c691f2aefb15bc0ac577b846e5d1abbcc23d28795dde31a95d8aeeb1c0cb735773830e053443d577182ee5bdc451861910ed5dbe11a83b72e2648f41cf54378bd650d4a1b576d846a589623a9624aed7441c1d351df83de59ba8dfc1750b1646fc8ef576990ea21dc450889527855d9e2c69476aecb1bb490c56f78e5a228cb7b88a0a78313e49e057638b4e181471d569f89f25a7abb0c2ed06355a1641e88230a2e5a14388575f8ece207c43f969eaebb19f43849716a42f0b6490b575b8de2491a9e8c3c30cf208dc9e8524789f21d9c923575987a643c2babc877106e154a928c51324a2154abaac5eb0dda5d4e451883d0e215d46451922aae9f456c1b2574da2662122ba5c2f5070e0d9aac1d45b0c6a560a124c24905755d261c383fcae8f19ec23a8862ae8b1a0438e865d2cbd5a0623c9680ae870b841ff574185b20ac28a7d14f02455cfe10d9222ae7b18dc13e573b8ade51aab9cc65b0b755cde44a88230a254f0e9e18720ae6b53540d3573385c20fe21bdc37b0e2905a60b484850ad95cc62c5972f82c2447ab96c65f04f9592e2cf964aae57059417097298c6e47e2b93c5e1271d5c9633885cca45f0edc11a8657245d47be8e1920d23de5822b91c65726f15c860b591e4ae3f5c5c44a571d8ae65c5ab8dc53d299a150ab8cc2ed046e0e92b8bc6f109f220b441e851d25fa5912b31d1730301479e2f2966323ce1a3ab8ac56f2be954360d3950d07f15c4e1db92bca2070ed4881541b847a0b44a0d5711a2f64ce2a86c21f2a195c3e9bf8720ae1b1b2c2d2915b06555c2e38283d52ae14b4e17e816b25a50c063858503025a162c29e42ff85fe0c02b83d70728b505660b08158ae0f0584b8355f9847a57e2b84c64109061214a73802eae0f18d4b8148518b1221420acc58b02b15866b159618ae0b15cc9bc57038a0616242b65701807e00f4198545b8e06516a9bdc371083e202c411937b03860ca40858516adff19e4aee56fd8caa576ab7dc1752c055be60f785ccadef21dc8e19374adeb19e43975433a866223ab79c1a9034a572e04c80c4a207572c88156f188f245daaf0c6812bc1141629e853b0a0a1122b77c59f08f2592ab76c71b0d0e4802b75c16b26b55b562c696d4add31c6c3439152adcf163c3a056e5a6aa2252b71c43d21555b8638283ed24ed12b62c683e702ea12b2b6fc5fd0d614466381858f22315b762c696db82c2571ab2fc47f0ade4c7c91485090a16597c32156d985ee5b0ab6bc2d3047a47e2b67c1192d9d5b561f690d8ada7028c13b56d187da163c86c56cf86e24592b66c1a10e76068a9d5c0ed02664eaab65d6cb14b95846b0892e6ad974cbc51e56c989ba5b1e2bb88332d695b16b1a84b8ad870f9496356c18d06174a9e0c6f127825912219c46908654cbe3818687265d5afe2b988f6ad7b163c3a2532f8b1e4cbab15c041007e170ab0cd6192c555aee1f39698ad731c0c29c56b787ce43b2b5ac57725154926411883d0e321c542ee86bb249216eab59c27702fe0ca2b58c3ed025a163c0d456af89f258ba96ad2d518055ab623f84b6ad57051408b56a982d6091cb4556a78b3e19cc23c885cad4b069c8b996a3a7960602b50c5fd27e95a7eb22969dad0a1442b4dc5e118055a660af935aad2f45ec98a5695a3825a4e31c86e4a3830be48e05691960207ec61a568fa1ee1b92360c4f92c7d188631086c1073d5a362d78420ad170bdc3f7568988ba1d82b43c175075946be0ba91aead0b177420b85baad0711d442e56818cf62172b3fc7ad0eda538ab3ec05100a6176ab3dc64104f559e6b3489048f7307c43dc878eacef521c602563789f658dab3ac16b2bdd59ce8df92d2ace306dc0ff566f8cd2179437785caacdb49b4b24566b930a2ca4a438bc4acd3198c2df53aba7560472b33c0ef021d599601a80390a29598e2f286ef0e25598633085bea89b1b9c2e043e187c25132b1fc59f2c7d597e1248245005d597626c9596acb70fa49ce56598216144a214c6e70851595e05a80e8acab02d406080e8aca7044c1945651816e502c8fc564f8b3e19cc42e489391260ca2b26c5030dc9592e339886286030c0401756418cda5902b24c41f286d591e0fd83669cff42e42468e7eac8b1bc43885643882e134c258564189b21a32b1fc6fb10ed58f60f4837106cd58ee34187010ba958e607e8116ac6f11e42ac56358c5a190413f561f8b4a198c995961f2c5958ce01f803b04ed58c634383eb21b158ae48c962b0b7958be378851eac5b4cac9b1962b88d610aa8a8c65d22a158a63839274ac4f038c05c56258cb22172243c1d304fd102e2058486a41719b4905562387ca) (ReplayFast.packedGroup 6 0x20f48fb85130a221c4438a855908b610841bc8375029e1ffc3c3810eae570bbc37980f92caa13ecb0287671102223c38a83750e424394324969dad3a311271ac4fb0de60bbc71a970590ee20dcb5a434b8de60124023894b06ea0d2a944c2ef25115b7e39092930c92301ab4eca31145a2d8ca438aaaacab13ec9a556198ece220440f969d0e2157d60b081a2aaeb044c08453a981da4ea2ab0c237073d50f6325920aa85f0b4cad6540b881210b29e1c2d30d614db61eb82d908520fe49f8838f010213a4b2a5189acca15928a9c37906ee2ba60689222956f15cc2ca48c98cee5892462c71d0b4e1a148a9488b8e920ffa0c4c6f321e903e6445942f07821bcc0c48abb01f215bcc0586110caa1cbc46488c5114e1d5c2bf856481f3062407c8570919719f4b6f40f98de60f0455d82ef2866222cbf383b5285e603c30b86450c22193c397887b114603e457491890dce58acbb892492d0a1c44469837106f2043c2ee94310efa44343ca808302a91596379871111da1c520c4c88b2fce0ed4a1783c10de606249b693c3156e1b9c2b2862d090a120cc0586110caa1cbc46588a32c3249241b89430956f0624445942f156e4db41e086f305de50cc9bc84f70ae64ff29e1d80d14954db60c4888b285e0f04379980b0caa601453e4ab78caa193c53f41898de6062423f856587820bbc2b24189911650bc1e086f3156e19849b686e72c562aecc0786170c2221ec397814d1146601446992492d0a1c441b8810b0bba50c4bd98188a6db5f9c1da942f231360145274ab7911650bc55b864f15d360145484ab78de6603a4d4c6770e5d23b62cb859501b21174bff4565a86613dcbaa85650c2e5c12445c3c10de626a455d88ed301a222a476d2dd26c5222e37983c111da2aec4d4866330125f9c1da942f156e15bc59d892512520b8438887150bba0de41bb8ae9156619e411b9791114e1d5c2bf85951116134caba8b3895d31a04ad684d30afe2b9698185949577220443f920d21ce4f0a55bc2ef07821bcc476943330125f9c1da83350ae24d4c05b8ab70cf208dcbc8957b114a228c45387c70fb620f43ab9805169a0b8443284f923f2510438886370bba5f94ad681ef09a60a741a685952ac2166255bd771156d23b61e086f3301a26a4c0486f315ca23b455d932b2f1e58b420684832eaa08c411b943d05c22ba255dc8ed15ca5f9c1da83c10de60bbca1984f902b22cca476cae513526024bf383b50e5602dcafa804111da4d8c0ee94872312219402880530c6e1d249b690ca91db23b4abd814d2bf523b6afa804126a61c743318abb11da5caa572c9a930125f9c1da86f3300a502c59a93632f1e17745728710a817198c05b940b0dce0774b15886513d2521aa05c0b726a61bcc5a68ab705c25e448fc88a7281615fcc0ac7573027134c2ca580181ae0b3cad1d5a303595fc61c797f0aee74a4c44a89ad907a60024d4c9a907821bcc327980a93530f04379980d300a60241e086f32ee6604c4d689a93016184439788a3114e20f43ab87150afe5fcc1bc83770b2a036426d9222b0271bcc2b7935318562be4170979123f2228c4538637107a1d5c38885dd2b5a5fee26997faaee760141e086f305de50cc27c977317de05645f25773878202dc2bf93790c2e1844bb9488b82ee229442c87c707821bcc0f792970bce222cc08c297017a489ac07c3c13015603632a980b8afe4de2c04c3c12b39601e024804706995ace15e920aad071954b41542f876e5f9a235d36303ba4cac2ee846b0e260dc4194942f2d6560163799770b007028c88d5801a6f61c52bffc37906ee488abfec2350c9a2172bb8c2ef0af213ecbb857fb8afe1652bfcc57f23e95fde06b9222afeb138c2ca57f38cee15fc88757f181020e4405981dd04ed5fbe027804d03455fb611e8278afd708f434082d305655fa61eb82b2afcf1bcc8c357e5968258a45a557e38afe5f8626e85948e6b19dc2c38734afbf0f5c0d2518785de0f04ae28723230e5772beec62d0c6a1ababedc07700ea0e42138c26904e2190abecc40322de0ff2bebc0fd2c25175e33e85d695cb220443f920d21ce4a4cbc88ae4a7db167c9f69296afab221c42c9296afa7049c08a838f02955f462ff87070cfa110c2e955d785b2575abe7c1a3034a0f5ca6a557b8cf255eabe6c15b025606928dec0af02ba061a25bc0af090212da213c661237a109c01757cb886a1482be4d6490bd659145f651e78cd2479abc5c0752f155f1e0b08184af8b04fc0974427884e12c2af4c47f0ade57a2be1d20d23de0e661cc8724af83196cbdfc6e72c315776ae295dcaf7b13eca195187911e18748999186af77042c19457b9846e5e52bdbc1dd265612ac13b576b8e0e5daabdac67f2ed15ece057910caf630b848fc86372ed15ebe32f86aeaf53197417097692f521ababcac7ed073d5da632f82e10d5e5804237979508055ace0ee96b2a8675da4309861928661c82a1bc41f286d570e9b181dd2c5a4cac235802d0a121024ae192d1230657aeb5995eaaf5b192439088952f5720f4a2a5729ae520592bd4c2e10ade02dc8fc95f510ca553e11f954eaf4f1f5418b53e38dce5d7a0e9d63302c2140c2c591ad02d2190424193f304fa074ca6a81a3009e4f8aafdc56f2bf521463a38850a2330eb431b91188973189c25c53fb8c92)) (q (ReplayFast.packedGroup 6 0x220438a837110ee2254390864925260f6c9079249169a5b7459d524990ee2254390864525264d2c194803f27c619249bf8c2b2bd22fe28c4c877112a1c84324864521ca4a4c9a592490cfe1d1c35782e1275e46245265249982e27444e78be91516521c5a251898cb658625aac58d0ae1275e1ed88f6869717942f08b5483b70f6c1d441b581f207e40ed84f913ae276ca2f84fd09fe13dca1b86f305de0cd49dc8b490fb22fb49498655112e225444787bf107a44cc38a871106f24dec2ee8c1b0cb600843738a8f0b7a5a1411a83b72ede070c08783a5067609943be8087036a1d2a0edc34b286e1a240fc80f90de60bbc9a593b903b646242cf86130e422254411882d107a144c28887150e22116c1bb85f70ffa0de43c2810f01da15ecb1751898de603e40fc943706960bbc9a593b903b621dc44a92930e422ff4bb5864527c5076e5f68c1b16924a4c32d86e7112a4924b428823107a0dc408585110e220ca420b85dd03ae07740ed434ba86e19740fc86f305de4db42a29189069615bc70e975f248f1b343ecc161263d0d2e9dc80f90696184c30f8721112a223c411883d23ee5a7c91895ea869703e437982ef10ee21d4923975f10861f6444080350dce0d2caba8b50a3134db48c4856f2dbd462607c86f305de4d2c617857526ea5e24390861323115b7e0fc854501f21bcc1778e1d10ee21d49238843110200d4085934b141e55d4be38c2eaaeb15d42b2536d81f207e4a1b82ef0de627644ee934b2772306c5a49487151e5dbc1df936d15ed50de07c81f92aea13e44ee89d9184a517c2a286f32f0a2fb4a1b8c1b0e924ee4b6f90cb1692225441e907f08d60edc54757858ade5dce3a490caae53470c91856198dce21d4b0c557583f2151407c86f305de5ca443b8895269655d4b6f57298e9238a2b82c04b008e1482b4ec823107a5a7aaf5c6e716a155d6390872521ca19241da969ca8bf13ec27c8c129097517c98a47558bd646da2acc755109507e62ac81f924170f6cb83494ba3f218dcbd441f99296482c2ac957503f10086af58020ac5b107cb824425ac661c742b79728804358b40108424abd70b840ee9478884b196c373962b05c258b4995936303ba109430197f12bd5252e2ac858b0a0603e4b9d976b2772252a8a9c5fd0b7d252e379894712964a4c32a84d7112e225444c91a7107a1d5cb82911b0e2a166420d9152aed703e49dc8b3eaaeb196c2c581612fde05848d684830b16140cb9d81690dce58ac8e097bf025655d20fcc5590b16140c07c973b03f24ee459f8b592eab4c5432a972b883e4a8e44b91a72e0907e62ac858b2416140c07c86f305de05840b491ad08e6190431a84832e56074c95182350cb25dcc5088a0d25265dbc44783bd077e592cbe68b09188200bc16c81f905654a8e550864f2ee5074e0b091ad090618d4320862d0b16140c0b482e129ce074c951931107ae5f34017572b82c246b431a86410c5a162c281973b137226dc5fe91c1262a2254411883d0e221c542ee85e106e2300cbc2962908865cac541889322b60edc08594cb1f9616bc28b572b85c21ac4a57827ca8bf1784a2f532980f24ca2b82c4d72b2d5ace42691b6ac3f07549f9520b8e9215642c5850301f21bcc0b0973b09d6587c1de9705241619249dc96df167e225c1ff884d2d655c1607c8c0709ae3d741cb9076ac3f15640b091ad0c6a19042c585032e7613ac3a4871d01f21bccb0f920b27725b7c59f88970cda137470b8f5d20ee0e6cb41520b82c246b424186390c6a18b42c5850302d25cec3a4871d0c925eb4b6f8897112a213441e871506e20ff420183d7057a4aac0d1804f02565efc9058bfcac3f03e437982ef180e4ee4b6f976f0caa2d8c44a8aab135a587c6224e358cd2179471a51b78cda46da5a5c3bf157d1d6e44a8899107a1d5c388875b0b2915662ac8b4b2dcf1c0ca27c3db2ae12d2e2ac944f0de64ee4b7386492f5a1c8444a883d0e2217742f2932f2b760bbc57d8c2916960efc9b1976f15255b9e9dc8559289e1bcc1778b4d265e2bf41df976f152a5b9c61596052b7630c2b73c9e713d2521c9b18bf30bba5956a2f9292ac0b4c5441495e4ab770f6cadd54838de6179497091dea8f302dc13b51898de613ec17796050ece1f644208881103e601c8c4544f8de613ec177944f0c261c842bb9374a89f13ecb824ff98e060f6cb734e35a89e1c422acc0f90ab238d4379833527722d44a3c8bf50ae219549498895107a26b43888c2f0bba196c37393632ed616f42dd8a99186a451caa083b71ff151e607c85591c6a4ee45a8948328f14ee63798375076a4ee438a548393ea27c4177948726da2a6458083bf2edd51e607c85591c6a27d44f886f305de0cd46179315112a20f438887150bba17841b88375186a2d4433e87072c52174c22194791532456cbb78329077a045491a83f8a8f34d4c05b944110c938d634486f305de13ec9a58e350b3e184c30f8721112a223c411883d23ee144c28887110e2a582422d837906ee0dd40a785f728f2043a71ac6f309f60bbcb82455981f21bcc17783350ab230e432487490e425eb444a8c2f107a1c4438a85dd0bca0dd461a8b510e0e1b9c9b192f51532137422183b72ede41dc1de94828ab31bcc17784fb0e92595471a857109125cac309861f0b421c8444a888f1046) (q (ReplayFast.packedGroup 6 0x15f41de90f115e1305641486e7182a58bcb3796e926fa3112b74d66f2c5e1bbc37386cf07a20e1c9be90f1182e13e42be95eb2ea14df61e8838726f95b7e37792e110f159beb1786ef0dce59bc338857f0e5a4c0c2ca88a31142134c41e920d0e221c842ee864526ae5864b67c6812d830b64358566fa6ae560a60ac6e7182a59bc5cb4c158dce31041e88387182a2a8c9bec2d907f1305636786490e42223c873874321e23052414c6e70d8e20a4581937d0ae659bc5cb970b112230f2b46c72111325a163ab97e0acdf00849ab8564a6fb58c49be8b972ccb00842b256178a521512414d62f0dce1b1c4149616ac5f1bbc32485e528c1585eb0b913f26ae1d1cb0ccbd100422e62b0bcac9160a0084ab883cf15b120a637386cf0d8e0e1c1ea970b06ce07a44148b050dce5c2c36783d50d8e0e1c1b381e9105227fc50183350dde0c249b785732c2e210444085970b2a1c4438a813d01b2179c2f4951aac2f1b2c90692b725265c3c61596e917f120a6324966f10521c82b07c3872eb157ae363882d107a147cb678714abd30f3c8ca55c3870e43c2985c6470bd64c2aadccbaf00422de2ac1cb9d00422f52985c68f2f5621b212bc257092d209626b8475104949c6376930a97b7118c2254bd985c247e25ebc2e12e592f1e962821704321c4a5dec4c31e7d264e26b898f8af616523a1c57d0dee48622b2c56517b620645de86f70afa264c4c793030b2a165c06c874310fe2f64388871508ba2db610d8a73827a488a3a1c56524e22f6a2b2c819177a0f6c2b286150c92195c5eb8a730cfe1d1c4a596010e862f1c2698573106648c22b2c819177a1c842bd8bd9112a20f444c87572b062db44c9898f0ac9560e40c8bbd2e162f5ca9ac57b11231374324859511221c8297dc3ed2a6949c6873881923562ef2092c12507160da290ac6ed0e5948462ee8ff6903320645ec510f8b165cea40cc81917b615fc9088993131e1bb439688a31142229c41e920d0eae443c38887150b2a5f8c98a80d9043604f426d92fa9033163c381881921271d1c90a4e0f8af22ec63998adba56e228240cc58f07b64cbc56d8bd724221374ac18bb109d6192c23a9707178e15dc93888190aee424c70784cf0526218aac1c6490e42223c8fb96b5178e15bcac155a988fe5c0a908d21117ae19ac3378bdb265e2b6a908c6672b522b6c33c8bdb0b1e1d1c90855a9a65e19dc5ed53ff843e06f414f81fca48b082492247b78f1a1edc9ff5575810a02faa2fc60321c550de1d183b9038e5e9c44a541b8bba4ff62d992692629497e92f94e4a7c711f4bcb53b98ca65c9a9d7c5a52ec54e3e370970ca6f70f9cbb352d188b65a328a8c71d22a147ce06695a88d6f15e435b494b8e8e252a465c65b11951cd637b8734a3130f44a0d51218dea5c92875c3cd22413fde329938e820f041cadc4b3b88e24b42542c2d12fd9213e329938f038e213a4dfc5e1188926eeb7980df0351252e1ed977e8b7b11b4276446b8e025b0216ec2e1129507e617082dc836b0524b078390829f184ca144021829e13e49dc84fb03f200845a089bf036a1bcc2a290cb0ade2ccc9498895113220f43ab871108d62d14924857325e111ae54485e526122d0a010c9bf029e13e427b81b503f21bcc19a89bb08d619fc2a290cb20fe15bc1db8021249215cc3ad865f25e229ea010d293262a29ec0108be488d726ec4df814f09f206d40fc86f3066a1514865907f0ade11ac1db85730ac216f42758f65217a0e5c84e83d92b8629ec2718a8a937726fc0a784f909f606d40fc89bd138215144dd90cb20fe19fc2b883b72ed22a124dfd3b9029e13e40da81f90de626fc3a38b450c921c8444a8899107a1d5c38885e51686275c544c5732fc126fe0da81f90a8a1d1c4dd89bf0b1a11aa4d6c7572fe916f6978918888d726ec0a784f9036a07e43798335135a1b9c2359293112a223c41e91330e221c542ee93630b7a2a2c2f28a890d061c042ea92f526de269ea2096168b7b0bbc19a8235076e5dbc875833b167616f48a38ff688d726b437389bb0ade053c27c81b503f21bcc5f489a7134a19243908895111e20f4899871108d617742f28a7b17ce08d41db90eb167526b64dd856f029e13e40da81f90de646249498655112a20f44d68711182e17944eb8c14a3132fa4bd68be4937f06d43a389bb029e13dc2c693fc9377053c27c84fb036a07e437982ef137e26ec60786492f5a1c846058895113220f43ab87110bba17949b18c0d150a5dbc2b283bd2d7d381633f960096771c04b6092f30b7527163a391f291db1a0c38083db2f41053e3798b3b0c261c8444a882d05de4d2c41196650a2614440a79705107a22643ab857b0ac9053e0fc814f0a8a38a20a7c6f30c261c8444a883d0e221c541bc845b082e042c44c8757111e47dc2d0861f277206d40fc87470a8a38744768b45029e122427184eb1c09053e2108b330ffe15bc3c38b41021e053cb0448ed8bba0dc42cf8335065236fc1db88ed0dce4d8c2dd832d15162a2431386610dae175453d944109c62adc9b748ed8bba167c19a89c5182a1a0c38085d528824dbc2b988ec96774ee437982ef036a07e443b88750ece20dc42188951056220440f87210e22599430a85dd23125c1491885650ae62cec9b6c74724930f6c8f94b3b8ece207c289810b10ea) (ReplayFast.packedGroup 6 0x1cf2007c7a30ae61d6c007808f0a421a0c37386c7104200842c68b8d0b1e0fb4605873f2e2e210c2ca84dd0e8e30aa410c5730d061b1c5e292f10b122ebc5dd9717108622542ca90e509a64c9c53847a3811e275c290475b8a42023c4eb86e7011e148400785730d061b1c2c787a30e42185432492df1776305c010970b1705003e290875b111e1c8432491950eb6223c41f881f0726023c290830909f6144c41085730b2e165409c800e8eb71d6c2b98521011e20861e788f68eb747dc29086e70d9e1b1c1e783ab2ae24c4c0a6970f26722264b4291948a431b9c3ad9583079a14823adc3d30a4111de23b917b25251cf636786c72c8d148604786e70a4219f439e95830e925d2239ed3670a435a6437395830e7a04b4290473d8d8e5602290c6e718361b9cac181190de213e45ea808f0d8e0e1cba483f907f6174c21a852110564834b898aa105c21d221fdc6a70e910de61de96ea811f023c41486e70d9a30f439e837918822f3c376867907861cbc45088a7241a1d5c949971317ee4df454d43798e7a30f404788290dce1b3c363867507f61a241bc875b2b062f541c3898d13fe5d2cac081e902324dfc377859f061213e499f882f1056201c42c882110ea21fc2e593ad05e61c542f4941693ff1b9c4148c3d0e7a0fec047868906f21d6c4ff498d9052023c61e86e70e7a0fec34483790eb6560c1e986e7131215ec60d4989870e1b3c878475b8cea1bbc37386c70eb62624397922b077a0f0c2be9581025a2eea4c4c3870dde1b9c18488a5114622844538859104620f490687570e221c5494985e90bce262496c89650b99262602580492241259636786cd0ae615f4b9d975917c91d6e33a86ef0dce0c243668b6b12c6257c1e1872f23a62aec45395b90e221c543ab85e924990de633a86ef066a00840f7958313122634b6f83c523ba2aec2f485e723b2229438a86170cae1f1c1bc43fb87f6023c3a4473d987a023c41486e7274a1cf45e28c29185e2e34377867507861cbc45288a3109a20f43ad8c2b0c920f4c8f3475b8dce1cf44148c290cea1bbc61e8bc5011e30bc1e1872f114248349498bef2e262a4405b8665274a2e3414186c705c21d6c1e9974a8e7b1b9c414808f187a4e943678c1512ca280c39e53a5804225921bcc37930220a7296cc0350072145a8bec3cd28a50fee1fd8c3d8d9e43aa1fdc08f10521b9c36392d9187a31045e786ed0cf20f0c01082370e5e2e5c452974b070e1f1c0f48297057a0fea61ed2d9011e20a437386ef22fa2f54b1793a51576476438a865706e230f29d2c6e7131a262437783090d8e0f145b5974b2b020e1c0f4812d2dbe15145dd85e90bce41642be93030b9945f6373917d011e560c96c9748a2fb20a401086ef06120f0c8eb88a3107a1c4438a821b22f94e165b595c31775305627d8c41179e1bb433c83c328663054397473d86121bbca388a0f1416560c39e83870aea4dfe8788c1aa5b3023c37389ff077a20a437383090dda19e43978abb11421c4438a920d04360dc439090e50c9230f4965c02122f949362f3973b0ae617328bec6790dda1cbc45387570afe5fcc2ca813d01b23e661be87e52a5130f6538924d17a1280e01083bd140627fc37797bd23ae3056be188a094070f4c5cb49ff87a6560a4b2cbd5178a200637694708e7b1bbc96692b71082220438885e90bce17362cb8595027a0a6606c951a811f2004047802110520a0c37386c7182a1bbc33a82990e7a0f54ba5970b03d2259444b889910b21d5c2e685990982165a4b2d2930e425c3c5fc8645016e30f43add31104ee07640ff473d80420e4c37386c72c3225844b2867f0e8e1cf42b9923f0eb62e3494990e52b720b7453042998dce023c0108801182a1bbc1c982992c3225844b2867f0e8e1d6c94990e52b725da4530475b8d8e19fc39e857307261b9c3ad865d25e256e214cc8290dce023c0108801182a19d4377823705060c2436383d52e960e1cb8581e9140627fc7cc8721112e22543e38859107a17342e5871508ae17a409e837d0fce1d8c06580d705313e6632a937f17f20fe461ec2db03fe3e649c24c15987a5c2c5cb48019052023c01086e70c9219bcb178721172e225c1ea8387109a45f48dd408f811e2004b178c150ac9200637386c71002305637386c7079e459cab893130c6e5c3c3a288990ae64e92047c6e70d9a023c60a8573259658bc8ca8bc517a216243a3854521964bc42b0931f175d465637386c7079e55c48ca8b0318554b2e2b28c29240f0f3cb754c158d8e3054b1790930ac9305637386c7182a424e1e791670c6e1d1260ad09317a1023e2bb808e9003513c5e8408f86124adc420859501b2023a007d12f09f61c9487291f1077620dc3fc88230f0220042898511021e116400747a389f65192047c4fb0f46225441185130272023a3d1c4fb0e4a43948f888371046144c09c81ad07761fec3d14b03add61cec36786cd02d61fbc320856c95e34b64949408f89f62254447882323ee144c99c90e901de043c04792070ef9241e23c92ca90531b9c4148c1516062c2437386ef28e22be448389050d9e2bc4564802115b259bc2b9947aacdf58bc582922b1142483494990e515ce5e645204af18dce1b3c366838715e22284453920d0eae4a4c8728ae714824df6b9d93270ae6604a578d22b23ae))))) (q (q (q (ReplayFast.packedGroup 6 0x223c87386cf064e15fc8d591f509ca3042193c6cf187e003c0e9928f064e193c3668161263e223c8738897234e15fcb1691ab02ee2eea193c6cd001e0c9c61f81d3251e225c8d383230c9e4d5c1a4432383a61b3c1918bd121d61f6a5e8c00f187e4a3c447913321ce2254416864f0d9e1b1c9488177038a4d9c1de960f2b022bd437b8bd0987b0ef49ad43238afe30fa0e9cc3d06461f6c1db800f0c9e30fc390888f21ce0c9c851936717ca47740bb8a4315fe15f40e98af4a6cf2b3c33c83c30afe1cca851cc3d06461f6c1db800f0c9e30fc390888f21ce225441683270d9e1b1c1c3960f07a656045e886f72e662a325e8c1190afe1cc499f90a28fb7003c3278c3f0e42223c8738895105a1b3c3638adf23ba2dc4b0783d32b022f4408c86f70afa4cfa191c00f0c9e30fc3908897234e30f419386cd06460d2616c9313070e2dc437c94711796058498f962d17690c8e1db832705b2003c3278c3f0e42223c87388950fb60c8c1eb931306e20e1c53386f917ca0f041778177152e0d242b9816102320692191c32705b21b2c36495e127e60c8c989c3d707f14b2e3e48732987f003c3278721187e223c8fb93132596223c8fb8c3f2d6a058461d532582fa12c2989d6b518754b2e61f924d18121b3498f524daeaa003a903c3b7230d47be1e18732a3cf2b3c1e08ade84af469c23a8257119146563118256a2f3028c4325121829a11ccb0441c58e661cc430e81c4a21f08dcb404c3f90520c9a60ac3cf2ae1148632f91970d6513962729357179513961e0960f17250b0616084e50d210c9e193857f001e30fc3238721064e30fc335888f21ce48ac399872d0df21bdc60a8c1f171214845e890a387862bd260ac327187e19ac44790e70e5a1be439983bd112e213460a872b0e92428c887800f0c8e138c34882bd07fd443e367960f16f9428e366910e982b0c9c61f866b001e191c60a8721111e439c3a18c11182a0c9c39686f917261b3cb074bbb97762df2544c647083e2a249494c3f801e193c60a8c37064e1b3c36686c70e42223c873867723ea46ac39683bd18461be45d290f1025a162cb8d4c2b8c9e471260ac3270af2003c605c64f15f12f9637c977097a347f45e04bcf87a65d225ddd60f17d52c16335873295f313eca334ae7a27e2c3a55bc5df21452a268d4965c94075c44390498d8b3a5a04417c89726290c9e193882f001e160c4c649ff89f615dca3349a981de263e09c9542931b0f6c3278c370e4213743368897113221343ab868d0bbe30cc55b88f692cb5cac390482f864e30ec3dec00f0b074c542acc88f23ee5ad2193c327189e003c327872111321d5c544800f0c9e0c9c3908897234e1b34b16973b18110c9e36686c707b61634bbb8744801f1b9c00786cf0ab22e6c2c18c47070e5c2c62186492eb2306427c83270f7a30b2193c6e7001e1b3c2ac8b9b070e5d6460c8583188e5c2c621832711321d5c3d2c4dd131d160e00786e70ab22e6c36783870b0630b4193888f21ce5d648d58c18864f003c373855917365c845e98a0714124a4cb898bfb064e2a7a2c1c00f0dce15645cd83870d9e160c37b87a48b074c3c2c187a587a643c460c45598dce003c4b28bd305de156461684fb0f4a2c1c417898d188e0f04a19498d801e1b9c3d28b070ab230b41eb84fb0d8e4dbcab8857318861924a33482f801e1b9c37c86ff188e4cbc60c47a58dce003c3d286f90dfa1bfc6238c3f2b7630623d2c00f0dce25945e98237077e156461684fb05de1b1cbde8c4707b655c4621867b08f219243d294670b3e15cc47b8c3e8ab3003c373896517a61b342ac8c47105e2c1c8ee957b11420534906931f25262fea417c6e7001e25945e982ef0ab2311c37c83c12ede2a7c11e82d1105e223c87389a88ab31b9c00786c70ab218445834559801e1b9c4b28bd30d9a1b1c1df823707b616344a5874511ee310c31a8c3f0c9215b437e81ef029a15624b2c6e7001e2594616898d240e311a4c6c00f0dce4d5c5838965185a1b348ee88a1241a4a4c9928bfa92cb003c3739357160e1b3c36383cd2626459c1d58a9f0c6e053487291ef111e22848fb91dd26725e9462348c58df2461a417d29323f22fea414c6c7289d2086b6a858d2c19204e28087bd8b02519a193c56f016e4c9cb8a846703160c9c08a925d04ed1d6e44a883d112e216437786cf0d8e172cb1e87128c2316349b7408f87b255c2007c00f011e17de324872111321d5cbf1408f8bee003c3769471011e1b9c365875b0cfa1ef494990e50c222be45738a412be62b640108ac9070e4c9c4b287eb89a62b92308c00f0f7a1c843088645011e1b9c2fb875b0cfa15fc376872d2606165445184d3107a1c442ee96c08f7b003c3d1c6ed111e439c2bf91108eb71bb4a388b0518561d6c44a883d0e2217749fa93572c311d6e949970f118a2fe22fbc00f0cf21bb42fb872f1142483439086490c8a185c39290e5114e1d5c45287c715761c54388821b28e2023c18492cb0436177437383090d8e1d6c8bc927509a607a42cc829701ae0b3c3e687bd07751d6e54e8bd12cea30aa2fbc00f0cf21bb404785c506120ef41e183c50eb649c43969303114622842ca883d241a1c4438a87210436117409e86490bee0df440987ea8eb7003c37386cf0afa43ac9c2473d877a459a290c38707a2) (ReplayFast.packedGroup 6 0x55124d3c23d134d0c0e11481e084970c0c12583b095fb0bf40078387065527fe339919293e3140443b49a78d0e44c24c4c093005d259632791d890531c74b26481983864e8240ad5c52bba572439147bd8b16447a39cc00f007e00f419745f182be5a2a2e6c2f52c1d16c61c3974b02c2543227ec593211d0c9e2fe92f5134e17520e9c65b2d3906ce52f83b716d1023e2bd84fc801f06cc1ed86c7289e074c04783270ae6003c18484fd89f21bc432793152696225c44a889924da208c416883d0eae107496c97050a3e5914b0a85f106721732193c1d3011e1bc40d9800f0d8e424c47b84fd011e003c98a88950af60c9a27ed3150b0622542b2883d00424e12047c1b303a6003c363808f0b0616c401084fd0dcf56ec40c45b1801e074c04785b103661b1ca2785832b7626245cf44fd8b1e424a1a4cf8f0405023e41485b103a6023c4f886e7170d023e0d983cf011e0a0c2d881b303a6003c363909312ca459ca45873909fa160c2ee85eb183a17549ff93f103f9023e2d881b303a61b1c047834924ee1ef440a8ac500420f3c56a481590ce06ca3dec1b3011e1b1c89f4349811e27c42d881b303a61b1c1a48af3170e2054373c021177d0d267fc81b2811f27c42d881b303a6023c1a480210e8e2e1a1a4c08f13e206cc3a38348811f27c42d881b30d8e023c2c4936f0366162400781d3262a225c8d385830c9e1b343de8acb2c5a5cec37347bd8366074c0108b030e8e2b72047c9f10b62074c4ff808f0f7a2b1c54cc02115ad023e0079315111e47dcb5a81b303a61b1c54c808f17212a66010808f179127fe0d996d9001e4c5444791f713fe5ad457e49ff8e8e06ca4f8c00f03a626262f584fc800f001c0e44755809249122d8c9f10f7a074c0d9800f0d8e262432793150b06225c44c884d0eae16c42b9858d0b2a1374a278c0e8b63436447b867f0eaa307220ec41d0bde16c24f9c67f243527c61ea81b2905320a40d949efac1a1d124ebc6652d892636b598896905f21744174965abd206ca449c0e52295212e17086b48ecb00841db8a688b3319f497345838dde212a27fc1b9049d13f632784fc8367003c0d9864f03a613f6390889724da16cc0e18895107a1c641b888230e221aecbdd851288f74df48e8430187a60e1c1fc42f387a60fe20d9c2f3001e193c0e985e103660c044b28c028887197ca37430185e6493418042f3801e193c0e985e10bba06cc36786c7248e11ec27e865d0f7a27d44f88c350cfa49d42e9872111321d5c27f859909a61ac41fb82e5043e0b64170889316020bcc6098443268113fe32e86ad09a6166227ed247001e193c0e985e10bd617740d9859d1872312c98a889709fa2f7c010910f174e4fd458844fd801e074c2f581b3248e30e436784fd09fe58dc0a69315112e11e4327859d0d962634b018aab22ee2c4227fd697001d13f60e9800f0bd606cc2f08c4b0c9e167498a8897111e47dc4eb447ba48e003c0e985eb036611ec2c18c3888f7074c4ff86f3066a1974923800f0c9e17c42f085ef0bba06cc2ce86cb0d921b1c3de89f313de30d4010867d24ea1c845e681e9112e225444d93570f8e208c41e8b0128821c541b8813d0652042c28985170cf61b0c27e84ff0b5e2fcc54c9177046611cc23d87650c861d2c9ff874f07f2032c1de829c97e70b849f991a093ff491c007864f03a617840d98bf313fe30d25f9d247001e074c2f085dd03661b3c36392750f7a2e54b4882f32c1e304a4ebc685162211e4b1b910f22ee05345ef95ef15552636af79121234123b65d3802117bd220e378817285e70bcc14186cf21d613e40e986f10366003c18486c7262a4d2c44a8823107a4eb4b22961528aa042c07885dd0be20dc45ef8329282e49d43edc33528810bce0e98309004213e4378800f0fb65914b0a85f1262a4d2c44a82f31046505c9d647db801e193c98b8880860306cc37381d306022edc0108b7f07a6003c0e981b30dce4c541808bb700422dfc36786c72c1e2fb427c86f1112e2254936882d107a5f24b229615180e17741b8867d0ba64d9c8b2432783a61bc419346e78dce003c32789d70e7b15cc57c46e7801e0c040e986c7262a225444c882d107a1d5c34187db0e7a0f54ac088f7023215ccb5785950dce5b445f147db8de60084a2a944f17651cf64768b768dcf16245d5802109ba2dd4b858be886f317ac33782bf23490c061e681b30602003cb758bf508f24c549ad888f029a5e8a180c00f06020f3c47b8573262a223c8fb837926710c061e786830602074c00786e70d8e23dc2b99315112a5c5cb758be30ae2425c9778525182a4bb21bcc14d26b50c061de800f06f20c041d488f70ae64c54447889923ee1d5c61e814d2672165426e874717e50c060d98bf50e7a06cc007864f0462091c4c68aec84770c048c08463110506ce2bf87da8113469c936864f0b3a107c23a968323a24e8424b81b3232a17c404481c90f5a08ea9c2d455173d17262f085c8a6ff59249bed26925254d9e08c97caa603439c8ee426384ca034c13150f1842616ca851d5190f212f463678bd0987f47dc9804bd1a1e20dc438a4bbb85b24c4a3edc1d30dda003c98a888f21ce4442272c3f10d690d265799357177d0c9e0e984f92bd507dea5681f6864719e439641d3801e30fc32791c50646003c61f81d3251e)) (q (ReplayFast.packedGroup 6 0x3e3c0ff52158e924eba8d0c2ed076a0c5a6c8cd591b22096c6404dad9ab236b41898cc8a33b088c8e6517181f600ba8aac5a70b52552a889c5a7222505be0b79228a227444c2f585df1899444e2d285a72c16311a622c68b1b2128be11281e0945734dca7e8d0e8faf0bb411a81c725421f5c18b484f9aaa16bc6f847e79a4231bc67d80d10272497a16ac5a5188a169c62583350c7618a42d5939117be467416a87e707120e1c42781e322251f9e2d28c45145628bc2d38c4b0fce365c68c8d7d1b9e086c09e80d70bc2178c8b847e78fce0ed45b147e78b4a31142d38c4b0fce17840bb5135a86202b48d847e7861234dc6d58d8d027a085c06b91550fce1f441db82ce85ab46742d28c450b4e312c16a91a107ea44d28e8c5e1275d0b5631d939117be169462285a718961b842d586cb05aa0b440f08aab109e0cac5b183b32501468631d939117be169462285a718961b4c37085ab23422aac42794a906cd213e1b8838702ee2d8c2f083b305da213a8d0d19d0c764e445ef85a5188a169c62586d305b64734ba58b6302ee0ed42f08dcea33b16942d38604a32b353470185af1bd145f60819506a26b05dc2f08e3a8b971bbc2f092e10b95444e13c8aaa9f9b0c441898fcca1e711b427950d38c764e42861c46f182543065b28b590bc22d7a85fc62f0c6e1aba85ac0d1216304e40d6508b88da153a802c46d24713d6e32491c49dbf3eac860859321a50f7e0af83df05fa04b4b018e7380da004c7394edb8dda15e461f90f29ce703140d04e6b8a024f2272ec6550bca51649494c4fa17e3b6c26190b09893013402795f498873b4426490a8986f430c85a84c31dbd308e281946a980b15dc9784bdd8dde44d25d2c67724292d868cf922a961f019c035854e95b7019c035854a95531a0c380967c8503118c140949c945339747398e6b06a608840fe4a2785ee45f24f7c57d0af2303a40cc04f00a6150a2c4c9ef103215cc2bf83cd0b1127be40c857f17bd20661ed8818904305848d6481982c215cc2568f610af62efa256c175095a1b5c37189ee8b132f7c5188a2d28ed0f3e029955e87335f6c1fc4177873230140bb8bdd15b630dc5148a27075d0e660bb8bdd079a0e640bb8bdd15b630dc5148a2723a24dec627439987322aa40bb8bdd15b630dc5148a27079e15ccb758b6107724dec97a43cf82ee2f7456d8c371452289ca3b439982ee2f7456d8c37222605dc5ee8adb186e4b4c5d283bd073205dc5ee8655079e313c9b59378873305dc5ee8adb186e28a45138573233a59ca0bbc8210b121d2456d8c370732140cb9d8c0502ee420c2c4857f189d05de587888f21ce225c9368589189e0ed41db8b61155220645d2857f02ed2c3e5148a27262a1c94949971318860ed46028aa9290e2d82410c39915b6162c61b43998b12313c56d8c3718461bdc410854509f21d247148b0f2196228c450856110ee48341cc8f64961f162462791ab184520862c48c4f184615f42a28749219d16267ad814d15b630dc5148a27104215cc2bd8c230e061624ad48f6126de2d8460283bd2dfa2c3a410cadb186e2084587868707b2516c62496d5174931266118f5b029a2b6c61b93690b1a2b6c61b88f72b8e312460291952525208641083db174a0efc7ad814d15b630dc7b0858d18462e9414188f7189210f40f7908b200a113c016820490433d6c0a68adb186e0f547b08c230b1a208447b85091892113c2a290ac9ec35c0c31a945a9eb72b6c61b816123423d6c56d8c371ec213aa7adcadb186e486c7ad857b18465c0c31a83db28b5486e56d8c3709ae30147b0c47f284a3d842bd8c229ec32b6c61b97030a8a3d828d0cadb0b1a30da8cecadb2341465621e857b112a20b40b94ae788f248c492989fe95b715dc90d8b6115ce2aa48ca8c4f0e922b6c5ee83b525ea0ef41e1924ca32b46541da96b717b946568ca8bdd04820f3c1d6814d08f245ec2ab51958e4a223c8fb9195161e08dc923861521d146569a9932f180a46746114ae7a4362d8432b92e70746223c32b8ae717ba08d49234ae7a62e2c3c1ec83a3112a2b9c44791f72406478439b9194a62f0e8c44b83b90cae08cc980d2bf25db1afcb405247a3ee0f6c9764ae7961e2b9c43987030e022e946118c4905d61404b1f521ba4362aa432b924717ba0bdc98083cf075605345015301989e2b6e8e88adaa48f486c5549301262e313c1e0924717494c5e90d8aa926020ef41db82350cae1c9444791f725db4bb447b96ef18914c061db82350e4a223c8fb9133073e1b0c91252f5989e47d4977c7c90e492b6e56d91f4a5db163c49f8c22a437486c57c52e7a38a313a926d18d161d486e5148a270c9e195490d52478b9a1adc611517ba2f61c92922c22b05cd206600792c12b222064621521bacee310a8ebc6d50dc60f4c09244d188f224fc93e84d0a3a3487c58783c523fa2e928d0c161186d46560a686870e8a15cc0b59339186d21e68eb91b510f1464e230844aa2cb0bb4bca49ff8df627fa898c00f0e3a18e4242968ea2431c74b49856c8b13003c38e85030b121c0cb4a9702a23f04d491150d989f621da849c2bf287930f62ce864f23964a3a24cc7ed0749124e24c86150925304e2d385a50c15301e980888e97e74a4c93493a096070f04a3645db8c921c8a2eac6f928a1103e2ed85d5081e) (q (ReplayFast.packedGroup 6 0x45546b44a0f9416169c2d28c410c9e576c5af85a70b4a31044df86e10d9643041954a0b8b4e16ac0928283040a282c5538d749417169c2d58125050608144df85a522262a9c6ae8d6504360fd46ad8d0b1ac6035c09e8a23141628cc6238a370bc6324a505c5e10bce282c5078c929447444c2d285a7143e288c6208c4d0bde324e1db9226954f0a0c09285a700424e3a4dfc12528ca26fc1f994c519264dec1df8aa71ac94dee9bd8631137e0fdc31d812528ca0fcc15985a50b4e2c3458494b58bc22c4a649d37b0dc226fc31d83f321fe16942d38bd50aca17845f04aa7a98a1b844df863b07e643fc31883f7024a519415985a7296a52fc6d789bf07e6169c31883f70c760494a3282b30dc243fca5a94c5297e35fc1458c9303de52b431483b7154e535413e54c5a6f604942d285a7173a2e8c2f08ba8a97f0efca5654b5a6f618c44df83f70c760494a3283f3056616942d38b0d161217849c754ad8aca07bc570537b8dc226fc31d83f321fe18c41fb812528ca0acc9bd8d731b9e36346f3828915c22b4448b8397068a3414a818ce8a8f71bf433a83bf0fb94b4e2d285a7161a2c442ef8b08937f4dec96989bea71f31345d481ef16254b4e2d585a526f618a431886af05c60b840f086e10c760fc487f86ad024a356471d92d31ba6097c640938f24c60e3cad293c8937f26fc71d4c4ba8f6348a4dfd1130b4a169c0bb89bf189552a6713845d1c0d523e2d285a9296951ee68585c71a6d51be3279587262951b622d8deea8d7352ca898d66a8cb169c2d5948ea8b7169c2d48448a8b3097412f8d40a8a7058cb01545192f628940f7891aa7a716bc6a953c99c7637e42d78d58a5cf4b9c69b53178c761b8498b4b4b96962cc29d2cb23270b0ed45b9537b8b4e04942d5822f04021774318863b0dc21694302860b08e24dec1fb83f321fe0acc9c28dc10eca462c0e193fd271f560c6234765955a1d9453c5385824a16942d38dc126fb0edc5b98bd515c21594b028be0a6f7169c2d2822f0c1611c4715536b96fe30240108bb6a6d33fdcba69442a6cf11c49705339845e430a970c22d18254b4e2d285a726722a821b3c5a50b5628ba16acd0f04b23462092c367024a08bc16a863b0b4a169c1c3860b295611c48c5939124c63702092c367024a18ec96983871b9e4e4493152d386ce0b5431d8629070e0b84a558278a4c74b4c931518b8c7618a48c552d387720edc59841678c6218e43708629166225340b38a56a4f731a46d9848d1b75494e48b891b02c5485647488e702c545c613e81e0a1a7088c0ff4f8f88e2304a659c21f23991f3e314863b04f21f3c6c64a738426085c6a047d78b4e16ac17182d903fd0dae6a48d9b062632ca1b3c36b05aa1b84365832b05e64bd4170836725c2295a1b3c6e10da60b5417982d905c647341b383f5077a18ec9c8836b0fae1b2c1b586e106562cc41db8dd28faf16941d183b9111e351c89981c728862f523e7c6cb0dc20cac6d58d571b9e0c3c12c8a5686d7541409282d50d120cd436986e10b4a16ac2d4803f14e64f3c0f181e5066652f4103825106d636ac6c694c91b9e34dc3eb813d0f9e1f941be8311015a45c46634a7385aa16942d5927b0dc21b2c196803f2a0a04949698dcf1f1e03ec8d88a732183070c9fe4a738c764e442d2862917aa0edc9298aa08faf085c06b82ce885b169c2d4852b0895104669f85af1acd04963eb85dd05aa18c431490c10d6204942ee862905aa18c486086b10b4a10b42d38c410fae1b8420884e717fa4a4c44b881d0c0e434a208c411218216942168c470fae29ca869d759183529ce2d28d8721a629cc92050d38b4a169c62085e90bce283c50582d50d121b4c37081311a5a035ca5f92c521a60a0c8e6836694e736942d385a5188217a42f38a0f1416031c5398d2c8823169421685a718821f5c36986e10db21b2c03f807b0a9e5d6460d8411087a37f2869c5a507922f541db8dc0a18316942168a0d0fae177486982d4885b1f5c2ee82d50b4e430421690d38da61b8417182d921a6473490a8e2aa4f7089417081e0a1a74bd40a195050da618c4370862905c60b6491a91cd08da0d9c1fa86ac885b1f5c2ee82d50c6218a4358842d024b11b436986e107a65d64092854ca18328842f08a34885b0b542ee86290c621ac42d285a92182119c21684a31c3d430616a85dd0c5218c435895052182434c51a9315111e47dcb5a8c3b0ade05ba869c4d30bc2434c93d9314a1a7169c2b9857b2b1e3082860c5a72182107c6f750c1ad3630227c7c5a527a63e3c19947d78fae434c314863b0b4a169c2d58389070e078c860827926724d061dc9280a6732ab42f08aa6a1a71f5c2d385a51882311c377862906e218ec2d58389070e078c860827915425b941d147d786e20b542d285a7057a0e1c1fb82e12182434c3eb8aa10772374a3ebd3390bc215943eb8aa6a6732ab45f087d787721f5a98bc1630fdd4bd636986e10b4e16ac1b4885327a54b9ea628d08a5c345cc65452d3aa0a497e37087390c76169431485ab0d960caca1883032362494e056827ca43716942d3921aa49b0c4ca0b52478dc21b2c196521587ea0d9a16ac2d5222648520b7c5ab0b5205ba91cc3131aa548a633786691619486e5ac85df16bd3e3e1c386d30c761b8431485a70b560da49e983d1271e) (ReplayFast.packedGroup 6 0xfdc6c04b1182723482507c20b041e36043d98df6937f14642d385a90a3637bc5ed8de890ab0d5c19a94f919b5211e02480471ace0d5c66d47df88a251b422b842d885a37a23ebc6e10d960cb49e747b38b4a169ca768df88eb3114497094dc87c704e408743c784be4eca0f8c20d067e07c21b9c5a70b560a0c14a82051acd0b1e09e80d72b460b1a1b5c6310c521f5c1b5919d0d5d0dae314926f242e088c861429d8bc2177c0bb41678dc21be40b3829d260e16942d38565165619c439788a1241a4a3a14ec5a70b560cd41008aa728ca16948ad805107ae0a721a6d25506990ad61ba8a76853b081c038807f066a18c431d85a70b5616a46cd82b71a921f7c6bf836b06e600dc061802f089203ec6ec94c108ae5fdc68e4167866a2a9ca32919882c700d491141258b4a169c2d5812502ce1d64423885503ca058c14182b5078e1ecc3cd89bf141e358c1008aa700e20f8c5988bd514f20a741b981c71a823424586c0d70359283e0b1828310aa211c50749bf856a058c42a88470eb2059c1de89bf0c6218ec37081e9068a0cec15d829d19aa06341d842b590aa211c3ac8167137e0e4c93182b50676365a15ac84710aa0e4c4df816724c604946b18aa72331058e2d588470b4a21540f2875902ce04942d3820502c634fc5868393077e0ad45a541638b56211c2d2885503ca1d640b389bf0676350c62085a7024a51443ac8167077a18ec37094bf03de0ec45108162961b169c2d58125040a2154423875902ce0ef431d86e121fe498ca568d6290ab211c3ac8167077a26fc09286e10b4e16ac9908855040a2d2c58694ad1aba0dd45f04b0d82ce1d6442a85a7077e2c3464882bd05c22c4491491a49923059c423875910aa04944df83bf161a169c2d582050f9e52f431d862904f12c3642a85a7161a16940b38759077a1b8499094b517aa0efc584485582ce0ef4423812510aa18ec31482d104f1310615a8abe96bf18c431d886d809a014415d48558c6218ec2d39147279e0aca423c63b02ce0ef48b3886d108e059c1de89bf07f1211e0e1875902ce16942d3836705c221541df856517aa211c5ef486d937e1b84365832a90171a3c8d185da853b29e42d28bd5137e16ac0f2829d16611f3e6d5833b1ae51d663ac8c410f9d1d6609287cf0eb22dcc4058ba705c229a41b383b71921202e3e78759024a169c5d18b5f15a219d42d28b9d0c9e0af44df86e10d96177c347886d10d6202c90685b3251e070c19593a496bf04943e789bf0dc21b2c16882d914d20d9c5af875906564e94648c1250b4a2e744df86e10d960cac67c47cf824a169c5d185a5173a2ea42f087cf19b236340b383bd024a18c431d82b31ae60a2456847cfa28e324a0b3c1250b4a059c64885a717521f3ca768cd999b2324e09285a5173a26fc31d86e10c521b2c6494cf9a5022c8a66cc12512f626fc92f94bc8f9f04942d3816717461bbc2d28b9d0bc232443e781c3286a16ca648cc91024a16940b38b9d137e18c431d86e10c521b2c5af86af0d66430c1148c9384f20cac5349341164532460b38c41824a1b2c2d289bf0dc216ac6e98b5f05c20b8c53481e107720cac5914b5f824a169c5d185a5173a47445d44aa78b4e16ac10f820087c72a9c02886310c760f8c9218aa78dc2514a511c03d0b5616a404c80fd005d1f7e318863b05660ab46f345e385de08d4bca45cb8332042215acb09038e2912156c5a70b56088c100416782ce172c15a8daf137e365c3ef86e10d960ab466c85e30e720cb407d8199236234646488083027a251e0658a23017d178e55383d7157d0ab655389bf1b2e049437085a50b4e16ac3658047067e04dc6b18201040a0ab48a29147040e088c6488d7d0656373c066894716b2486c2f192c4954f04942d385ab154e358c1eb8204954f26fc6cb8373067e33640c7819919f2346464880cb2a12288e3b8885b8f3606b23efc04f00a21f7a15ac2b502ce049431d86290b4e283c42d82d104f2451c511485b8c761b8455f83b510b62b82507c63b0dc2498c983885ba4a61fba3e7c9bf1bce0fd43e742b582ce26fc37086cb06560ad436589bf0dc20cac42d8367141e26fc3708739262e4c4c5704a3399a633a42e38cdc941f216c36589bf0dc20cac1b38a0e944718c431d97e8941f4c4c0108b1290b71b2c4df86e10656070c31d862910aa216c13e4a0ba8361ac242dc6e10e721b2c89a48558b4a169c15e82d105c22c2458892d30c9e48a442a42b5824a169c8a386310c7616942d58069009a246c0f082d105692156a1d85b28b97059c2d38b0d0dc24c1c2b2802118990a760e38d4282cf169c2d58125050608140b38d75053a07bc2d38a21024a0a0ca289316853b059c14e85a70b5604941418205295a35d20b3c29d0b4e16ac0928283040a169442a867503de35941fa816717aa172c5f041679ac6356c31d86e10fde059c42d8c6104ba485242dcd63137e357437085a50b561b2c42d8179065a079452b82591a7d059e370863b0fde26fc6ae862904a2539c13e885b0dc218ec3f789bf0d96059c0bc933290b705e4a704855853a169c5128a21262e15923efccd9067e358a3acc63b0dc20fd487f429d941e282c11b82ef0b4e16ac0928283040a26fc33a81ef0fbe4a5c6b98d5d10aa216c88287591a160e9c14e80f52ba21e6c3c494c3087a)))) (q (q (ReplayFast.packedGroup 6 0x169c65894f0944704cc9d44a0f82b654023bcc7bb0ef126fe2d285a70d52499a4c4c35728c9216e00295cf1a59211e2d285a92a911f9e71d8c451c311f7e7118dfd0a36338a1b9d3d9014d048636986df009e014c29f40f380d201ac60940058242001465a803d0c7218ec079804f01f606440cd91b1014205fc6f840f399b60dcc0798cfa86e704840028cb5007a1b4c37080fd059205740cb91b1192a375c028929916be359c1b9834511e51f4e02693708f9704d407a94c68f671e2442d40f39a4237c409a8005196a05fc6d98c6f01a203cc92b94e48f1f1aaca014777851a1f2a2e5c1472b6d166e07d91b0885b066c29f42cd8d4a1812090c121000a32d46f782cb88da532a164c04d14450ab62d385a9232504866f58df30b263482079c25104be09746a583671b01001600282cb1b3a042c10b82131b021f5c6a5400581e60b2c6ce813b000a336c07685cb021e324c07680471bd60b2c6ce813b006a169c2d4877d0f061e243b1845129ba11546f4844b0a32048419a833f055a359a002c0f31bd60b2c6ce813b006a013c166842d0f0632440028c95008a1d743d582c91a960c4ca7b810f19f603ac00681c90b361ddc637459b8b5616a401d8988859303cc6f58c91059a0b2c0028c9502161b84365832d0596042c3eb8d81008a367409d80350b4a16ac19994bd03ca359c6fb8251059100162168783009e0b2c6ce813b000a352c01f917d19f603bc2cd810e800b10b43c1878f1b0203cc6f58c91059a013c1658d9d027600d418994f7021e33ec002800d22fa1d7401d87ab18de096c0e4478f8596367408587d71a9653dc0c68cfa885b03cc649842c854b087c15291cc885b03cc6f582cd0596367409d80350ec6012c6f4842d08c637ba216c03501e637ac16682cb1b3a04ec3b1804b28b637a2166c45108aa10b46f740f39a4203cc67d80ef05963674166830902161b84365832f0276043c3bf879d0fae1e3a166c0f319f603bc1658d9d0276172c087877f0f3a3484166878f961a3602166c2cb02161f5c0798cfb01de367409d85cb021e1e143f487830f5e0b342d39417070a0cd43d98aa71bf237dca3586ab0d1717ac5ad4653810e034c05345cb859636742cdc3111b6503ce69082cb1b3a04ec08580f301ae03440658d8118de32543eb803b009a06548be8ca91be6336c4df93a881e70b2c6ce813b01e606b2166c5a50b4e081c10d82171bee3604354846f0c1103ce1658d9d0b361e7c1668d4b0b960c2407945cb8596367408587d71b02085c09d80350b4a169c2d585a9297a078c6fb807f27ee2f6a079c2cb1b3a042c2cd82cd1a961f5c6c082170f3e1f943ce877f027600d4087838506fa001407680f301e21bcc3b08cdb10ea1f7c4408710859b1e7c3f2879d0f561dfc09d803504260c4c087838506fa001400680f301e21bcc3b081c9039a1d9c329884908390b2e2d382cb059a36046908139161a1e7c2e58df7229237e22e5c2cd1b02086469080d702721a2c01a8c410ec10d6604280a6859b172c166877f0b4a16ac1ac8c6f0076024c9d88d4b1b660c546908139021e03ac07691b1009e336a1acc2cd249e33641ac8c95010a029c12883670eee352a1acccd906b20b343c78d4b1a4204e49f2877784be36ca345c049108e51946b345cb99f603bc166877f1a4204e40878359861252ac6a583151b650b2e08580350dbe1b842d585a91bd60d641658d670092324c3bb8d810416348409c8a0f1bae1a2c1458c95009a33e43e9803b0122172c01747d399f20b2c6b387771b02082c0248359006a31bc3e987e699f31ddc6c082cb1ace00d40248c930416348409c8deb06b2283c6eb868b0516064c64a468b9bd61a2c1ac92c4941f082c02482890d164b123e9c5a50b56094412d93cd1a951dde3bb8c950fa631bc1668deb10ab493c26b95688fa716ac2d293b11a960b2c6b382cd0f561dfc6d9831529de094442a80930fa5215631c86292c4e12c40be87d399f634841f1c0ef07c51dde1668c930efe01343c78d4b1a4204e43bb803b012246c40758db30f9b0c5408747778596359c16687ab19261e3c6a58c6f0eee36ca3c7c04d04560b3492785a50b5600fca5581e127620c241288c6f27ca538c0998cfb22fa336a3bbc25f29dd0b2e1ac8deb0442473416580db019e36041528c9486b311443e642cb859651941ab8cdb0266211c19a80350ec61e3ca7c42cb8442473414185a50b560d643c8878f0fa61ddc1658d81054a3254aba8c6f09864ec46f48d4b22aa08546fb42cb8442473414185a50b4e16ac10882191a9637dc0f0860504a21a2416542cd8f160b341acc85528c90b3601a8d6700920b3466d8133141e31043ae8359192732446f5435999260d6266cc0d11a41324e2368dee9923036469043599bde359c1668cdb0266283c01a80490f1631043ae814906b203b40998121068a375c1f88c911b0131062d385a908a21f3499c8df708ae2f6e2248de88f9b16942d387cc96230324aba42cd859a375c58883f11b012c466488d670416359c02480350b4a169c588875d08a21f7ca988df68f9b54c4a6e42cd9ace2f6c6b387cd188236041058c931bd6036c166868b8b4a169c344868b0c0a37da649cdf91ace31046c0820b009200d42d391491bee1f7c588875d1923035c6904c4187ee37e25edcdf90512) (ReplayFast.packedGroup 6 0x2bc42c289bc8c131ed4040887115e2270c4e58475083e19443049285119a2adcb2588492586274a55bc231046a46bc4c046099396270c244804109de18244e784d9156d2bc62b996310f6a02042be8ab98af62762438c0192bbd1ff657896448fdf1c2c00782f510511f4e16896328f9f003c17a970086df014402786e30daa0dba3e6c051009a190431a82ba8f6b0134027857307d206a23d4c45f28151e4e07084612a2a1122164d42127ba53da0e5c6fd27d905461ba934480af015466681cb00aa015c0bf8d3080af072c02a805702fa34c202bc2c9039600ec02a8057018e001420b86df0dc216942d581090b96329464380ed019e03346948d0f08da4ec44df81511a124b9c6858d19062a043c9ee95128b9700ec2d585a90fa5072e0e582c980aa34b20e5c1cb0b960b22208c005082e16bc20894b1067e33422e5c46d0396034c02a80c71a1e13cc3558d3a8593035402a8d288397015462d41118f12047a02ac05b000a03440658c9100aa31cc62989bf054a31fc6308c2918e2101c2e381cb18ae0b2462c80f50222172c21f87932985172e28c85cb18ed044602a80d10396315c63980cb18a632441528c61137e31fc6148c710b8e044402680c70dc2169c3658c5518ee11b491b87d718ca0cbc97a8c5f06260cfc58e42c9800a30a463884070592065462a8c7b0a3617e6aaa886e8397034402a8c9118e626fc63f80cb18a60a946308c2918e2171c088804d22fa072a088c0050b4a169c01f811113f1072e02a80d11922032c62982a518c231cc4df8c7f185231c42e3863b0dc2169c62c8c690fde15941cb819918d904462d78c5e80ab324406c8057018e001420b85a50b4e16ac365803b276201545868d51009a02441528dbb236235b407581cb0b5e384c3d487b50222166c0cc85f9197637743c283150fd2099c0cd8da1280e533a3dac5ab0b4a4ec46a88005082e18e431494a7197653bc12893250171044606c8055192200142d585a5276235440e585af1c2608b4586804d007602448d880c70dbe1b84084811102fe02042388e1e8f53036402a85ab192216949d88d51161a0a946b6804d007602448d880eb00ae1ea43d787830bf2337ca0787b5067e37741f88da08bf336ec01d87cc839703642d58c910b4a4ec402a8d51161a0a946b6804d007602448d880eb1b76015c2fc8ddd03961ea43d787830f6a337c3e6c59b0f9a32ea3dac057068a503a0e5c1b100b2544c1dc81ca8bf332441f8805501b2324458682a51ada36ec2d585a52762354402b80590dc2169c3658da106560c3c5a995130f561f8c1be826703de37741548ab880ab032c02a8c9f019601546148c97000a32444df8ca10b5616949d88c890b5e00ec06385a708da17e464281511916171c4fe923725ea323419f8b968bf311b400280cb00aa30a464b8407192226fc65085ab0b4a4ec464485af0076031c0278143246e0204646821f1916171c156880925a21224a5742ad8362016c02c87bb0f621ff40fa951306ea17e20a8c051154e48dc97a405580aa013401d809102b646c202ac04d007602448d88c91054a26fc2d585a52762015406386e10b4e336c0628283055221c43e78c2902a20ab469f8cf11a9a35242e38565072e351a0a8c0eb000a18e436f86e10b4e332c0848cd119a63374519817f0362101ca0a85650ad605443da4c298b4e16a4ac642ad800a1f3c2d78091018e0314648804d007646c415286d30dbe1b842d285a70d96166c0cd812b22424dbc156812519c6330c6558c29196d338e04886d3018e03149b781250dc21b2c36f9121000a16bc026803b236203ac15285a50b4e338c18a8dc91ac636dc614c5850b8e30a2671c05700b2043c3be87830f2a1ebca8981cd19e635c4005858502a91f3e6488091018e0314154828319b6013401d91b101d60a944df85ab0b4a4ec402b805919d235cc6ab8de70b36331c71d8ce3021e1df43d3956507ee1f3a671ccc70b5616949d88d57062a373a0a8c005007216942d381b10b5e1d340a88c28937f11bc4df4cdb8b5632442d293b10122013401d91b101d61b7c3708119021205fc64882a500ae01640638d551ade06c40628283055237941a287b98f720472648c0d701b2031c6488d851b0e362423695a6859b16942d382cc996311543b1484788ae1d8a218c2a929a9001600295cf000a211c0028e1f0b4a16a4a6d843090b716942d594d3276249fa218c85b1c4e08542188207043232c41fb8e2a996318ec2d286290b5645c46a0485b800a1694a4d8cb118ee216c0028e1f291e533c70394a91bfa557467184c30336327a66cd56f0eb932d6a6a82d1279526266228989298132c60028e1f0b4a16a4a6d4431800a387c65885a50b5210c42558c769963216c62080051c3e523ca5485a51c4e32c465f8da5196a526c6fe4cb58436216c0688033000a012c9fb876d00661d743bf85a50b5616a4a5d843100fe122405491170012094408781e1247132c642d80d1006631040028e1f0b4a16a4218949b091205ec680808701521db465893f71bf932c610d8da49937086410882171aae53646d54c95845e438a2cdc04f0b35324e1048d5a9923035c0688c6298df04d46714c45809601246b44c41827a36925edc207239a49fa586c0d919351a2e2d394f10d162c325afc6a509e52d6e117915e961b)) (q (ReplayFast.packedGroup 6 0xba447a8985078a5ef2466c00f007a00ec01f87d301f244a4460886513291f4e01d803f02ee21944714739a43219463e493fa8c1f138c4aa439d883e0e722f1c1610301170e29585468adb1be4903450d807e010433085c287d70f041db85e2873b0e8c934910082cf14349c94089a356233200ec39d0c1e01bc036807100e6022400e87d281130fac1ce860f0112059c4a787a32e2510768738848848f107441e82350dda071c950837b2f56098c5e34167811215b41f5839d0c1e1bb41239357123a0e8c0e3889717e649b44aa93b91fee25a42f585a70d0a25bc8a88ab681130fac1ce860f0dda03e43f58089243e2482044c1670c1e0e7407c856d07d61bb401e803f26ae0ca41b88089132a19aca1c8259261502261ce860f0dda0fac2b687eb01f20a0c33b8c2b130a095c4be92930112225a12bc03b008211fc2b7951082cf00f401f89d306e20ca4307839d0dda15b42ce928f112a274c39c887709f6225cbd583eb0fd603e432b8251124224f432882470d020f2c16c82b302ce4544493841f04ae2fca39cc60f06e20e7437683eb0fd603e41748739260e24824e9c60f0ada0e749478895107a24be37687148fd70e8c1ba96e48adb0e7430786ed0fd6274c44a883d13c615b44b090f5125d15b64e98895107a0e7430786ed25ba0fac501823513c6094445d89d3111e44cc3f5860f073a03e448e82ed074a053487386ed007e01042e085bf0d9a18b432d896f2eca15cc2b68ab7a8e2256a501c9e3007e010450185c10b7e1b3c3178661156e248449383cb0762053423b96fb12592ade4e98895107a1fac1ce860f0dda1c541ba9307129d280e4e98895107a0e7430786ed25b9278e4e98895107a1fac1ce860f0dda00fc020800f26ae278c96e85c093c72584010898a93a743941f547eb80e201bc0368073003a183c1ce87d38fa6223c8738ba48fa70fac32b95850f9e26f21f5d21f0c1e0e741f587d3118203e445d87cf11790fae307803b007e0fac460823d250a0b444ca827b0bb61994331889712fa59b44c543eb873a183c07c83eb0fa622f21f5c39d0c1e1bb4037806d00e201cc00e89d307d619ac324854887d700ec01f87eb047a4a1416883eb13611fae1ce860f0dda4c3c01d8041118e234446f847f0cba1fac25a49d380e201bc0368073003a0e7430786550cee574a307c60f0fa6238a307c39d00de01b4038807313a6183c00e89730df2461c4cc89e3245a27aa4f1c07100de01b4039860f003a25cc1ce89d98df251c24e9c3b9076e25049ab89988c1f195c1ce89d312e61be498789eb0c1e0ee41db89412d522662307c39d0df2183a4e9c657073a00ec02083d113a61c8c44b888f24da2134873922b14364fd40fd87090bba5d2c4a08ff7140e5a840bb866b243248ec34686b9046218bc32084d310c612d423a89b293a70ee43e78940939713ec76d49c387be270a4dec3a30e460edc4904991808e4ad24c0d2091091241e0e393fc909315fc5d247b58afe183e33b85488a9717944fc453d8a024afa1f5c66504f50e7690f839d0a7a267c3e783eb0fa6239c11a894905da0e8c28ec88f22660e940a6803d007606021f7c13d1df50fae3e787d312920ecc473439d8c1e487c1ce87b5029a1a1c037806d003201c4039932f07d60074b6a95df07dd112e9d5851e87df1d1c28e83ef137a112c4e7451d93c62854225c64914050fbe971843d120e279a1f5c3ef0c1e487c3da83eb0e8e54d44b743ef8c1e487c3da806f00e60cd4379802107d614642a584f90d0e0fbc2b987370b1a2614b5a8837105a5c5c28e843d13210fbe1f78519003201cc47b8565089615ec856460fa43e183c3da43eb87d64cbc4c0439da43e0e743dac87300de0064039854f0f6a212428c84471396008443892eb12d1272e03980190a32111c1ec83a9132221c621e90ae909321249398980909321cc1f5c02107d51ed6439897300de01b400a801900e201cc1ec913f07521c0c8a18a1b089604bc4e9843d20123ce41a29086873b0e74307c74702ee192499789d30af65a32282c43d02e50e763a3839c87d74cbc4ac439da43e01bc036803b008201c403987b5132a00844b7963107d60074382854f073a4bc44d885050cc24374b15914b0d9e12d48dc9158873b00844b7803d008201c4039860f14024fd42ce8a150dde17843888f15214a3d8c84d88810a1e0e7443a47b5a43e1ed444a93fa8f6b01bc039854f104620f442489d90bba17ac55b8715107a21c434383d913962ae44b487b512b12ae601f804100420dd44c5944d1241272e38189ca956f1774036803b007e0104039870f0de61bc44b089590b7e18b433084f32b2a5c0c2b88e7f12a9276638886eb13974dbc4d2c573112121c637785e50e212126038806f00da01cc00e88908f6b23dc380971c8eb7193c32b88d48ca3256c496837513d514f64bb8a350042267a1b9c08501920dccaba4505807e01043308650803b00742b9854f0e1604b429e85050dc6596a00ec7b5010200742bd85732c6226942b988492db626f2304c57f13b100763da808100360074304848907d2006401f80410ae658c4aef857b13b2272c33b8871139e4a1432d97c1119a58ac2df89d30eb624aa438c67709b239744e9475b8bba1d6c1d148498b0216144ec46518c1a16fa304c6090ae658c43da80811572) (q (ReplayFast.packedGroup 6 0x7401e8017007e01c4146828705165d1c6b58ddb1972353c0fe83530626367a224c015006201b40398a2d0c9213cc26e851d136e4a4c44b884d236e112451a451d8062192400e89170cde00ec01f804127f6225c4268691057a0afc47382c38cca0b0a287c64109691126018801d122e00fc02085dd0bd628341ef85bf136e198ca1e82bf11cd091e36b90ea82cf1bf43ee4089806225241ed8941002a24f400e88eb00da005c00c807100e613cc26e80891256163cadd81ff126e112430685e5233640440f7891c81130054a9a893c802b00ec01f8865006200740378015002e01c40448a351282238c3a3970b077207f41c8897305d6059c50381c71e423fe40974167803a244c01e803f0082196c46885bf1436177437e81ef27da3fd42878ef0811300ec01f8865006201bc038808912921d1cb858391123a00c44a4816711761824490416780e2007400b81fd208e3ff419d83db20c10226123970b0e8e01c4037839102ce01bc0398088848f00ec01f88650062239c12391fd007600fc432803111ce0ee44cf82ed0062007448b82330a3a4af2123c0310772007448b806f00da005c01f807100e607f44bb839106ea3f047f581c703de49044688a2082cf091c0b3450da04a39a412f8fbe87d7152c1e4c5eb0bc22852162c03f008258ac2e086452bf9091e01e803f061e0c447774167807a00fc7e483151dfd02262a7907e806300740b385490fd600c41208089116e25a447583a3112e2254936883d0792091c2868904848f00747fb85eb122502263f587cf00621fac2a481670cd6022415f91a50bba091c3e082c507be277c35b89c287bf00fc0209660858b02240b386490cd60afc2a487eb00624fec44b884d0d22134c01d80410589091e0b386490cd6022415f85490fd600c49fd8897109a1a44269803b0082091c49682c588fe12d431791ae848f00c43f586b707be24aa044c1670ca215240188241011200c41ef87ea80631fac0b386490062091c3e782c507d62302162c1670a9219ac3328649007600fc02082772c6a0af425a84d32b264fea123c01d0fd6091c3e788ea858759ec25a4247803a059c47a957d112e21342a48031116e1994324866b007600fc0209633057a1a442699635096900c63f583350a92059c324866b003a00c446688ad11ea0edc11a97130ea2225c44a83bd24da1efc42687d5107a1f3c47582ed12020b0c162850d120a091c0e38ff70bda0c5c93c831a8a1b00743f58549007e0104330850d0b7e244c2ee86ed17a2591447e4901803a00fc020868f25421774b308904919b1fac2a481670c9219ac01f8041245e0afc3e78921137a1f0444b898b109a1984afe85be8fd718244668901245e1fac4a74901919a182400e88f50ada23ba466c6090a92007402088cd11ea23bc45b82ef0df20f04bde971512012336304854902ce192401f80410fd6253c45e83c32bb6199448e891912c2528c4b947eb82ce0f14ace4609807a00ec0af8180848300ec01f8241290915260b38649003a1944304854911f625f48ee83c312aa576c3e789268a93059c32886090e8600742a488fd11ea2c0c477812d07a60074739814d02c211dc480454982ce192433584e30ca24a4c44b884d0d220af401d803f23ba0afc3f587cf0a911fae0b386490cd6138c32886092526225c4268691057e0af401d803f0fd609dc46047eb82ce192401d803f04ee0faa307d20d27f518260b3801d0e86182447e83df11de15fc8f6460982ce19ac8ee91fd0c9200ec01f89550c1e4a4c44b884d0d220af415f854984ee22f21f5c8bb25210e7637b857d0a91095e1db875082cf0fac0b387eb0f9e007446686090dda1bd448989411436095c4d99293111e44cc42f89992b12238c1ce8a0711a3196c46842578cba23445038c2b04ae27aa466c8a1220a483494988cd0f9e007447d892710be0e8c4be9589118d23364538757114248343e7803b008219743929295272219044e946098fd6233433c872d07a615cc395801d00da46acb79812d0c11233600e884912251fae3f5884912e51fae4b986ed11424834949895528e2095c4ad41678fd6223c899889724da007448783eb12de1f3c49e885f132a562446f8657077223347fb85ad132a00744878679002a00640bb829d0dd2574c50a85890b4e1c241ef8166919b0fac4b787cf127a23344d8801d121e1fac447913310be265444a883d007e0104500866102ee16fc2ee964507be273a466c6550fd6223c899801d121e19e41f5896f10be2654ac488df077205dcae9858913ce0f7c35b89ce90bf0f0c9c647eba52626c40bb86ed07d625bc3f588df130a51c44f347eb803a243c01f922f0746265457e893c87d7007402083eb0fd6243c0bb80f923ba26544508969241a24f494983a313625c5446f47eb803a1be4466891301f223d400e8913007600fc42f88b712d21fac47548d1807e01048a948cd87d623448ee88a1241a4a4c453875700760104466892708fe19744e9d7fb0969233687288cc930b0104b8a48d1a3ba228490692930df201041d188d113665c5447148d1914620f487a43eb803a00ec01f83eb13a62764480892d13d6477407c88a1130a483442f83a311a1274e1f586f9003a243c4f3893d078a0bacbde4969801e4a1a1f5c8cd0cae0fac00786f9003a00f401f97012252) (ReplayFast.packedGroup 6 0x57c1f391188e6b27fc8da87348c2f185c30e92cb0e4122b6343868303fd2186009846d10c1227609b811c8fdb037c1cc43278cfa0c9a2f6c04b0bd90a261a2828889a3160426847eb876a45923aac0370ea900f626c803c881f18d4207423b8b1608ea3eec57d2619181e09986068fa703bca7d47cf841255923e0c0cb2a1112b61f384ac8f1f0f644d3475b8cba4f8a3a8c00f2b211ca600794308657003c1954331801e0cc2374c00f0dd116de00785b68e2f1b2436586cd0d8e0c92347c9872cd5194e3778e34884b198421244b98c6a12e2196c00f0659194631697088c13192cb2e460781da043a213c01304de4ec4049962702fa109a2f6c0d919611706906910505da50a430b839e8a97301c949454985a24c4a28ec13d0e2913be959927d0c0d11269fd87c90e8506c60d882c885130a2410587b6865f003c19743eb827a022c06595d1072e1e6c91187950006054a1efc00f22e50f2612e865286f300cc66c430784420c740df8307240607f2162c227064251a4a0442c3806603243a74287828e54f2142c14722fd094e06880d91cf90906385812d0a7d059e21e93c681130d949c5836880e71bb437a8c3280e3422476184c3212101be236878e80db0344a9c403f8cda213440e84d925f900f623a866d099500ee32f827d04ee18dc0e18a0a8063004c36e89432401007609b9054803309dc13e81b903c5005e19e94f8802b00cc06895328027004c007801505d25c0200ac0130f9e0054327859d0062007400b803d007e25dc477823700da1ca4bca8895077a006445e837912de1d1c4a5957110ce256c37589f112b1006601880130f9e00fc4bb803b003101b601880130f9e00fc4bb801700320edc01d88bc807f00f401080168077004c00797010dae00ec01f963307ee0fc439f80418c4e18dc13f403d802e00641b880130f9e00543278031003a28d44898973046e0efcbca83b711c61f4cb19889d07ee0fc41d48a1a802f005c98a8014802f004c3e78609129e2664379801d11ea00c44cf801906e201c400b81fd002a225c44a8859107a57942b2963b0bba1c5a00cc013007a00fc19440158c12007400a88f50082004c4c5932b118200fc48c865b132a0afc337800f0b8217748d24015802600c400e806f00da00f401d8017007e010403880730032005499592410f9e58cc0fe89610652219415e83bf06e2579c500963b0cde059c4fc40158032004c01f8041002a022448c88d50f9e0edc14289608113004c04487cf117a00844714089802a0edc00c8013003a005c03887cf03fa0224435824104a60a163f6928884a7258432d896e8483004c007803100de01b403880730d1219bc15f868f058a17749208a072c760faa044d20d0e450066009800f003a00fc02089051232170499586450cb622dc00e890f0bba2634b894015802600fc020864512321d6a009c0130112005400e806d0076010403984f304a6243c4d881770cf600641208a010cc212d4239847f13ce15dc27d90e9256e20dc41d88811046226438c851306221c92120c0410076004c00a89b1003a243c04493fd038e237c1208665132a12d41da823708e630f200cc073002a11240098253136205dc00c85dd07be280414283c884a701b4039801509e6004c044801d007600fc020866d050e244c4d9864909ba094c39085dd112e0f7c4268a070d221f0415e82c311c50a1e0368073002a13cc009801d00de00fc02080710c92094c2ee85eb050e23ec4d584dd0b7e153c33182e7118e0afc81642878892192412985dd00e6005400c83df07d60a1623595bb088d094e4c687208027004c00e8015121e19b404484d9050a22dc32a847500da01cc24484ef007e0e8c44b91a7109a1254348825304b6353c42e4285803a0054009890f09b219b432a847500da01cc24484ef0892005c01f8071050a15cc28e9293112e207442684cb0d1a10d42ee828708d607fc48585c71f651476044803d007e01047ea8f09062a418a142c449050a23dc00e80150026243c26c866d0caa005c0389293112e213434685dd2a4658ea143c01d007e01042ee85af2cf10a1600e80150026243c26c866d1216007472e891280270a1426b806d002a0074038828705ce01cc24484ef00260314044803b0a960afc28e825b0a9238fa2a5c659046601b400a801d00e20a1c173867b00e612242778089007a00fc77a8fb91b060c54b1288970e450a161438015050a237a2a4c01d007a00ec00b803f1c92395c7328313051a0a2c514428789ae0054143808900da01cc24484ef00260074062803d0a3a152474383151d711526143851d002a19540368073091213bc2a482930a965d1c44792928a97022401e8cb9062a36e22a4c0150caa112404495db2d6e265228ec0150caa19ec0368073091213bc2248013003a031401f8d4f1d3a4a4c44b888f2d065dec149899507ce3f42143c06d00e6005424484ef0892004c00e80c5007e13641438d4f1d3a14741ed8fd08a3b192c1468293287a5d1c4344287811200f401d803f050e3c4413b8f0107ee0c3c77c428781120c54189903f01120c5401d803f04ee0fdc83b42858c961c8426c864b0cf611d40368073002a12242778449002600740628089002e01c444b888f103a2134348868d0bba0a1c2668c99086a5d1c235828503fe3a92143c4d90c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd84ad84ab981aa1d843b684d701512ade0cc8fa5098a3a5a55ac00f063e1b92550c26f2c4d2a7e54f8aa10432082c7f94aa1953e3f8c107901c953f083410d82171fcd2a760db916e86ab0d54bc14a9ba7de02e2548c21b2d112a1e0c8853894ff087c0fe47fb964e2d241e18ab48f0b599c1cb87850ff60eea538c133067a428c00b4a61a6b200ba528c7070a7d25be051849282e305c401744f18af213c44b7400b8516002a506ca0d1ecd293e75884c32055291661b84c509823b2a45dce8909863c32286c50d255e22ea419c577106624fa30dc61b2ded290632b823308f219ec520885d112e4392520c6bf28cd28f63e490e4946b032c75c48c98afe19dc32a83b7046a478c39386b91192225a516c501259224fa514c0e32489288600785a70e125112018c6e10061095e11a82568bab44cc87382ef0782175250fc235076e44b250dd36123b92506026894084db09b40efc1b903bd16e62dc959b2a59286607284672a7d28562378b5e942701ecbcd4a0f8ac206824d8c59f0df613e421e8875105605ca46bc8d7136106fe0df8200941b3d742c98f4c94170bb41778b22940f1be437a86f71709280e58b82ef164928061df83c316fd26c64d88a7893f32f0c2ba8bcc93ef037c04049f38b7251224f8c04f00a20d92111c051044602024f5c12d0111279e2bc857d1681278e5a885751691278612f89df8b5e05ba4e9c07900fe0b9a4e7c4dd2729272612d8e6e9387164c85e486d8c5e189c43649b1947e0f1452c48d791ae26c24dec57724b126de0d197df018926ce5b982eb166126c653483bf1489235e1e183c114790f561da88c483b753540d0416f936629c44d881db15420f540b78a910af24adc4508849153d05be0ed8aa111ae05bc0ac8161150e1bdc2be91ab114626dc41683c3148257dc2828a9a936f228c45088230b82294417a8387065a1fbc08593ad150d26ce8fe83d493630f5454f89b123fa29c24d8c1db154226c454386b7152215bcbc38a7e9363076c55085cd14a20ed43d1c7a30e4913be1e1910289970be40f043d583b62a8453086f907aa51c454843d5953e29840ed8aa101f229c437c8a2714a20dd4a398848840b436441b41db87b6076c3a38a9f153a58bc54d89a511ed076e102870303b644fc5204205950e08141ea858d15210f560ed8a41227e1c0454d8501040a15cc33984ef087a29fc2658fb109a613742ee89f31539076e1ea8a61040a163c2c68a871522221c0ed8a9a910f07bc57343d58e0a0f541d48a9b2e162a747fc9573150e2a4426e84ca840b081497d8a60840b2a7c92492b114824c2454d81ef066a2a7430285e523be406c42c933b040a456c44381bf2baa0cac5284937890624da0b6c30502da0eaa33ac6752df1205e40b8492935f20dc91849ab877e576a4d3ca4f076e2ca24cfc13503592666338866b1615070611f81c0881b103421741018ad6040408b4995810e054a4c6cb4b07820f14558498b81a21f2a4c2c22b044e09da4bec0ef249925de4b0832b05f207f2144c2892a5125ce07694fa92df1bb42bc872c8b830ed42e0461b8c361864bab496981ea055244dc57911361cc4399883b2731259e10d90f092c30bd419547b9806a04e406b874e8017082c3db8775017e002400587b892b70f0c9d34959844a0caa4aac4612b31253e2928590913715e49cb47a987a60ff2219c3d12bc50fa63d49521086614e20ebc1d7239d0e9610e967084930bb41d287f5113650a20fdc0970171030e1f4812d21ba07ec342939d088a0bfc0618248926b02dcb1a930492130cfc3e548d9806600dc01c80351dda39142558eea8e8719248ea8742911b3f847ec85c71f69098613088968e6b22348da91aa8d87038c17345b187a616c224bc3c50e690f2e01b8035076a5d82130c7bf04c10c661e589350632236424b83b70aca17c617b90ea892f0f2c49a831911b2195c0198037257a225c3df8265046208d42f8856487970c6446c8037007200d41dc83a3112a208c3ea831b0d86145218cc909006600dc01c83190aca4d4c4d784750caa125ca3791a713ee225cbc7942912690c6648482d1006e00d49ab83cb258e24d417483f906e20c643ea889525264d4c4d74909806624244d786552236469c44b92929213242450993fb112a208c96c49098cca0b844848a1f0e8e19fc433894b0d5e27244f085dd08f248c450c8837107a5912484ca191092228488282e112125e642b280f907864e344b383011269252619f93aa9287035c3e5481b8622505a265c6fb087a19cc2c084790a02206c26540138026283a2cdc0130b3525060099004927b004c98b416f802605ba49bc01322610f3e00983ce875f004c1d742dd80260b72496c0132f6124ae0099610924f004cbda4921802651da48ec01328e90bfe00982fe9233004c8df491780265d12489c0132cbd243e009910c9217004cb0d45678026159a482c0132381240600995ec91fb004ca4348fb802643da47ac013246d0596009816491df004c97b48eb802644f22b1c0130ac5239e009942c8a0f004c28342d780260b5a471c01320d1237e00992a891ab004c92e48d180264382466c01321bd231e00992349183004c8d8489f8026227a017c013005d020600980808e6b07bc39a48bd8416085c7f648bb9ce2096c7e748b7a3ce0f141e18b7087cf) (ReplayFast.packedGroup 6 0x21f6392888f23ee439c43e4d4b987e20fa6a4c64f02dd34e62bc8594890312040624d35898a13047494d3381961f2a697c64923fd1d0638187409a571924ac985da9a4b449c5884d2388aa17e2690d1ad090a031268fc40708a610fa17dc80d087d042617d81089a2b01b4927816298a7164c8184a0b81ea314a4d9c0f529850bfe17f836887df04e41f74307941626ca07fc0ff060d340e32491b685870114161420984124f6a5e3c217178d16e611485b8915b0824ad9421d843a22b2256c58d09590596331816492571c1c49549278e8e249a489c71d122533fe0d4920f020600ba67dc04b008a3b2267cd4d519e11c9eb9b872699e71c0cb5e4cf1834214a40d34cef899240aa54fc33d187909fe54f827e8a4f149c29681a899d3000ca614ce790de1e24671c79b216125a6045896886770cf419d8f2499c3032c06b8eae99bf22dc66f8be1077e2ea266fc8b7162533461c38c7e97ef2fdc6684cdd81f22e3266dc6270c5e0aca66cc13d026a3cb20f3c22503cd334e7818efd061e3bb2323c6470c9a05ba0f3c4cb03cd3346a798bfa998b33148534cc388a2488a621c471230530de0778f18948b29146218c368017330c0054ccf842608347da4cbb9976402a251c4a30315332e09c813d1dfd33162648ece896711b42594cc39e7e404c19f905283bf077c3214cbd819603447214cbb867e3cea65ccf7b1e3e0cfc7b64847826a04f4797478d908e1e32005d0312026414c79f8ed1019a04dc0054cb7841a3fea658c3b70ac932ae10b9222994f0f6c20045bb8c5a16ea650c1371855327604980b88a1f18bc2874c998ac215c2648cc8902fe2b9a646d41d272604ba645c4690975322631486390961132e265832c94c3522c0b68a608997132c1944c578dc21b7c62b4c8591f60cb263fc0fb2f8930ae19f800a915b06dc4564c07a1e612d213fcc0718563edc10a901c84e718a431d827e84d709ac139864298fb0f6c0d24c7b8c5218ec13e4c758c5a4cf2639c6272e792fde2f585e517ed118e231844c98e3321c69484c31a4509d613a956698db0ed453b4c65806a04e49114c639f3e3a542648f92870704f41c14bd1a93e4fa45e842b7869e1b9431d82b6980f30ac6034a2b8d12169c3028a2a98c3001413b8c631afa36344f08d40856f0adc8e64c5d867a0d147f84c59867a1f2a62bc1091181315638289e2908f035c4234a3581b228d23c6c78d108d314e3d994c2987b04d48a781ac8f1b036c3c64c2b8432084410b8a9f1f8d301e54f8bc697a316ac3724a9f840e528454f4bc78426086c7de4b858072488a5afc051043e02025a9c51925e52d2e2c990349387270c8674a87950e14fa5a0c74907f91e3e3c794d481ab035406c8e5493bf03644ef49f7809a27da00dc01b01712bc657890c508ae42a2578c45d08aa42da3b7c7830ede1364ab44a7194e22bc406a80cf1c792bc672980c91d2929c606880d9019638fa4f3d02f06f240a24f1d36f29a9277e0658ed0908f4ef47478eaa90171924405478d819a3a5222fc05308be020236dc6db07c506fe0df914706611df61cb89ce8db71dfc3ce80d7216118ae09c95368b8705041ab812e851304d4144425b84b6277a1bcc04b108d07c6081812e82c71e7485a4133801a07c2088c71d02c6044409985c30b260de47048cbd02fe05ec23181470ae2151c63a8cff09121464295806d19c21db407a878d2985170e0998163198a389423194ca826704440b181330b86533471245c38b2653347044133822204cc6d485931b4504ce08881330b86164c085871d0e361b746de832d06220fea2e1c1330a8a3892099c1110272058c0998e1101b238942958ce701da372c1889542826714642c98e090a56338451183111b7904460b18af10e3a1c6c36e8d2b1a6a34bc69981330222035406d8c5d1a2205f40bf83f719de329c68d832d1a2a1f4c188877d0f120fec28c852b10de333a1fdc9e713c504ce23181310266170c66741338266532c65341119a6a0444667852b24b504461fd84631a5618ac088845d2b8234e2088c0470db6329c0bf817b0a8e31746778519281a03d408846db808e00d43a786338f12151c28c886e8c570fec0a481471a2a329c38d86330c561d2436d86b114e2288c9d589490a320cd48a68d0c94e30c4468d46db87ea347c5388d1a87f7118c38d854f0292345410b821b1a220fec69c463d828615321bcc5931c19058e5a086d10db61c7438d8163137a150c0a1863d0a9d058e31e8b4115e21c6c69a8e111c02036402584551c62058c1fb8da9027a0fec71b821b244600d40198cc502fe31f20b1ce111b16058c96b8da882c7380422a804b01b21c7410b813d0ae212240b18cc502f605fc681837918f9058e09e821701b2058a31ecb410c662bc438d862b08e218f435887488c7b2d04238846908a22bc438d83f70e920b645a58b530b2618f46d14b539a561304692463d8e3a18f43158593027a37ec6f68e151c1a012c01c821b0ae2488c25a80cb29aa32725a5cd351c2238046fa8e371b520364025803916d92d0636d86d10a72496c7124b0d8c7a18ac25a857094e30c445384b0b8aee2f32581c3c107862b1a578ce1b1a7a164c71c4ab7956e2bc458181991f2e130c74c4b03827e525257ec5190a892bc655b84c1292e06642628e9295cf18a431c84b486c3)) (q (ReplayFast.packedGroup 6 0x7c40d34d8380422dd2670d363166133760a0941e8fe30f0c6c144d18dda2e2215dc4f90fe106ae21e859f0a02489426881ab107202ec118885919c20aea616ccdd18591fc617687f09b3f105c9914d9d981200845bf4d89a5de2e926c2c6ed2de9360e1e08acc9b032fac07c8b7492430bbc9af41ab88f2463c49f417582ea06ac490403f8c9600fa6a4c67d0e1217fcad684612aed33860f489fe8e474a3c391865702dd202e2f2880a9437177450d44b18c5a12c2668c3cd26b5328637f82ef10ed30ae1e681a092b71a0416995fe881f256c883840e97734d6c8f28390819b0334650462d8c5a18d43564b4393e20bfa0dfc221037e0e4259bc035265a1f4a573ccbd01923a6a2b5c005082e2b9a2b1c5630ad528be01a80331c8d01d603e80749387270c7d343c981a6085c1e446038c06180404041b9837228ba45ec211042e22f4a468fc28eef022c3bb43c984ba1dac1e44aa18c5a18d43584a4b85ea0cb2503c4a7022212ba4fccc732b59272631786370d612616550826f004a56fa4a1c71d0abe543c32144b78d3612da135c0e304d607ea00ece1f003924060d381a307a631fa476c3872e9e2582466ca1307f121761fc86a107f91ff62758d9a80eb01d4279473384de079a386c0cb01da1b46188898e8c2f086c9fb40b5816a3dc474b8f791e3632847b545b5827a04d479540b981723f2c4e490228b330e1c8b9456781960c444d4451581b21f2a1b4c6d10dba0da225bc6a305c23612217c6ab2949007600e84b7085d142e5dc89f88a1352dc0d644ffab564e1a25bc01d0b2110be4de90c6881f0f0c8c2432785c2197c432827d130a08fc0f142c591da05da0e8d3cb0341040653a83b91659007600e9772817302e4733825f1f7502e612e82591cb102d605a80d701963ab205acf71019a3a5a04acbc317160084613407b826e3c6a00ec8ef003901de3768ae4803b007423f865d00ee5ab486584b1096e4c9c6cd9079016a15cc03d8161122e448c0c286e30daa142c284811529aa0254a2f890e812b105c32e842f2a92025463f81a1077a0fcc1fa832b0d62070c333867d01724df43b240b98e662294450926d241a0b1432785b4812b0f4c1c389612b5e5d2a03dc0771b3615cc00e847f0cba12c420b96ad20f24c9c25b926302c2245c89181850d9a13dc36a850b0a12042c8b98101005e545ca6a81a123ae0ef41938a070e62228c411851480ef00740b095fb2246571c0c281870dc6142c2848573015e00bc03b81151b2e0e340e8832a80ef139c89191db0daa11fc269810123ae0514354807708061a6c2e9907f22562d0c931407789a61a5c2e9912b1686498c83c401d82c2061c0c2871d219601ec9e58077003a0fcc0d08cd122e501de34c8566803b05840c3807b279602546cd81850f1a4c4c1fc83bd07a6067403b80b928820072162d0e502dd007682a90151da63d04819801d185507f632b8d4881730caca1f86e3126e15aa04bc643012e13fa03bcd9b0ae641e438e9263017218b423986350d6207ec2ee807700ea045c01481fd0c2e292c42e87fd081e232c375972302dd02e62b581010daa142403e8075088e02e40128599140e1cc4450920d1b46292c2b2407b812a05840c381850cbe0b84059807b028a0b144a188cc858b18d49f995ad058a18045ad407b82c2061c05682e10cbe02546cd81850ae641e498983f9077a0f4c0ce890100f64fcca20870d274a415480a833f1e811c3631a95ad0bba4fcc0e1870d081e232c3758731114a2284936920d0b664a4c59b470d8bba070c38e870d0ffa4f9c915865103aa367a03dc65f0ad62334080850b0a12199c33e919700f600bc10181c303aa367c3998d9d1b060ed46c04901830e02b49888729120200bc284856a8acf0b946c4409582c2061c38e80950ace1a7c8654b43940e44422b3c187295e11bc6c681850cbe0b842b386af2fba250e8cb83210201159e0c382e10cbe52bc03f8d8d030a1a5c466890122e60e4419a8f5f1f463d044a19032812b05840c380e50e3a159c05c951d0d3e0254a3e84028acf51fc0c394af08de118403f8a191b1a061432f82e108061a5c46693f31202045c8b980290ace527c0cf86c72626174c0ff8f5f20aa3e8c7a0901519c22422480d3111201292e8e991d91496195c53546a98d4a1aa42014b3987160e2404047fd8aca0ed459c8b5d0ffa2d0a6cfc8a5114249b49069293166e367c2d9485d8b3a4c5432788970cee21726d1d29314970ed41db8a4a960f2c245648ad901f22c1a6d0c6ed28561c4a6cfcd9f076a15942f08bb49b3f2cf42f08b38966f2cdc1da8bae9b3b2d245ac8825167d33669069712803b336400e8f1c9b373e8c86385932171365e27484e70101363603e93d68d3f1a5c34f4d8b837208949bb4d898d4207ea34fc69f1b0b03940fd4d698d2e35a26c1cbe116ca440c5894d81976e2cc45708b730aca07bc26b83751fd935fe2c9909e9afb18b431a86b281d313a40744d758e0e1662500caed14022eda6b8c661291135b61e681a48c3715e427d861a9ad719fcaff4d698d3e190a6b3cf3b1e92171c79344998cae12626b2c47108da1ac224cc2350931358e23695989ab711c423686b4896711a425948a9800a116c2298e028feb1fd44544d5189f649426a7d0b3284e4062060c68101824e226a6d17b2d69) (q (ReplayFast.packedGroup 6 0x159446d936913f502862d385a50c5218ec0bf827d0b560c0c0bd86392a6211944c4813b01560284637413b8b5616941818d530422361a055cd911bfa001401c875d249e370463b9459015504a631d862904f2001420b85a505a9004e09d8b36800f001c09486290c62004c3588d651c3232b2094c129000e004c15981e3000e04a415981492116074413fccfd0301074631d862904f2001c09487490e76585c0be8c8103a104a62018013000e04a40f1cd2918f602b40be961718ad04a6314863b04f2259431486310d5e0ffc09487e708da5002094c3db02ee1b8419885a50b4e2a8c49c834b1c75004e0038471268e304a003c0130c5218c40038e2b02520acc3588c2906a6001420b86cb0dc20cb413f8181094e078c9e58ded1a5a015462541e39c5604a415981810c5218c400386b10dc20cb42d285ab2316078c03f8e188567384c3a441298026001c6bc8e2b03020fcc0948c29094e0d4c4c484eb056634a4a558251015a0c24a7494d304163464652893319d90ace344863b0c5209e49e5923317b6082c6878ced1a3a1ddc643420b9af2001401c8d42825338ac00386310c761b8431486b10e9204a41988d2923f22d52094ce2b0c5218c400386b10e9229cc6c8818107e635e400280390c762d54640941129a60acca6a94d7244634b2003cd791c561b841668cfd02520cb4a5e8ca91a5a001c6e08d5304b2361a094c5a51c560fcc6bc86e10b5604a41848331060609446e08cbf0f0a3782094c1810b4e16943028e2b07e654c42328989045e1a24166863b0c5252f41c8827904164f2c2e581291901082e5398d911af2001401c86d30c621b7c36c86cb056e082c6f08c9f1be2488c68747858f0a043c67647bb8b4e169430287bb0c6218a435486b2946753641fb82728417082c6498d4092771ab46d649338f0a3472208c56b000a105c2d285a724f610446e78bf717f1166e31c863b0143166c0cd80a0923f325c63842099152332466a8d1304123422208c0051a8e16bc6e7432faa0a014c028804f0dc216942d387d7065e32a448f8933127610445198dab1b9e25cc6634d0ba4463326664821b041e3572664cdab041a35ca656c01303013206057817d18ad2786a6c817f04e709cc4b2c0050b4a374c71d8c8113c2356249ccdd319920c546ac49318b4a169c49889651271312e00280391895317e12c825d18bd325e02a8cd50f5d312e9118b85827204f4656427b8c7618a413d8005082e169462547af970a0012284c0550a110a9664b82a5188914266808d53010e097c284410f80aa342a003cd91000a00e402a8cbf1a02354c077810f0f061dfc3d7800704263692003c0070eb9342e65f89a91a010b5668492e705aa05ba216c0fb0da61b7c0278c7f11be30a42164c6984e600142d28d0a84b700142d28c691a8e096c6e74e2f80d601942764dfd80aa343c0698c5a9a8701549114cfd993205f42b540ab800a538c0558cfc9a53001420b86290b56089c9bb4a7380aa34a406d8d0e86a737f400242b786a60ada13ac27514e608446a14c6f98de34b2620cc411a59325e0258045192d364600284591c0d35e6a758d2c9a7f38bc70585931a61342e6848d1918b6278469b48ed8c6218a49e1427594e635e2105c211041634fa04bc275012d0d962a2801c83af23b41c3865b001e23b44b0958106ca1c240eb4ccd81025f441004c4ba79236440b747bb8c6218a471c86ae8413342c6668057000a00e4a60875f0f76312c1044cd599aa344c09b8ccc99ab04d409e8cd49c734ce43594e37809201147534e3585c6365a718c137027a3c7a510c00f0dae0bd4a0f462f8a6a31fa14fc2e50c6e18bc46386030d5a119cb9c41ff9b2e37ea0dec63f043e4ffc14f81bd144207fa711c4611c310e4603e807f0721386e25384ea9c33129ca574e158d6a50143594e138e760fe26fec4531bf910ae016842a80f716d403d8f789c2309dcaa7827c82e305c45304e0d972a2f32704c3d3072137d63798df485ff1c2c17f4dada75e36b43454ae7997a2b9c72a4e03952e0afc57f429b8cf20a6a700d329138537ee31792829bf315dc61d4df7a84a46b46be97812fb932de10d8cb698bb1744869433b98ba0cec7964ce98dda1be4674453f8dc614fa6fac6ef174537ce38580889a231a247c592271a22343c6b44df1851a4b1269ad347299a4604aa84ce98dea2e82216c42d0a711d86023879b0f3e1e246748760998b34d46624b1b96362d3a69ac4c1098a3b22631cd3518c537be070914a9bdb012c0228ec69bcf11647c643ef87de379a6f5c5cf090212d403c92a48fe32dbc3f88ba69bd3292452a8021148d120624084b49bcf3de409d813d1dcd379610782191fc9377681a821921992b3602480451d4108a656e802115990066332801883bf5124114866103bd376e0a485469bb3135c5be4b298d0208f41698a068a0b1bec2824b1d8aca008458e4b1b9652008458d4dd7846a592a5c7c021171d372eb22946311021854b944205840a4a2a235c5dd086a11ac2b24dc98436546a6ddc47909e11fd61e187f52ac136de15f8d2a9b6714042ba93749b5f17842b24175879a05d2503c665140e09f2268c6f709a136a637d86f1189906ae2c086730355134637c84d087330b7c1cc4b81970200846084b95987600845ca4da3950203e452d41f18352) (ReplayFast.packedGroup 6 0x35a204bc005012d0d4e002869e86a30014646434f800a2a6a0fdc00503f50d2e002849e84e30014138432f800a0d42192c0050fdd0c0e002882885ff0014b7642fb800a454216ac0052be50b4e00292aa859b0014a8f42c7800a0c9215bc00528f90ace0029490854b0014257429d800a45a2144c0050c8509fe00286e484fb195c32a8a8284f746a424a4211842205da139c7c9160909a6203843e84b759945d142578d0250ba124c027005a120c44f4171a91605c210acb7b01f22eca108cc39172203e45e4420ba3465902104c4d9176d0806376871283cb0e1c52541e393e20bfa0e8c57318c506e61da824882cb19e43fa413b8ac615a202bc71d00ad030616980c08253035c14441258dda37d207fc34f01fd048613481b8821f011455c40f399fe069a03fc217058d015e2b7816480ab1604516401b8cae095a003c21312f900160038d31003601fc002851915b5001607980531152013c02b80510086001c002803919ca35bc6ff8e33026a083c20385c705f61d3a00dc0071a62015403f8005082e151499493470a323e3c0878081079e11b46ff8e0b1a7e012c203961719ca04d426b8c89000a001c719845b1a62015420b86310b4a18a42d5801b0d6204949bb95b5024209444768c7929b232cc6649116824b001422d80070072105c4278d55084208549724121800e1694ada818a821f00140038f8f1c66116c01c85a70b5604c40a38149028633046d38ce501da086c4c88335067e08046b7407f800e387a00dc5a70b4a2fdc5fc829d17fd001e003806700d6153c003806b00fe38ac2178007009e31bc07980531152015c028804300d2001401c863b0b4a18a42d594d3003605fc13e81e1244631a200dc0071c5601fc00d8747015f019403584f2803738ac00380af00fe013c63781210e92006c2b085908037001c02880f329a6014c454804f00ae019c032804300d201ac0028039082e18e431d8181094e488c00d82511a2101fe00380f300d218c42d286290b5638ac03f86b1021e05fc0bd82e107ee0784094410f8c5218c400380f300fe1ac4715804f18de02bc02988a900ae01440218005007233f40c0885b0ec61e0c1fb832e80ff001c71580f300a622a40288043009a013c03f810f07ee332448f410f809e31bc07980531152015c0288043000a00e42d294d3244628aa057c0f300a6013c36986df0b4a169c40c8adb0fbe27544e389cd0bc2389a03fc0f30b4a169c5028a17053a389a003c0070da601fc0578631024a0b2c0878e2a824b01fc0bf81d0821f1aac08740af815e01fc00380050072105c36986df0c761b842d286290b5616a43658dfd02f609f489081d10596078c09294d926ee07948ad8c41040e044c2b8802f0912020c61488a9188a1d74927813a824b18ec314827d0b4a318412d8c5f024a05ba0f1c0af03a20b343dd41d18dc21b2c36f80070da601fc0bd91210ad615c2092c00527a6389a057c17f00ff32b400386d30dbe1b84365817d224201fc003817d0dc21b2c36f86d3224215c464080af29a223040958544821f4cc43a4407f894e15c2003c007021e26fc61488a9054a04940e882cb02fe05ec620807f0d56078c1b3825105a213ac659859b0912332402b91170f5e316a0f1c007021e04940e8817f137e31a402a86e106560b2c6208c2911520a94002803922e64bd4108407f937e0ff413993cf0e5201fa0e8c125000e043c4df8c2911520a9492387d703a21aac654868b1a6e36ac6ab80550426312a0e8c125000e043c4df85ab0b4e0ff44298cc90fae30a445482a5033a0822092c007021e26fc1fb89e1000e0fdc08780ab137e30a445482a5195a26fc2d285ab276207441b5927f041634ea087c93d000e001420b81e3021e05fc0bd8c91024a4f3c1b3872905c215c446f819f0b1a2d02092c005082e001c49e81e3021e05ec0bf81250eb200e46348055025252e42a282a50a524bd466a8211954e342a094cc691b8231042848c76821f049413f87d7248e32a409483f5000a105c3ac817d021e52e415282110d160b646598bdb2c2e082213ac0232c4d082602b8c4b041108466e78d371b56355c6638d0500aa2e141098b36821f1f5c6548005082e16946808dc11bc20e5c08792e71655078e003812503c605fc51941e387ee18c431486ad0b4a16ac0e893b11959074671d8005082e1b842d285a727920cc449c94de825318c4314893a824b16942d3936729da38aa055c0e708da23d2050c149128101fe0cf88de800f001c00284170c6218e431d86290b5605fc0bd827d01420b2c2a294cb192201fc2388d650ae24ddcb81874904f50286003817f1bfa18ec314827d02f624f400280390b4a16ac2d480a1015630a41a981251882100c1598689025207940f0915b022601fc1038c45005e237c3ae80832b32493c244813b815231da094c63b0c5209f40028039082e1694630827504b6317c0b7922700964652092c00702fe24f40bd80a1015637f42d294d90252318464d8c2913120d4c0bd817f0f5e31bc2cc842c8157001420b86310c52324435880ab056638aa055c6290c621ac4a6c84111c561d2439d8d011c0e1df46f040a18b4a169c30280a126721aa2050c63b0c5205fc13e85ab0b4a0c0c2d386050bba05ec31886e10d660284620832b04ea02ac02483f90e8e0ef409288791262)))) (q (q (ReplayFast.packedGroup 6 0xc43a4409f90464eb2018c64d04a20d1c59782b3169e02944a283550d0e0bfc1f296c32c464784239809f29161b3c36b8031029a15cc59e84dd0816155ca4488390cda2d5c426803f0d1a177c5ae4355868e2cbc1598b4f157a0f9c5a3857514810d1e1598b4f068e2d942bb874702ee192457c4347868e0edc52a82b3169e19dc1b08abd078616141aa436185662d3c9a991ea86ab0acc5d88b4e868f0d541598b4f0e8e05dc3248347157a4cbc29e8b46868f0acc5a785db112e19241a3435585662d3c43e8b64868f08dc98042b3928a058415996dd0ade50941b2431d957a48bc52a42b3856605dc3a4920b057754d45a342b3967a25143a38b6504ce2cbc1e689192f0e2d1a133c65502c25e1c5a391ad2526232444b8a55234e0b84c018c7483db0c541f1415581f604bcad8848e81ff019c035854f1db1004681b8f7500223ac407f90310b2640ec083c19f07fd03fe07f8f2900223ac43e28941028e052477b901f01da041c81380170f161dfca7d9024820f3bdc0088eb11eea064c0cf8f53207640e408389550912129c68a8e68820f03fc794902b0a36288c188902481ff40dc0088eb11eea066c81d87c50286250462940119eea00447a983ff031e3ca40cb903b206e032c81c817b1dee03b42c9903108da03fc0a4863281ff40947ba80cb0da2407a05dc7b310dd00467ba80111e5204d40a680bb034603fc065810707b606b42c8879b0aa21e544b4410780223ca47ba813501961464505401181fe00447ba8d9301f6041c09e9037203e0d842478354820f03fc0ce903b002203ec6c99173001e041c18e8355056633ba083c011207205fc7349173061203fc0ce903b01f604fc1de8f751b26363c80f95d10f061e742648335249e40ac09794e50a6214dc203850c81ff004407f814d0176364c81381a703420a547f4840104ce03ec2e1852f058d00467ba80cb1dee18ac7ba8ef7019642c477b8f7502720534b3380111e5203bc04580bb0f361e540aa8551020e0ef40d381ed149e40c4a97903683db14cc2c8863b08c640da083c08b1dee03bc3cd879502aa11e407f8153046e1e74927867b00223ca47ba8d8f204e067481d8593099240c481590391c4639a403694e50cb21894a2140119dee03bc7ba8139006a053407f808b0196011405d8d8f023206841de81070f361e743d087890f2a1dfc4d987d702a619ec37f82bb05de004411b87d3068d041e77b8f75019642c2008c51903d607b43b1801108a210dc2028447205503fe7ba87c101fe3ca409a87710f36508a07fc7e71eea1f040a68d930fde1f7c3fa901f01fe40dc07d8717020e0d8413f47f58ee21e6cae88f748fbf1fbc3f38f750f821dc43cd814d019602ec0d387df04ce03ec0a68d9301fe170c29783df04fd1fbe7ba87c10ee21e6c06587ee8fd30cfc3eb47e79eea032c3e08fe90fd23efc3ba87f50ee21e6c3d687e706124ecc286817f20711fd63b8879b0fde3dd23f4cf750f821dc43cd80cb0fd21fbe8588ef68fd33dd43e087710f36032c3f383212ba2407a3f3cf7522e6267c79447dfa03e04f40d647d7826a4efa3e4c7e906120df23e2d347206d123e29182c6891755a458880850916123c8bb80a68ed31da40544633a16218cc3cd47bbab62148c13f47afa0ae0c4478947858b26413a39fc6870e7d0aee04580ed0f361e743b887890f2a1dfca84886f02a6181c37f82ba821f0214019810e8f070214068916b128e1e743cf867b249e1f94ab480a706fa11d41198659041a1f123bec28d128d1de6754833f1d151dde11481768c87087c32145e78872179c9db4759934e0ee41da8a6e8e770ee49c046e5809e4a7a370c4791aa11b7e32596408db311e4369c6571bae223cb8946cb8bfa49d4a46956c8cc71524168823d0cc60dc413c81c323411abe06580d9099d19a6334880a8d17140c49b91ac843b1b2c5d5868b17da087459983b50f462faa345c3db0da6087459986cb17560ed4a148897109a1abcb8584eb17d2340c2a2868b15c608dc9808be30b1a4f12345c5dd2e162fa49fa868b17d51b4e324865717d229ec3a397428d970874599815f079a43ac8fe90ed075a480c36b8b7514f618dc571865707721a7c5f684ad0e8a2f8c2b98a408d3f0f1437c96fe843b1a7c5f696bb17560874357cd8317d508761ed970b0e0a1d445f4974b043a5b24b6a8be28d3f1cac34f8ae30be22eac6c0922f179e0f4c1c38a7b2e661d2234fc72b26ae2eac6c08bcf070e2eec3a4468b8bca2f9a330c6ed2ea64e7a28ac83b0eae20c42aa85970b2a145490e462f8aea140499f93ab0a250d8e324881284cf0d8c3174133867a04dc13382950fc21e243d3813311390dfe09b922106fd190ea2089768c770ea40ce93088c731de458846318cda218a314c3b70ec9172e330969e8a0b464428245ab8caa193c5f745a9acc606922d3c6570caa29f22d2c17b1201166e0af8d6d079a44e466896a48b3331fc19644af895e2c4a2b5c71f02be43ac1e6913924060ff41ff86d70dc60c1451482c7030115a65638a9915fd158e3378db68ac319ac5d845099b4629aa25bcb1700422cf2257cae100422b4204cc0992b41127e6168bc4800b001451041df800a077a232c005165110be0028cdc885b0014503426b800a09aa208c0051285101e0028ab486d7001425b4367800a) (ReplayFast.packedGroup 6 0x5d0cbc988f908f2140445c814d0ab620ec44c971283ef455c00f804d01fe014c067829509c60dbc26797430a6e246c8e388b8819f4254261908c8087217c018400b816a002c029804d0ae6291200fc04d01fe014c028900b0986404a005c00b077a02d40338053003e01a403583db07ae133c1e982cf0086197c1708d750d6a37ec13c84030c1607747044043809a02d40298a450b22019c035854d219615bc29f400b816a0ef48fa88a51146228441e800b04b20e0c376920d24da02d41de848b25ba483433b804d01fe014c028804f15e2175c18c89fd0b3a4a3c3278967008642a479f9013098e0cfc877896b05222434afc83dd0565010e02680ff00a60144021804f019e130c25f8f3b201632ec8778137052207da245c859016a013407f805300a2010c027806900d617142f392bb0c16359c09b84971162139428690a9019e12fc548875f0eda1dd43d8848b0a7a1c8a245c0b5009a03fc02990a9019e014480586b50b3e007c12888ad111a4ec42458e788a7b014c028801f00d207f40f0816f2c9e0954446450d8986171c80944e588724eda24bc5e10b9210e626190c48707002c1de91f51142483498a8a0884b30ef48fa88a1241a22949368677009a03fc029805103560e0c504928f087228742eb867d0bba58041f885b311ca0964008443980d201ac2e2860b09c90e0e29e8da0801702d4a25800b143a133c1e9856501f225aa005c65b077a47d44528859016a013407f805300160e0c0d59217122a0fc41e986b526e625d21c1c0b50706485c48a4383877a47d4452885925760dc445a86f500a602d402680ff0086013c05e92e9108e488c1c184390ce9002e1de91f5114a216405a85e70016151c28680b5009a03fc05e92bb077a014c02784970bba1cd49db929709863cfc61e92e8892f02d402680ff017a0dc433b83bd00a60144021804f1ace04dc9749223035a22ac3b087a9099e006c24b89528a8f19dc02680ff00a636840d5853d8bba1392286c3bd0cb619dc05a92171172006c26788f8891f544c9ef87ce80170ef48fa88a3107a02d400585dd109506ae82984c32099002e05a86f5009a03fc028804f0e264edc1b884c305c2002a02ac43d0df6015205ac48f016a06ac0bb850d0b1a27b4324873c8a1b06ac3a4436f82c25e4a0d5c0b5009a013c3a38a390cee06ac4f6836f136a102c4cd816b1855102e464826686df28e499388e5081605844ba9793143e0f344cd41aba38a472443e864f0cae26d450488e52f320b84b2897b713360ed401840b5891e010c05a8749155216342c7836f116627a40d589d086df4fec44c87570f4a58bc4e642b39962237205ac48f016a138c3a3857300ce014c026804f00d606840a6816102be1644159836f0a9e0902159c053003e35d409282b300a6014402689a3123625eca2883bf1d463ffc2619000863b261c4ae957b12050ace87d9365063a261c159895c89c701440269740863b246c8d98902816b1d1c2478573077a0f341e9819707ae02d40c3831d016e138c37687311142483428680f92526255a286d29312fd0c7616786ed0e622284906831d21ca230a18ec0f92e2622fa167c9a3123625ec47482ef0cae0c7205ac48f07ae0f4c1e683f307ea0ef43a3857300a6007c58780b50ade16446ba81250a1a17744e491f909c64de4a38865711a502d6026878d0d12123c2b98051009e02d42da81ad0f3e1e8429f87d100a6014402186ed26f22aec29e86570caa1c542ee8de5059e22bc54889e68a7f4bc44dc453d8e22518455d86551371102e0b0840a8a6f27d44c383c3120514c6029804f0dae14fa286c66109c7268c010897a899f0f340af9792891f123c1ed920e891f019c035848f099e15fc2bd89dc899f01ac033854700a60134abc448f8a9e1b92223c6771b75102e1e99792880b137480944018caa4a8c39043e58cda46ea1f1c57724490f666628c4e86e7061cbeb818a86c317f4b1d4355a08a40fc2c98f76868f164c7b8431d876e5ee217fcacf0cd22b2a17dc00f11f609fa15dc67f05f50a4e336847509b2133a133c6550cee15fc9498897111e469c40e90e722364a748fa872d06e60a4c35c9746835711e491891f7107e20dc41e882d0b02140437888332c8a147c2cb871501b2136c09a973e814b0edc5234031814a2cbc018826702ee0bfc55e83d7231a295426e83b7035613ac83b41ab83562d3c0b0942505750bfe133817705fe4fec44b8177167a138c33780a5165e08dc01884eb1c2e5a0a17fc26703562d3c4a282ff14aa0066993971508ce02dc9fc94a5084a006217fc1ab169e0294597922f2dba2d92133c1ab169e02945978031128a252c5b2816104ce2cf416e891706390ace17786f9081d06ae1aa8b47068e2cf432a82b316ca00c417f83db157a0ea434381ab16b90d561598b6500620bfc9398abc868f0acc5b282ff157a00c41ec83a916ba49cc5a3868726a647a40d542ff85662d940188ff907b62d1c1d48b5d05fe221c59042ff85662d940188ff9168e5c2c1b181768567029459782b3157a0f0c33c8e0e8567472459e9353238e2952052c0a5243e2af2052c031128a02945a783af02d65c8448e8b3d27462c842b9865516ca1be41e29378814b00c43a9979d16c900c60188a55068e44745974031806205dc1598b4f0e8e471c5b240318d12)) (q (ReplayFast.packedGroup 6 0x168c2cf805d1a2e04e409e8135195e365466b8131066a0d5c8b98d6127c2082a098cd17026a335c09c8caf027a36546df813118a20552105c5a30b3a0c2419081cd1a8905c6325820b252505b60b681708a8f043428945418b3a481448394370e1e1d9a29fc4790c6114ee28181690015074e2bd92f0823b047429f8ad2823b14ec08e800f03a64a4c56e89ad113114fe56f85410a8a14f429d811d001e2b54378854715ba5c2c3a3831d1582432c51f856f21ca2b5c44a8db3259a20b419c96ae8a7b2b8456f854115aa1bc429d91110a9a2b742a08ad50d6e14fc56b453b8a8215ec56a411d8a762b84558854115aa2b7c378853d15b2193c98a9461112a17ac41e8add0312047229ecadf0a7a2b5c29d8ae11562150456a855b112a226441e875703122b04b8587a515b9156e94983a327f62b4c51f836f15b914f629d8ae11562150456a8adf0de215d40a88ac10a2a5c2c44c93fb15b914ee2a08ad50a761adc56b453b95be2ac42a08ad50a9a2b742ad85650a7a2b040c4853b10fd156e2a68add0a822b542be853f245515362a0844915a914f62a08ad50afa2b7c29e975d1145151e3248adf0a822b5437893fb28c222542f58823107a172c56c41d395be150456a9293104a22540e98ad88a832b7c2a08add0c921c8444790e70a8e2124570454795be150456e962f0dcd15062a0854715ad15062a0885115c1151e2ac929321ca2b4c51f857709f64adc8f88841106e165441184d30a2202dc20b850f17b1150656f86ed0a8251c456b45418a7a14fe450920d25262b4c98a90e515b228fc1b7c2e106dd14f64248ade8a77439c8d5411dae162b02058c0b1023914de363957e890f08fc24345318dda2df2286c027004602b408e4507ad6a53d41f244fd8f5e41ea032c0651ef113ce26b8ae489e3107c93691a72742445424944e581b2263a14ec29d022d08ee0b0823a88871d1c22144e3820600ba267c1430741131e33c91ee85f71674327882e8017002c17d401980160062061c00b018512fe005868a8493002c1244171801605c2055c00b01550a7e005829e83ff002c0ff4497801638d21b2c00b06c9122e0058ccc8873002c301413b801604ea00ec00b0039109e0058d96884b002c59c440f8016581a1eec00b19090ebe0058a60874f002c64a43a1801621821cac00b084d0e0e0058b5a86f3002c1d742dd80160b721b7c00b08490d1e005892c863b002c49342d780165f0216ac00b0ca10b3e00589188573002c48942b38016243a158c00b12090a4600588fc84b3002c47a40578016015a0fbc00b11dd06ae00588ea823b002c47340ff8016141a067c00b05ad02fe00588d4816b002c46840af8016231a046c00b113d0206005915e805f002c017406b80160202034cb4b205901963c2905680a713f484c4051a12235fc7c3404f9ee60d1c7b7404d8cfe0a2200fc3790f41002e00f804f009a1bdc005947113d9002e00584d3003e15f403b404d809a007c00584d313aa270427d86ed0af2352c2ca404f809a007c00584d3189215cc027807713a9013e6248573003e002c26986f706de0ef48958730809b014c027804d161e14ea026c00b00ca01ac279804d02c2007c33b804d016a05342b9872b032e138c0af80690a6e11e402883c309e22452028c051161e23e429883c50a82254a034c01f23ea22848e1910500d246cc4c3406989c6007c1d08069074e46141188bd9117101a602882e90d7a1504422831c809b013402781a10b16133c1e9800b077a15cc00f84d323ea229c3ab80691a7227b2034c3bd0ae6007c8fa88a1238601a4945898680d3470c2b9801f01f24a2c4ae4067a2561cb200fc0af011a007c00584d300ce01940298051009e01ac50a84f309da175c512908b0a765b1c034856f13e902be046801f0016019403580af144a13cc02980510d4a175a057c08d147215cc00f800b09a602bc34b86a50b0628442ca8841241a4adc94990e50e4a27d44dc88e905aa4d8c4d183b5129902be0468749003d023600f8747011901a602989dd15b65b8a00fc06900ca002c03584ed09e6007c2b78aa900ce153c43380bf015e002a05fc05313ca21c44e0401f8016007c032806b10ce13ca05ace2f001501a6034800b13ea02be26996c6811b02bc00540698016019403584ed0ade5df400fcadb2195002e034800b011a28c433b801e811b19b400fc0b503ee007c03482590ae6013407f8053099e4ba44ef8135035a1e6c3b887890522033c1e983d7023a0cfc0d583f100220a2c8f980bf123623e4046887a823b04d40d6879b0f121f2c61e811d12f6254c47986f701ee103a148c345057254aa12cc053009a2912034c0b5001601a4029804d01fe0f6c0674069899e2aa4029804d00d201ac12c82910c1a0ac4488890d0bca03fc21c90b68563013407f8295003d0a461de8aa92eea0a4212cc069155201ac1de873f0c1a1c0c0298259132e15944cd89830bca4ab212cc3bd009a014415887cd0d0e1c6c4368289047a1cfc38182bd10e62aa412c8291943a27541b7805513d9096614882b30ce60962159c59f072a0edc47093c1119d0a464b5801f068a07da12cc3bd1016238436c836f13d107de02680ff00a6013c12c400b801602d40fb4259977a3cea0fbc01f009a03fc02980cf052a29142b981f709c623fc1b784cf1206) (q (ReplayFast.packedGroup 6 0x2bc17183a105ca0f3c16c85452fa233c40ac81792c72057c25983090b9a190c1ec961700fe04cc6ec812500e2135c500947116ed083e171814707420b941e780af08e211442a297d11dbe585c1568cfb05b245046a7901921aa3eac7a38319041e277c88f42ad828e2f3c1e9963919e1013638d804c854319742404133a1223b3c828900f02663cf2029c0531f090a2e2bd8577181d0a1e9a683ba85071d2402e42698cae06e2111c895107a22642ba86f10312145210cc3b500b9081e076881a83e71c7429d4155827e05520b1c79302c507ae33f8442800b1b7400241dfac5e00c20e6c3cd1771058ea6a8dea82af01141f541318e3e0d42091c7791d6d047e16981a0814b02941dc83b514b102960528b1481c30084596407f867601fa06bc0b704ee24d44eb8467017d033637683c325de5bd2048d6cf0e9101fe801833b1e660cfc825405da0fe005e00b807f1e620244782805d15fa21ba02ed07701223c143c4879b00ba42c47c1405d81b23e0a00bc09108da005c02e8e190301017600b80910309005e00b85191f060334738817d2101005e7c1805d08da376c823807f1e62024478280ed131e267c94680170f361e24a7c8335067e51047fe40cd80fe3cc40488f0501da530c3c4879b2169024683f90810a8a3e0c03f8f3102f63d5c09a851913661e2c0bf924f1ce2021c0368799091215442b8407fa0fe050c7c1807f2106164c845907680bb034402e8e7080ff41fc0cd81911eae3e0c75f808b00fe41bc0668f05027202440ce90610efa409405584c320ed024603f906f03223d5c75f814301220674830407f828601fca4940cd83223d5c0a1807f01f6067463f819b20c20cd475f80910b8645cc1438ffd06120c8483282952a8e3f3c84285af091d02460458f83208e04f44a3877d09860a54812907706ae3ff203fc52920fd01be06b8caa80bb035c06590251d7e32d40658ebf0122035c81280d920ee031c6ea849d0952017200bc10b208e04f46ea8309251a01bc83080170f121e6c4cf916b018e036406b80cb1ce241dc8128ebf04de024c15582a1069d01be141813d00de3ff419f820d0f6e1e7c4cf80cb03263afa037c283291a0a8c128807f0021018624485b880bb0b34062404b9b7e0384037804b191e047c0308db10946358a025c5a10b46012c66b80e1195e03b40668047023e319c042874d0f161dcc3a581231b6a01bc02e886f29f22c4428c8437066a0a0c16181eb1ac251046a28207042635ec0558d94824701846d8806f2a16371208fc0611b62286403740e19b7e051c845806f80de033601a8033019a32ba037cdb91a2e104c037819501c101be0708db90096335c647811f195e03b4037808518ce05f46e2411f82f63712070ccf70262021c63381230f2e345c0258cd71b7203640308db11b7e11a430f86bf1b8a12ac0bf9541195e36d422a811f0a22038428d881f23ee44cc2a98ddb02ae365462c86208263012c66b80f5008e168c2d0874d02471e7468b804b19ae36e406c899e823f16842cf8d2280df01846d8804b19ae011c02e85a30b421d343c584c3023e2d4c6da40619b7e345c0918db908da018496b8d9480c337142d0859d02620734633806f091210842298db508b637340918db9093603440308caf0096335c076805d18a242d44c784ff0f3a0c2418982512aae35140ef8c8f0d2637ba037c0d1024636e40308caf007201bc2298db512aa323caab8162839b048c6dc846d1c3101be0258cd7008e0174655806f1af5048e22c8061195e345c2a280e18096335c2d0859f0a3217e46da85930a4a371a030c1310b4216740a380611b9a116c210908b024501be0378dd080c301841658db880c316742d0813100c2038421041239b72038624680cd98ce05fc6e2406180c211642298db91b6a033464780e1142a3742066c147035635ec238804b19ae048c1c182231b2a03346b041238b46167c0728c6702463584145863903e5048e0728c670096335c02e85d12a9a118c016851929fe317419a82831a4a048a098cd1710061e240258cd71b7e073465781470432035c06c854d026235ec6dc8d6119ee02ac3f48d948433345c3fb879d0096267c66b41cd9a2e36fc3fb879d2162345c3ff878710121ec40258cd700b2035c06880d91af6319c6dc80ab0c0e36541848dc5039a129c4c28d44840f085c10c8580826303440bc8c6680970ab46d880390b46168468b8207195e012c6e3819b0322323c67b80450196022c077874b19c5012e0258d170b2636e46df846d0c79012e1038caf1a2e0ab46d881310b42167c2ce85190256049c2ad8dc70b2636e46df8dd1293a36d4025845304d2203c40687f70842122403795c11af6373410c87b8840f04c463f82071b8e156e2948dbe840f04c463f8519027e03ec68b82ad1b6200e402e8c510b3e164c6dc8dbf1b8a11b4a4e95b10a4636d416391732b8205fc025845304d236542038c67101a081c5e380d10e9d104e2c98dc6855b36fc0a1917e84170394035420781ce050c26781ab16be081c1128dcd1ac2351401b859f0b3a082c2ad82ad102104c60988dbe839b168c2ce8313039909c613882d5082516066ca95471b99156e2958db50096017410584572ab5153606c80d71b7235ec1abc21f0741082e2d0859f0a3214ac6da8457087d04c6096854480bb) (ReplayFast.packedGroup 6 0x59e0f9821d176a14041f18837105a372c9e3816708d507ce2c7936d176607cc1b1821c83e74cbc28d811c821b03e450f8a9681a7092cb1083ad075618dc126830505fa24aa031d19704ee14840fc97af08de082a01fcbc32d922f342088063176e14f49498897112a58bc426883d0aca1c1c342803f0dbe15cc2ee92f927ea11145b981f30312023a031cbc30c9210445db929326fe225c5ea91a7109a082423a86df212612542ee8a7919c22edc9498897109a1b7c2fa943d21262254411888f0c9226744d080630d761ae428885132e8e106c086823901a5018e3248bb72526225c42682c1112a20f440e91a72c5e19bc4ce89a128c217cc2fa837b0412018c23a9093287a182424a88050832034c21f8085099910462b789a518450ec62228a508743051c1d0439f88e205240354377a62a4fec60b42bb8b1a162c00e426b8e3a162c21741eb8d321a84135413b8d321a8420840d381a6498205ac0b5049604ec1d88483090a0c1401741df941e06a20e9c57b1785053e6218b3b07f1032604280c90ed6029a070c2ed1146228443b920d029d015e04782ed076a13e428c87250a8a225444c875701c2015c1ea86ff194236cc7148e1d03a62e542b789931b39074e3a3953502ed015e1da8725112a223c8fb82ed0d8214645d081df0dd613445d4868303a607ac30a86550c9e195c9188b7d00ce015402b8b9283a70ed4392889510464c8c20b88990eae223c89991f705da0e7cbb7862300aa48c45c9971503a507ae1de87450b1a204c5c941df876a1c9444a88990eae0bb427c8db310ee2e4c70e856f03a7264c5be40e1811e0ed4392889509f21bc4025931a811f00c407081df00422c6404781d3096d023e0ef80e10062008458c847f05760ddc04797131bd215ec0f5408f811e1b340ef80e10062008458c86f1112a208c416862f0fb22c6a047c03103be00840708b19011e019c1bb865d0062077c010847f057619fc0708b192d3a20dc44a97130e4237a430a805724622c6a1bbc03101c2077c0108b192a6a2c7a0efc0e1164e077ca9a8b2c83bf077c018847f05760ddc592912f12962c6a1bbc03103be03845938b150de6248c23f82bb2dba2c6cae68833259a1b8406c84db06ee31920efc03108fe0aec2b9936c81c300c423f82bb265e1c0cadd944f163a077c01080e1290604720efc1df163d11fe01886ed08fe12c459384f90fba15f403b82c3059a03649d6882d131e03b428f44b188fe00c4376872b28e22c6cbbe84b088ff11fc01886ed0a4a51c458d4525aefa102c25b447f8e5600c415d80f916321adc58d803101f22c64bc38b170ade0d9215dcb3100422c8a156c2ad19a501561b082bb06c25b9c02a436194d20d8452e847f0a76297a23fca690af24c3c3768a6686c329a41b0847f14d10d8635b8a5e80ab015415dc52514c9015602a8a5f0576299a02ac67f14ba15d4533847900aa298c38092de8577297415d81d314b50aee52e857b057615bc2a642bb8cfe297438082bb00ce5c7c98a42bb8e020aec33f8a5d0bfa0d849ff97171392210cc09454d94ba074c52d865d14c6221421e8545215511fe8d588a70eae228490688a3104615f4bc387210b2a4c8c52d864509a6105c23f92b88a77099cbbe8a5a8a4b54d4b658a5d0a36482c52f451ba7f6225c426881d0c9215dc26e946721b64bb215cc1610571145663f81a084b71bbc38a406984b63132027c069009d14160c88d9a896b15ec2bb8c1089632cc44c08b24895314144ff44a380ba0edcb7083db07520ff4ba183ff06e22a9453382bd28f512762bd89b08937439c99b876686a30d4453743d180422f220e0c1d503821b3ca0942f5870e0bd438483d12c8d123e13786c2891b3b342c98ed4890317742f5936300cd0b0633782c084d308d4134446382ee29d40108a648667118c8a38387084a180419944638bfe17f419d833288a71ca41594443828e02fa21bc26f044a5474361836b056e1a8c2528d8a884303640688e7a88271eec63f43eb82721ecca7c43d982260602174c6ed0af2186c27d89cb05d230fc1b8832d103e59621d3c83d17b90e0e2638af486af1bfc96d855486a303e452f4005800a16621a7cb690af22dca14cc57f1bf1019e033829917060d3cb738b9885330a64033c06717390a662bd8519069e2e644af896309f21d1c5cd85450de238a40f5816f03fa4394a3088951132208c41e931b0eae4c8c28987150b2a165c22c813904360a620f5c6f10e8e38140f584d30bba165499a8710869f019c5ce864917360f6c26e834f11ee194c5cb434f80ce2e742c6858f171a0d8c5c14067869e2dac0338b8d239247147ad8b7903fa5e645cc4067869e2dac1a8806716f10d462bf92932f0e223c5c190e723ea0ef4167434f869e102c5bc434f80ce2e342bc92b71142131c564935303fa4712033c16108fe5b6c2b7977d263e15cc5c184f7089219dc37b8b9905861444033865d2c850a7e78985931dcd048614f812086770e3c1c6806a845708ac4ac4319a6c60e9c99543158dea4bfa166c895114643e2161c81f1046439c44a90f880eb1a2403a42ad9f9a3f1418a9042841f057c0c341338cba11a423884b080e30b8c0a380af074211a4238807102f605fc099862d0a8a46b42b8865d096904ce038817b07ea33c42a24071841e1d1c1fa83f7028e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e49e88a4285ff015491782ff0eed0e7602591ca8587498c07c80a48447088c39240b18cca4c44058802e85730b0c28941c5a3ee11e41f185770aae1afc1cd853e8373170445083b5038a48f4884404380865b247014043803606e45408043241609da0dcd77d04ed010e00d8aad14861a24949854b111e015489991fd05fa010c53b401b8432006c0dc82bf16262b3c3358a1f0a7a0e7402e83b905710e7610c837f8d121d220dcc2190d121d24128801b03720e741bf8689002249142f897da873b0fcc1f8801086ff09440dc82190036337c1ce837f00620e341c786890756274c92283f7145227dc0738f89212a3f4c73b8ec506421dbc78381810b26181c85081911e690eae10c86890e9200421cec05d07e60fdc810437f8432006c66f81b904a21a2418483b92fb60174922955283730864344874903710b061e6815f2e6a083a0dcc01107fa06e40ce82510d12284c4e9854f294a270a0dcc01100ba094434483fd077200c400d86431426274c2a781b913863d0c82c81971eca03d41bf833f080906e64e994a482e305fc865401b8432006c0dc866f057e193434482fd00620ee40b883c305da0b04a21816510d21fcc34887c7098a4ed20b8c3a3111e439c0b891ab016905c615f866f0c9a47f41d18897109a1a4444790e7077208cc0b88565245612f4ac542fd8e922f3a0dcc219003647f45f083b705f9006e10c840104322c4c335801b077a0edc11a8411112e1efc3268419006206e40a6839d016a04b41d581a488330e1c892875088230e8c01885f12e260472200d1fd0a790eae10c8b130c9a471457f858b089202d21b7c3b900610c76ba583a50ea10bf626e8562857317c4018421984320afc32683e510d64834326872084ef54d405a4219a7f654d444780b523ee482cb5a8afe82e31a24add8282816b0bf45e08171184e08649178af5041605dc3358a1f171209dc44b884d016a4fd42ee8d0284ef086418e92bc816b307c2cf82fd178208640b88c27041605dc33597fd2eda11e410e80b51821082e10c8171184e0bf45e0922f15ea195c18e820b18324a3c4628897171249b413b8c1f0dea1ed213bc2f527ea4844018420b82e2309c18e82fd178209dc5c483d50baa00c4447820a84ef196c10c8171184e0bf45e0922f15ea1a0418e96a1183e19c437a926b18220ae4464821c84332a340b8827706de1d2410c436f85fa2f040b88c2700620f545c4831d06de3064327929108662bd21b7c2fd178205c4613831d06de087432a929128522bd444a83838faa198a1b7c171184e0bf45e0836f07864d4c57a436f85fa2f040b88c2707aa2e24176831d102a1bd460f96a122062bd218ec2fd17820ed41db831c82e30bf45e0817118220dbc3a381770c920e0c13b80310ab250a21c1c2fd17820edc2ac92bc86df304417e8bc107b60ea423c8c1f0da6086617e8bc104ee0864018417185fa2f040b88af5046e0f6cb6e858d1296087447b81770caa11d49498c1f2b16223a18ec277006105c6b6e821d129605dc2c686110d8e1b540b88401151257642ee84170b76306217ec5f105fa309c18e96b715190c7617e8c27048e30540bb864900620ee41d1804b112e487c2568af52de2304217ed1fd17120bf488e8a8c85fb00c432b83b90d3e487c57a42c1846e0f0c33c85fa84ef2a3416081770c921c8444b91a705fa0c742698277183216741b7821d26a651e48fd8af503862f04a3784172e2a443c6084277a6560774a598276863b19243908897234e137418e8c1905224cac0ee821d082e25bc13b431d863a08741b7c41f17e6124c0e196d2863b02dc8fc94790a1e070c20b946e85fb05dc3248721112e213415e83e485832a341608a8d05fa1d1c61382e10cbe0dbc60c803b063a02dc2ee821d0d622fcc0e1919686df0a44bbc92c1043a2bd42a58b88863b00ec23d80b704390bf654682e1068e35ac10e8267184d0b0617e82c118310bf6170936303ba1a94354838f00c50b062f884d3262a225c44791a721ce0bf4160836f043a0c7405a84b486df107c5f98493038645e217ec65f2dae08f4278821c85832f0457a84c7184e1d1c25140b58582223c05a85732db50b069fd931521ca05dc60c836f151902d62b78c2721ce48ac60f81610cee47d439683bd09a202d4afb83831781082e98a8c1904165c4c546420b85224a4c10e41f380ba1cdc83d41678582059c5db81f316ce082c5d98bb50dda0bf439688a1241a228c41e83d30e2a0dc41fc82e121ca29aa1bdc3fd0e3a05841fc885d034e0b641b1c69905a50bf60b38bb70ae60bf42c3821c85fb07cc5b383d32e5e2eb40b38bb70b0a2eb427d8167176e4c645da42c182ce19dc5db424b81662f5a105c1670bee2eda0f9c167176e1be40f9856504962ebc2bf922b1146228441e920d0e42195c5358bb50e2a0dd41058b248497193c0f9856502ce2edc2bf8b6084175e3c9b18a1b023907ce0f98167176e1be4105824b14d6195c0b38bb70cee15fc8cf872c84975e3c5d78bb502ce2edc11cc64f233e2122105c167176e2c945da8849114620f40c442098afe1ce20f9c167176e04741e281f32b3a2eca0f9c167176e04741e286770df21cbc45188a1107a483498a90e5175e29ac2fe9363176a43d4592416782ce2eb49058167175a16349b6821d0af6273c27585452175) (ReplayFast.packedGroup 6 0xc2419482810326065c1ae4039879a0a8c1f8864303d200e400383f500ba0f6c1de82bd24c6029437c836f058614f433c96f5046645d201cc3f5000e01741ed83f100720e4c045821f054625dc1e981af858604de636803081170f4c1fa8fb5017604f4003805d07e2015419f8f23031e06640ce8f4f1d3e3f7cae8808b0196164c0d88fdb01c6005417193f88073001c05d83f507b600e47da83d307ae0f3402a833f1e46017453c853d03de063c0cc819d0aca0b2c4808fdf22e61c1c2c284bf14dd00e61e983f1043e0a8c4bb81e907ea02ec09e800700ba0f6c1de805514fe06bc77781cf2832064c09b8038839f0ad452441af86220a1c51d8a5701da03c48ee86f90699001e1e680068073017474f830f07761fe43d68039276606bcbec8ea8839301747b4830f07761fe43d68039276606bcbec8f6c83631e740d8924f014e396a0d8c21300ba0c3c3ce879f249e1eac3f2803900024ecc1be81af014e398c19a97d8826f032c0bc81ad22da0a5a01cc30f0426072200ace9f05963f7c09f8593099201ac7ed84611fb1001e16882db04a202ec1fa805d07e200540038f1f1ed204dc187821300720df43f087e30f121eac0e4800d113900e619a8cb912ee06c2003c00707ea00e407e81cf0ea20b2214bce9f06b2396a0e7c039017604f400a83f5000e064ca4c82df05a20b6c128805d07b60fc40cb835d006e0c3c10981cf12ee0a5c09181150196330c035435d827a01747918e9f1fbe032c4cf879f0fca0d746678fb5067e30f41be858727090d7607e89770593584c0bd90ca80730054003819301760fd402e83f10652073c7918e9f0e1a3bba00ac18f000f0b7c16d83f507e2001cb298751065650fc19486e3022a01ac00a812f0332067401c8e9b1f5a13147d084cf08c214e201cc3f505a2001c00a819929320fc41948115033a0b6c16f806b08a202ec4bb8ccf027a0b249118039006e3f5c74f8fdf0992117c7ec42c9997a277c0bf84cf21950056168800701760fd41f882db12ee333c1848251002a3c7c7b48cb9026e0a5a00ac2db05be001c1f88329022a01ac22882d101760fd44bb8ccf0612094409e8281006e0a5c00a8049067e1d545748e4f01965354091401587ea02ec00383f105b60b444bb8ccf05be0ca408a806b08a23c9c00a8e63065205fc80c429786fa1f843f187890f5607249d9800d113a3c9a140c13d199e3c8c7a78fb502330cfc85187e8800f094405d83f500ba0fc41e980070232073c791833f1f6a5f64014828106223bbcb098fdc85030f4c04741cf81760f4c1fa828100b906c614b805c82330f4c05d83f5033245cc08c8f4d1ed23ba416481b1035e0d747b6411980ba0a04165400787a60b84168825101760fd402e83db077a0af49d28119033245cc00381cf05973d3c74f85671ddd04661e983f500ba0f6c9d282e105a2094405d83bd057a0a5c0e78f231e9e04644c594d51cb5073e1878b1f162a2abc3358237039d0a5e7b48281861e023a003cee91e9a001c7b441cf842604f41be87e30f56073c9d993150f860a5a08ccf691e463a7c6998f4e81770fc41fa80bb1cda04640be905c82330f4c1fa83f102323cbc0cc819d1d6e417c16584c905024132165c3f107ea416208cc3f107ea3d547bd83db026a04640cf8eb7019606b43cd87890f2a26cc4b48519059504661fa83f1023202ecbe78e6c81770f5c1fa83f11ef603441bc9053075e0b8c05d42cb8aa2164205dd0590596133c77f8ccb1e5e2bf405d43af81ce4164165846d09ea332c24484ff04a2284c2a743799ef60de40cf819d1d6e211c0b943ab844a123a0e2c1c5111d09ae478826b12a20f0c4bc426b91e20f141df89a0821b0f340af83ad049a19041d790eb0dc61b5c367979f0be2447490f839d034e06841358533059e1054086857084d716441358c7f0ade0fe4b138180873b1fb406241fd83fa1c821bcd05f0b263dea1a5d1c517950c3638589ea85ff2dc42518ace855f0d2cb1342ab80662ba2149c12703490a360738e0084e729b41da8a4c84633af483984c320d505ae0b58c3b02be480c66883cd223a2c4c01883ad155a0ee41d182310cae012cb40889682d705ac6688379006230240b59203162619541e6911d075a2ab411883b9074611d433d839c84db13e489d4227876e126201ec4d908ea225c44791a7103a21348739597092a0a4c01e943d23ea48ac1468b110ef6347a0f6c27327f5054e2bf8b0a825311a4603410da2e606042558184820f0604253818480db3e9c09c810b217a03640d6879b0f2a01b40838ed902523d9407784c3011642bc0a9810d072e4272094c17d2195041e03690cb020e05f47b2410780da3e9c09c90bd01b206b43ce877f1c5a432c4e189a90fa607b418490591fba089c1368107054a53540cf819b05560abc84e8f4302520042083c985020d01b67d38139217a03640d6879d249e1e6c3ca810b1d0601b424482ff1eca03bc4d489950766539217fd0cb1932270a036cfa7217a3c5c09c8e8302e63b6406c81ad0f3a493c4e1806d032a3d920b9c0d9035a21543ce410d9386067478b8fa71eca41fc21a90bd01b238a47a18ce7138615cc08689a90dfe13e40b9830d0d8904a60949016821b3d0c1f58f1680d301a4674899905fe0edc02a88d705de5ef408642ff99d2266417f82ef2f1a)) (q (ReplayFast.packedGroup 6 0x89402e81ad15d21e743cf8451249e1dfc01c8e8b2ad213542448f3f2b3e3d2430b845b1e764f5479b4039832627dc78c87d31dc6051c7a1402587ae0094000401387ae0004009802587a65102009c0bb004a083410d805900260f5c00a800107ea406c731959f202600e4754899f010a1e74927953b01520184803403987ea02ec012820d07ae086c80d8d770002089406f82e70d3a1a54169402580260f5c00a83f5017638c4000822500ba009450989d305ce27dc06380e700be267c3cf87e500720df202fce31066a0cfca208e63202605cc75440258026011c1eb801507ea02ec7188001044a01741728025066a0cfca208e63006603444cf8ae90f3a11443bf806b12e63bcc0a39016804b004c00a83f5017638c40128ae71f320fd402e8039861200de1e68036804b000405d83f500ba064c012837d061256fca0c803787a60292012c7e10fca1e243cf87d722d63942009c3d7002a0fd405d8e310002089402e83f1000e009406f819305ce3d3407a8013079a0f4c44e80a50f921e42009c20d0026456c7b6402587ea000405d8025006e086c1068faf1eda06dc62e92e8806f0fd472a8ae7004a3e8474d8085008e000405d805d040e3ba401b8faf0072115422c8f9b1f2210249f5403980661d74a8d924f061254ec4f98f90806f0fd47d08e551d3602145738033000202ec22e8a912a361db47d383092ad254ec03895bf09123e444e9842a804b000411280bb07ea0174073959f05ce3ebc10d820702323ba200ac3d7002a000405d83f500ba0fc41d594d5004a0cd4a208123019600dc19f899f0f3a1dfc4b98ef300e2405a01bcf4300e23d1c771817d062226a478c402580020eaca6a802507ea02ec02e803719d6016ca2583a51e4e08347a180711e8e3b8c0be8311186e505a01bc0010756005405d83f5004a00dc04981790072567c02d956b0d925ce201cce3128960e944ef804707d6267c61e8ef31e221e8428c820d2ac63c2c8ae88ba806f0eac01c805b13be1f2c01b83eb00e23b9202dd59f086d00e66518d331a0d00de4ef87cb1ec900961fa83f103ce01c40b8401587ea00041f88f1f000e0f5c03483f5000202ec02e83f1075653540388ee90e6603b440d8013843608347d78f6d0bfa0e92003c335153a32e2000c0bb07ea01741ed83f1000e005469e8f69061e084c009805b00be000472a80371dd20f4c04580391e3e03b4a0b8cb9043e0a8c53f93ff040606c436180250cfa3e8415784591f21022e00a806987ea3e9a01cc0bb07ea00541f8803707b6001c009805b00be000472a80e308a234f40a1818f019e01ac01c822d1f4211747d7403787a600541fa83f107b602ec003801300b6017c0008e5501c6114469e8069006e32e410f82a314fe4ffc10181b116be1b0c012867d1f42051c1578de6806f0fd4003805d006e0f340524037802a0fd41f8896106560be4bec8069197200da034c01507ea0fc41ed80bb000e004c02d805f00023954071845118fe04fc035822d1f5e3e9c22b852b1f3500067b4821300ba0c3c12f80010fc60df41c2833503920e4c07c8764802702ec1fa805d002a3da418783f10026258419582f92fb23db40458cb9031e06647a680691caa2b9c12f967f078d01a600983f507e250fc00380150652258419582f92fb2022c65c819d07ae063c05e8faf056231fc7b682f707b60af40cb82e302e214ac7cd85d90b8e01a42b2419780260fd41f88007002a0ca44b0832b05f25f640458cb907ae0664361811980e23e9a05ec13f03562adc7d0408b802600de00a83f500ba0fc44b0800706523da402a825f1caa05fc7d5401387a602ec1fa805d002a001c1ed83f1002607241c981ae802700541fa8f6900ba095400383db077a0af41db8013079a0f5c93180a50a7a477445287c7017a0a6a009c3f500ba0edc00a8f6904be395405d830f04260f344918fab02fa05fc7a680131dd1005605d83f500ba0054187803707a60f34047403781160f4c00a80bb07ea0fc4195832905f25f6408c803708a20454057411987a60fd41f8832b05f25f6404580bb002a084c02e830f027a001c08c89d3035a1e743cf87ab00021f941be8385006e073ca8981970b5a17bc0ce95bd21ae164ca5290c4839f398c361822d2036117422d9013200e1294a934197867e544c2d685ef2b7a3d2201bc13d035a1e84109803724460db4024949903323c9a08cc3f50552526404580bb002a084c01b813d07e20ca49118451022a033a045c1970552064c06383d30332067c0458a7f004a26da045c19703320aa40c980d101b202ec00a821307ea017418780070232567c0e78e851c9e398c728833f0115046609e8f3f1eba046480941cf8862065e06583d301760fd402e8015061e001c1f88ae713be328c1eb959f1dc206c475481971d16048c4a483811d121e440bc87d71d1906c6a8e821f27fe0adc361419787ea063c00383d7194600e40bf8edc81171fa41c087908073041c0c2836b13a65002000c7ab249e0c3c12f8001014d00561e983d707ea00e47da80bb199e04f4003805d07e20f3400a8f23067e0294184832905020df40bc81930fca32f4a944015800e00544e983f5033a3f7c2c994a51fb5005605d83f500ba0b94171808b031e06640ce801481170f341fa80391f6a001c05d805d07b60fc4791833f014a) (q (ReplayFast.packedGroup 6 0xe8a026c2e507ba0fdc19d804989ce04cc865402d800e46f4011865d05c20b6417182e5000200ac016875b08fa093c057804d06ca049c01381850316017c02497d3071e0ca4023839480930b84adf804880bf1c2c2128369106a0222024c2e3011e0ab41fb95512195009e0938081028e045405380248047001c32e82d900021c7cb4c815f075a061431b9173023d001e1708001000e47f4086820f02da009cb134007800e0b8417280ab0176008c47181810ae2157c38e858b03d6151483f806d1e2d008e05d80ab000e0b8417280230b1615c4034818700921a640424023817a02ec02f872b05c20b641728001011615141b28c7f02fe077c062802302760ff484e907f2812235c7ee825f1d0502f608580bb0ae602ac02f8001017a0684096805b0195004e7c2908f1cea004c82440cb819613e415c40cb816a260410e40bd81760b8416c82e5000201240cd857103ae1c740628023022e05141fe885d06c502ee05582e105b20b9400081a7034a4f2c0c381810b5215c409f80fb01a2032c09740ab800e017c39582e105b20b940008c9d02c205742b8808b121601a428c83f70d321a8405d80ab00a2366c2bc807106e606342e68643160601fc1a740bb8e56022c2b882e105b20b8c0008195032201c484b9079014e337c012800d05d206cc2b4854b02cd029e38597591be62d0c37183b0810b01c435080bc800f011c35580070ae2432a003c085008e1a6c351800128fe0b8416c82e50e3a058415d858b03f60b4c0d081810aba0f7c1978006810b011c355869b0d460b6400090cb0ae21c741698161034d017e05385710176029c2b8805f05b22c045768365225e15cc04240bb800201642a28060814f029c02f82d90176252c1b2810d095d02ee053805f05b2033cb8592f115d9017e16c82e50002017c2b980bb019e03460b08d21034d033e000857305c205840d381a52796001c2d480cb870e0dea05dc05f0ae64db4042808b8ae20d92042d36d05c20b940008571010a242c35586990d42166cbe681111b3607ecb0981870b9a05349b584771c19017e000805f0a32016404583f70d561a6435080a70ae20b8448582e50156012403890790176061c05ece2103f502ee17082d90002057c0c8926303ae190c314807f16e502ae170890b05ca00040888fa9213e416c6cd81fb08422a7c0388187031a3d12053c08b07ee00042c5837a811702140458039008e18b4410408b810a0b6417280a70116058469040a7810a162c4e1408b810a056438e836b0bc600040bd858b034d021600083fd0ae201a405590ca80930b84024406985c2242c8658edf00e201269e5804880bf151402f87472196252c2b840618e8e432a02fc54500be0b8416c82e500020d942b8871d00c20fdc35586990d4e1a840fd82d302c20dec0ef81810aba157c09f9173051202bc0de84511c6e021403490491f0a423c84d8e75043604f408740859d6a390474b8ed70436458c1554069852a397c7b5900d00263fba030c00107fa0d942b882e105c6058403081df028207349319749025e09d4003406180020b84a87968724c65d24978936a80bf017416c83f70d561d1c34c86a106ca15142b893c520e2370c7c0855f03d60b4c00a405b8dda1bdc1054025a0f2425c052802511ad01663a39156809306540c34047800202aca3f403985c60b94000839f0d4e0ff2019c8d700ba0294012c3b9131900568208e6f1d76004e09e8172801b0edc46b400986de04da002d3431791000e9c1853c80030f4c004800f000a000c0c7800104de001c09380bf025608940c08187063e0034267852d08d2104c1818b0c8013000c000800504de063cb31400798fe0602002c00300020fc4004814300260014003812e8027000c00082250012133c0cc852b07ea06745224009800606741fa818f0002002400689c322e606040838984801b000c0ce83f503325264000822501760fc41968115219605fc14689c31d062b9c03581ab006611447d38b6d21a10026001819d07ea063c1eb83cd00021b7436b86e3020a06ec203818100b6270a003c0292b7d000e00a8001002609bc168825107ea02ec718822500ba0fc40038ae70006395474d8033010a029c3b6878112e63ba40048faf1f4e11c42214009808e2a440248fa08007011c137825100ba267c3cd879d0f3e1e243d3924f0efe1f944b98025007200246418e4b01fa016461e889d0a32000c006805f1cc606dca20835b06be018410d8e850b6e0a9c138827e80c30df418496131d05017e28c820d03ea488c2e2843b08a2113473c4059866a0cfca208e6280131e74927879b0f12029c0048085113a0cd4a208122807339441ac8e8c804b24243e594e30071001e00a8001002609bc168822501760fd402e802500b2001c068825307a65104731833f040e392c1d08e82800f0fd4000801304de009406a8059002a02ec112805d07e2001c7d082071dd201261d08fa6804b064c00a8001002609bc168825101760fd41f88025000e39547a680f529c6492c44e4025804a394448487cb00731f6c7314025933e1e74927879b0f12029ca728009113a0f4c19f94411ea10056000801304de09441fa80bb1c623c7c72780d1035a1e7492780a729ca021478c81931d15004e05d83f500260094793820d00923c7c00a8e4f01a200cc1eb8e310002) (ReplayFast.packedGroup 6 0xa6007817d0019009e007800d0e06278c01196b9112605f46cd4023835205f405b85230ff90036006815d001d003638d88f7001e1c0c3a087450d0e31cc1fb800c803f03fc16d82df017e0f3c94d84e30a85005e14f8f0e801b31cc16f95cb008218d4bc580bf002e075407980ff0019005e639804105be0b6cbc580bf061a0af433386350c4e18143748013097204a40bd801f004612ec9e28065002e108c0b683dd004e023c188829e8047134c8a5945722c24c840148d2a803f31cc16f86350c4e5e2c05f812905b60c3402081c3057a199c0bb801709a6452ca2b916126425864014859d0045005e33384bb278a173c211945702da007a009d6f309d60fa40098d9b01a215c2009c5232536002c5e8400f91ee00546798627265e27140d38f6129aa069400b81870ae2058c0958127022e003c085812d0e06004c38d802b005a0fe49f8832102aa0b1c27b90fd006605dc10c80430c8e141c54b40338a2602e4413805502de118c44486f328a900b606f82e704564d1c8b0402b8cce18d431394d5052231cc02082bd05be02fc0e181290056012c9e284d3004e008e3928d2b112e08a4b0c864f27fa1784011402b8052007c26e81768053007c013c17727f61924ac9401f803e08a4b0c859d0c9e4c5444b8895074e008e618910f0ac9007e8d285e527f619242b281c5171d005e00a81a7265e53540c04015938a069c0d28013002a060462a89e329aa1b1c2a2801f030a386c9e28017011e5354343871b2796029400482a5095606241228d71110248340fe401f8a8a069c00a818129aa4a9c34389e30dae037462a81a511ee1c6c184832d02820fdc0df812f19b61e3c01580eb03f6113c0c284a7009e007c7ac8f9d0db63c3a00fc0db053e263c7d284c11f29005e3c794110a9100560d381a511ee31fcb18870518aa0c742d44013848e4b3a006d29b08822a1a003c0070cba0b640008023004a003438d874724ee19fc9b6970b00b20b4c1fe86eb0ae6151401383710026005438a8f1711126054036401585c65c2c16c80010e8e0ea410192770dae1b1c1fe867f0cba1c6c169805905c20b9410582ff00120c2419d838f0662139c214812103c2427478b82a5005229c40978f4302360d144c78f6a802715cc3a381f324ed003602480070046197416c82e50002011c0068039002a33c40be801307fa1ab4645825880270124006800105ca0b640038023008e0054678815d029a01c42939265002600e4012856f05c20b8c1fb86990ba60c3400b80a50eb2498c00486f30af24d9200bc45309950056a6a80c50542057414281808027003400983f7002d004e0068047000e008c2b7865d05b200041fe869900260d5481f8d99129e0b4c81e84c31d65004e003800107fa1a6400680470092197416c80131efe346c16992651d22130c7be4013800e008c00083fd0d32003401c80470092197416c813d002636f483a82d3043633c49328a3500e205f483381ad145e007a009c13d000e00041fe86990092197424482d905ca03640d6879d249e004ca6a80c505a6020c0548c6a802704f406c81ad0f421e7c011800107fa1a6401c82d905c633c4932852700e205f42e98a2f061a080c65b8acd0bda2a44836400d808e008c01280070cba0b6401683f70d321a9c0068dc31f0241c483e904105a6036422e821b027a005475d81ad02fe128404b80450f4223643b1400d808e00b41fb86990d4e004c0248023004a001c2b782e1001a17343ac926310020022009c023004a001c32e82d90002378c8248f85211e426c169813d01b2117410d8ec1035a011400987a10ec605fc25584a1012e4eea006c02d0d4e0fdc0248023004a001c2b782e105b2337c46b800d077243940a9808f112a223cbe98643107a439c0579629085204942b2911117ba560a016c04900460094003856f05c20b64172800107fa41fc84e8371005a337c46b803321ca0cec44a97d1107a049438a40478092008c012800705c20b64000947f0d56011c24b838b2fa601a2024c023000e15bc16c80010a8a16444de89bb00920ff44e18141092d01267d28e25000e008c32e82d900020fdc355869900ca42ec169813d034e12340be81731d0100b61fe974906e21d6493189cb0011009e0bd8514804b47f408640238046151403083648047001c8de802305c20b6417182e500020164012802d004e02ba016c001000e009402483fd0d4e51fc02c802d237a008c16c82e308a25f44186820300be05340c3804d22e633e484b90792192366c66f8397033614bc29a853d0aca3b4c00582950bd234340ab8d5e80bf0b8c00082d9000e009402497d1061a080ca3f8059005a46f401182e100be45cc03e817919f2425c83c8d9b001a066c29785350a7a3b4c005829519e901f62598505030d017e171800105b2001c01280492fa20c34101807d07fa1a9c02c91bd00460b8403f804d02f2056cb1c84b30566425c83c90c900ce337c0068dae809b076c0c3404985c60b941fb804901010096003800100b200b48de802305c20b6417282bd0316028c0268025015e049c02f83f7084a0964034c0332139017e0f1808f055a070ca46807f00bd0096000805905c20b6417182bd2fa2139c02483f7061a023c10182ad0386017c03f80690a520092034c05111ae337c1dc837506a9017e02a80a504c2)))) (q (q (ReplayFast.packedGroup 6 0x27604e95a0823305842b841178042015203fc07f26c500f62bf803c80570a740c140138d12004a012c6890055002e344800a800b1a240024003804a000a02dc05b0005016602c8002800f001c001406380c6000a088c24b0005043e12b8002821b0ccc001410b8d120a0a082c6cb0005040e90980028203256c00140fd83fe000a07dce15000503de245800281eb119400140f39bee000a076d6cf000503ae6a4800281d310e400140e793f2000a071caa100050386074800281bf35f400140dd86ce000a06dc32700050356213800281a71a2444540cf86a6000a065d7af000503060608002817f359400140bd9ab6000a05dd5d7000500ee01d8002815f42fc00140ab97b2000a054d44f0005029e4658002814b0b74001409f868e000a04cc1f90005025e90b800281275fac001408985ae000a042d70b0005020ea40800281032194001407f8bfa000a03ec6a5000501e634b800280e31a04001406d8cfe000a034c67d0005018632f800280bf1974001404d8cb6000a025c4e9000501263a38002808f1acc00140458d62000a021c6b500050106bcf800a805b057c0098007079a43ac9ad8025060a0614b5583f88027002c009402ba1da057cb4c83fd23ca5f6c92283fe80175aec1f3800a804f1bdc6d44023845e0e7a00acd350a8900361da82228017091c1ed871b23fa057c88e979d243e43ac1d686cf0dc609341ce96cd026210bc466400587b6002a001c00307b605dc00a80050ae623dc0118027001a303c5c38c1d0b121c14b6a85b10b3e1bbc0168635168a225498d84f72bb10036013802300562e442e6800c804f009c011c577000b05dc002923f00461bcc0a892b71082165406c84fb2d6a1b84a3388370c2621dc178898e8047001427d801500462e1cb5a94671076195c44c8a8b005a56245df4023800605dc002923f256e21042ca80d9110256ec01183090b9a25c44b68b9f0dc2136c377825b027237243884023800656ec0bb8005256e22040068b9f163e1b842cf86ef04b60c2c102400d80060f6c679932f0b1e5ac48fe812d001a31544dd8c730045001600a800307b6009c0208c0f172217348fe800500190106001801500564bc4b6e821c8057482c0014027802a000c0bb8021004e12b49058bbe804f00540018177181e0f9c1e8401580060f6c0bb85190086151400a80270056011402383d11862091c3419717112a43940204047893a12a421e833706865492022c4f92b9a4adc0a892cd1056210428f8595067a0ce406c8ddf2eb626a41ab402b804e000c1ed8177002a008428c8545095a163447b90990aca12741a084a8804f05dc00a80210a32162414540158af6146400183db0086009c015858d02c20052015c04309f205dc015934f0e42011498d8615135e2e42015c177112a208c41e93ad2c2a0c440154045808613e40bb8725269e1c841da931b0c2a20dc91891fd1791010e3788176804f13e4013802f275a00e4415844a807348349a78874805f207c4118767112a4d3a013c4f9004e00bc9d6881f1046201c421851f0b2a04d407b80d9298d00be9d580f1267e263c41680d9288d009e2cb939b10864eac04f4003804e000c27c857d0fba1bdc15c9303059a165441680d90a3e03b400c898f05d60faa00cc2cd093621dc447934e8007009c14180390006162c0ba80430046006427581770e9200bc4e183b51a6a1ea423f404380721734001858b02ea009c0bb977d005e102c10a402f8b12273c03b400380720a0c01380030b9a17c401783b70422009c2bc92b7225e2f944508b7b06c2226c9a987f0805f2f244ec8b6e80070a0c0138003005e1be4a388b4d0772010688e8a94805f00e48fe802e80070a0c0138041076a2d3427d8579256e2f9418a88a1163e2a8c26380028083009c5e484fb0af24c640bb40398506009c01c89ef181e13ec97f92b7062a1be44508aa3170e01045a283b523fa2efa020d1fd05ea2efc2638af28073009c01c8b870df201045138bbf07820bbca1984f70fb2102c10e404185062d141da8013177d00e614182fd168a0ed4b908bbe80670f4cb98402f804e0f340af82cf01a62e4455184fb0629009e0178b6300662f7c1e6911d02be47f45558ba707460ee444a888f0096009c61280d3059e2a8c61c84fb26b900ce0178b63076a0a0a017c02f2be21d245e782c4805f00bc61285cd0be20b12017c02f0be22f7a017caab076e5c4c44a8823275a042c27c81e5009632845d3400380464624001402d8e4a43941bb83b515164b045a2402b8de215ec27c8725263a225c44a881d104620b498d8513267e187c30c86af07d500a62be84f90dee0ae4166882d0a3e03b43ee93030b2a03648d580e1131d009e27c945c8003100c00083fc804704041da83b714a50036997858f025a5ac463e80990019002e2c7800a803f16340b0800e80271d242b5400d8e061d14343800f278a0034839978b0026572c03c854e80273ae493284c920cd003600793c5001a1c0c3a286872652572a006d3c524ca08c42c981d08017003c00680930e061d1434386350c6e009c9a3800b2916459c1f0955107f25e2c00f400b804e4ca48798029001a003c0bc934711ee053c38189e30046024c3a286870c6a18dc313871b2f1606a4b58854f02060d2494d8469005e002cb0e81c12aa2023c37480130559) (ReplayFast.packedGroup 6 0x15dc0ba800f000e0ffc1e980770ae6058405e8139235a03cc4e180e518e900460078077000e004412883b704ba050c0708821017a037ca8e8e828017195401e93a10016205a03bc00f000e0f341ff4073801e000c0fb407197962a5c2b68b92807f15fc6c4867717962a5cbc68b92807b01c40338085135601da012c1ad0f423194ab1851680270f4c002400f830e00041b8800f0c1e2202007c00f125e004a00dc0f9076a0edc033805526c6023a007c187004a004c324810b0002006c1b88721112e2254426883d2c2a1c5401f86f3076a051c1e9800f01a5009690f83cd0049006e0c3810b002617c45e7801b0a324fec44b884d007e060c68180210901006e0c38bcf0be200041b8801327f6225441e96150129004e13b801302d60414324801b02c25df42c58187001a556426e8721141a385c33688972d060e6c085401b80265b24080401580aa287c1db887d1725004e0c3801b0026058422480b51042162caac848513864ca400089b7002a04b409595b1097d006e009977d0ade05c2009c1770026006c224873903da02d437c807307862e4c00fc0c315fd006e69780130ac20e5c08540138c92006c0068013089202d4bbe834a8037004c00d801f0012176c32487430079006e00f8a7700360f5c0028b710df2082200fd11d0c920374006801f06950376128826681af02dc332848701ba045408980d7081e0c840ec80d5030e000206ec0b70315001600280dc824300140904127800a049a09cc005027104a60028128826f001409b410b800a042a069c00501a5061e002837e81170014045416b800a05aa0c2c005095d00fe002803e830700143144095800a02520c0c0052b0505e6002850a82ef001414c4091800a02420bac0051c1905ce002827c82e300141b24027800a009a0b7c005160d0076002801c82db001466f4167800a1fea0b2c00511ad058e00283fa82bf0014183415d800a26f20abc0050ec90556002926282a700149d2414f800a09aa0a5c005146d05260028a78828f00145914145800a2ea20a1c005178504fe0028c20827b00145a4413b800a276a097c0051625048e0028c46820b00145f04101800a30ea07dc005189903be002859081d7001455f40e9800a2dca070c0051799036e0028b508197001458040bf800a30d2056c005166102a60028aac810f00145474085800a2f5203fc005183501de0028b0880eb00146174071800a2d62036d5c10b7a0112014c071000e08f49a980cb02020444bc0400f857a0f94003400b882e107cb8a800c800b00a44d2800b07b623dc0078161025e0014b17856480b309cc1dc83b7164d01362b7800c80930524adb404187ba020c0c0818f0326052c070806a805700b408e401fa64e5c5423380b70ade1c740b087d90d9a1b542068075052200aa006c01f001a010403680a9000e01240428701194e5f6c1c884ed01f608bc021404180ee0034020816707b6482c0028058803f003400f802987b6048a00fc00d2d76059c1ed801f00090036006802d02ce01340148077aa6a0872014c0290b9a3672026c02d02ce00a459f83b502160036006802d02cd00360148007001a0bbc1768b7f06022cfa006c029001a2cfc03b83d301b900360148d9d005230241da8309000e0f4c0068a8307f2013403f88950e4901fe1e9800707f20e2c1b880610faa20f418b961503860874040919704f202b4059823f084a03a407f80bf2cd25504120404d86e2001c0148bfd01b64a3c0598895084a20f407592d4801b00a460483b5046a195c95e8227112e22543df87d5001a2ff40e3808709f61502006c3b5005208d4113807f06e24af444a883d0faa208c44b87bf029a195c12883d3181201340068bf50f7a0874b2285dd010e070c6cf85be810f0c6c132826301de021c3b4400d80520f4c6048309001a0874385812d0a6e0414b538c0280ff4af444791f7112a20f40a6802907a63024b0a821d025a06942c596b517e901de6ce8029805a01fc0b3872b00ee0ef406e80290276030c11d857f027a21f41da8397088e00c209ec07317e22cd491583b50f6a228c2d583830b4d04ee0b3807707861cac03f83bd01ba2acc1da87a315d500a6014821c81bb0e1cba4837f0275006637b84f90afa006203bc57f0052087403b85cd00fd01de0b381b900fe0cd4494892500621bb403b92710cc22aec26d84df0a3a372438a40298052059a03fc07f02ce03741ea80f90061037603f80dd02ce2c5c2bf83b502ca2b0c33b85310e5a1ed4451864f0cae1f54033866300a901fe03f816716fa1bb409e8509076e195c3da413d80fe2df409e841d10fd04f603f8b7d0dda4b7403f8b7d26c608e4033407f82ce03e41e086f90ada5674540857f26f20b34327885717f65e3c03f936315d64dcc600413b800e0bca093c57f03a504962c5812705260f5c09240bd800202f496b4045800e011209cc57b0afe025209bcbc317160efc57b413580b64442099ce4d067e3982084c113021104c620f8490800b0014b6481312a6a2e02098c12f0c920fb426e95350ca62244b5f8c0c800b5b2499795bb025e19249fd88972c5e213457d83e5057e0014549412f84ee5b24997801b000a2a5a094cb132bb62f8206ec16705da280a04ec09d2b42026c06e41259a42068a091c00700920ffa090c6ed0de62dca08fc31100c9)) (q (ReplayFast.packedGroup 6 0x1841cc81b507220074019800d005203d40234033801e000c008800707f2002c00a8371006a00fc00b839107321224276804300664a4a021c00f00c2024c087810d150900fe00781610b520694a6a9411012500ce007816d00162254447883d21ce58540b3813700b60c8c0194035801e001c001801107f2002c00a8035007e0e640da839100a6010c0234049801605e4577910302c5011e007800100f2000c0088007073a13b404d842c80874d4c276403f801e001c001801107f2002c00a8061071a143401180172131008e0058001226e008c0508091018900d6007800707f2002c00e804900a1000e007921f00060b02019c00b023a06e41ea8b030d6e2b1200fc00b02b9006e0058094802f002c09c4011801e001c1fc800b0a8a002c00a8011002e31fc0c681072d45005e0078011001600740d28017071a0e3c06a8118802f002c0b0815d20f60584005805902aa00247358758802b07c40a081a880234f14029800f0016004405a857b002a041453b8a3d026900561db8055078202a2008c011076e045a008c371001604840938715110220f490682cd21ca0522005c0150066005403980110016010c00a801f02c2162c1eb96a50349004600a977d001e000400a871d002202740058043019e05842c596632be90046007800b0086006c00a8007003e003400881610b16208423980e30bba00fc1de8165029e069414980d10caa1c848b995c1018e5f6c447804f002e0fbc03288bd006a4b140378233051e349c431403f801a023c031815f030a05cc0aa81292f720484b2a401189ae0032005c00f00860054000800700c2011c1f9977d02c205642c58821011e190431a8c75022205fc092806d0016134c14f811f2789002e0078015000e011c008882127e600fcb0f8043038631d4051977d001a0ef4031800a808f0044021801502c2162c0d383991a41010e0078015000e010c023404d8ade035a023c015009a011ca12800d00ba018e90497f880bb003c00a8325008e0134a12800d00e612fc4c088210c82162c124850302d2001c1de88b7034a069cbe681030a5a4f2c044915b0172099a026c1610029011e0078015064a140c00f800d0caa4a4c44b91a702c2162c4108073049205a423984d72236028c1ec808902620604091404380c24c4401fc00f000e05842c5882118ea0b5409597ce807b1c948728156803f5df400a401b802a5df4410800d08e64a4c2708655112e469c20d8490802b00b400f803d008e005400d947117ca010c3768679159d006e00a8047007a007c0168569160613bc047801b00e22e4c8ee854b114200349068291262a127a00dc6ed019a361455d88a10e2248342ee931500350056023803d003e00b4008801500e200fc1db8350802b51c45f286ed0cee0052023c03d003e00b40228011008e51c437686f916e1011e2bf807114de28f45d24045805619e40218b6917961be48ee83c50a96228455d800d0312483498a868f21ca29ba021d4711c1e1bb445b403d801e00f4016801f02ea001c27d8043020a051405d818305de00c40308011262214340c280ff008a03ec034892b02b604ac08440458dfa072c9a585dd26c6048a021c02d003e05d401e8577180a5b1c57c8c0b001a134c32286570302055c1488028807b00b400f8d4d02e9007e007802d000e17341e9812d007a007c070810101b60ed43928895111e226441e91330eae010c05f80690186032cb8c814d034a15cc9788595001a134c02f8045014e177403a87110e32193c9fe86bb06261c9a021c00f0e4a225441e8101000e442c12d401f8b9a00b401e80430e4a223c873857f1b125fe49158bcb0786007c6194043801e001c3ac82f304a201841c5838904ce003406a8028807b003c2e6802d000e13ec6a696b50aee519c41d912f0c8a0bcc453800d07160e2406a802900122e940aa4029801e001c05580b701ce38442874011801e0f5c003806107f24d4c04980c1150a08840db80f7021a36340764001801e001c1ff80110052013402180f9077a4e7c45188a1107a483466c9293001a00041e980548003003c003800101560dc401e80ae8087003c0268029000e0ffc000805d077a0dc41da83b700620e3c1c683872ff222849069293001a017c04f80d500aa010c04b80470bba290c0348921154901360078029009a01dc33b800707fe000402e83bd2ff22284906809900c6439453b4063801e0e3c0038063262a07745e94099801e0024949800d014a383c5e5404d80020dc4007801100521bb400383ff077a51cc9cf403d8bba0802014c011007a00a42f8800106e20e3c1c68387009a03a40908099015b4bc40064099801e001c02f80d50086025c02385dd023a01a438997d50ac901360148001070e01742f88183001e00a404f800d00224bc2014c00f000e0ffc000805d009a0e4c1da8155005202640758237015a02ac07e838b011d02b633d800d2526135c44b8e092d06363470b404d801e0174000800707fe00f4008807707a605540568153013255440a892f121960134070403d807a00c402e80bb876a0ee4082911d015100f600785f100ba04141db80a9013e003423a800f00ee0414003800100ba02ec1c783b7025e02a433d823700c60bec0ee8122802301742bf800f000e0ffc2bd857700ee0f4c0088157001e001c1ff83d300ee) (q (ReplayFast.packedGroup 5 0x2ac9a9807d009603bc1218ddd018a40d474080c91da90026002800b001205c2006c00323fa002c00892930e4a003402c815502e21adc2b787588023003c00288990eae16542698597112a20f441687d5000647f400580070022055400a80170d761af400c86f10dde04f4043813f0a82029c03f4019801e22543ea882d107a001444c87570b2e16540088015002e1af435d80d909a6208c44b926d0016001c01880b5029602a42a380272646029c22c8123004a259c39d401781b2001400183350016005c01880b501524cfc3e58268802f03640028003066a002c38887150a3a086c22e81ad0f3e1f941be83cb26924fdc441813a802b001444c87570b2e165406c8895105a208c00191fd066a002c08281430de24eb41f5933e8023003c44790e7000a002c09a4005801e15cc001800707a6001400f96db02c2069c17985a92796058401f81a6800700b400b800b02e2000c004c56f0159000e007800100060fcc0048729001605c42a280070116017c1eb801104a2143405b9479052202c40ec94410106010408a8c7f02f60354035807b0076595c033819f009e01949e28217026660041e48f4a802300b4008801b02ea00f444791f7127d0046007800307ae00b400583bd00b61cc44508045001e002c02d802d19b20154a38802100e10026001800b02e20044006856f077a00b400483d7009100260078003005a0f5c000808f001605c4008800d0ade017c2a283f3001200a405580ef0c7e13f404e85a4801300b40058171002200342b780ef0002023c005854500060fcc83d9057006e0dd40044011805a000c949888f21ce19541de808f002a057c011801b00220dd4378815304da03a200ac00f0006002c1de805b2dea1cbc30e87eb07ae00aa001c00f002a17c400c801b0612000c2b9800707f20dc400e882b108222042cb85952c2a0364082814509f20bbc37f802f0a3e4eb408d898e803b00542f880190036470c9068721262a4a4c01e8615001a0074918804d00e9006600780030ae6002c003805b07f20dc400c80b526aa0b3200cc00f0016016c00a8309000615cc3ee84f90572006498180f109ca165200ec00f071e0c640ee80b30101005600a800b036a00741b88003005a03bc007800b0046016c2b9856f09e60032011c15f003600443789615110213e401c4015801e001c1fc40118036015c0824003801e000c008800b00c2001c1fc801500660e342868023003a4c4401a804726a64d440608043001a028c0be84d301160234239865504f61c82023c00f00c2001c28695a129aa00ec04081dd02de019c1df83c5010900ce0078007000600441fc800b002a) (ReplayFast.packedGroup 0 0x18013001a0024007806104a20014000800b0a8a001c0458029016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35921 : (runProg 6 (evenMask 217) (s35921,get4 s35921 0) p35921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h42 h44 h48 h62 h64 h78 h79 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u62 (R u48 (R u42 Z2360 42) 48) 62)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7599,(R u1 Z4 1)⟩,⟨Z967,Z4678,Z967,Z967⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z5699 u124 124),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2704,Z6644,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R (R (R Z7765 u46 46) u64 64) u94 94),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),(R Z5135 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u117 Z1907 117),(R Z6026 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2836 117),(R Z6875 u44 44),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4222,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5291,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z6274 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),(R Z7131 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4386,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1418,Z5473,Z1418,Z1418⟩,⟨(R u39 Z2412 39),Z6462,(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨Z3415,(R (R (R Z7448 u44 44) u80 80) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7643 u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5810,Z1735,Z1735⟩,⟨(R u53 Z2732 53),(R (R Z6676 u44 44) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3882,(R Z7795 u64 64),Z225⟩,⟨Z1158,Z5182,Z1158,Z1158⟩,⟨Z1959,Z6094,Z1959,Z1959⟩,⟨Z2900,(R Z6961 u94 94),Z2900,Z2900⟩⟩,⟨⟨Z517,Z4258,Z517,Z517⟩,⟨Z1328,(R Z5324 u124 124),Z1328,Z1328⟩,⟨(R Z2213 u44 44),(R Z6318 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7205 u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4419,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1470 u61 61),(R Z5500 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6510,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,(R (R Z7478 u64 64) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R (R Z7692 u44 44) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5067,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1793,Z5856,Z1793,Z1793⟩,⟨(R u117 Z2751 117),(R Z6726 u44 44),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4134,(R (R Z7839 u46 46) u64 64),(R u79 Z315 79)⟩,⟨Z1192,Z5208,Z1192,Z1192⟩,⟨(R u39 Z1982 39),(R Z6154 u46 46),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u57 Z2927 57),(R Z7004 u44 44),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4302 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1352,Z5382,Z1352,Z1352⟩,⟨Z2240,Z6354,Z2240,Z2240⟩,⟨Z3260,(R (R Z7283 u44 44) u46 46),Z3260,Z3260⟩⟩,⟨⟨Z859,Z4592,Z859,Z859⟩,⟨Z1566,(R Z5556 u124 124),Z1566,Z1566⟩,⟨Z2610,(R (R Z6550 u44 44) u94 94),Z2610,Z2610⟩,⟨Z3534,(R Z7512 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R (R Z7740 u64 64) u94 94),(R u4 Z157 4)⟩,⟨Z1097,Z5096,Z1097,Z1097⟩,⟨(R u68 Z1851 68),Z5978,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),Z6815,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4176,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5234,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2041 48),Z6212,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2943 121),(R Z7036 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4346,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1386,(R Z5412 u124 124),Z1386,Z1386⟩,⟨Z2325,(R Z6409 u94 94),Z2325,Z2325⟩,⟨Z3353,(R Z7389 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z913,Z4629,Z913,Z913⟩,⟨Z1592,(R Z5585 u124 124),Z1592,Z1592⟩,⟨Z2668,(R Z6582 u44 44),Z2668,Z2668⟩,⟨Z3581,(R Z7566 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7613 u44 44),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z4684 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R Z5706 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2715,(R Z6656 u44 44),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z181 1),Z3863,(R Z7778 u46 46),(R u1 Z181 1)⟩,⟨Z1134,Z5160,Z1134,Z1134⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨Z2859,(R Z6900 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z436,Z4233,Z436,Z436⟩,⟨Z1288,Z5302,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6294 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3040 121),Z7146,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4397,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1425 96),(R Z5478 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2439,(R Z6478 u46 46),Z2439,Z2439⟩,⟨Z3422,(R (R Z7460 u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7667,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z4712 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,Z5823,Z1750,Z1750⟩,⟨(R u117 Z2738 117),(R (R Z6685 u44 44) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,(R Z7822 u64 64),(R Z250 u14 14)⟩,⟨Z1163,(R Z5187 u124 124),Z1163,Z1163⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z2904,(R Z6970 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z531 79),Z4267,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1335 u94 94),Z5332,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2222,(R Z6326 u80 80),Z2222,Z2222⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7237 u64 64),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4489,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1495 u94 94),(R Z5507 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6524,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R (R Z7483 u46 46) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R Z7700 u44 44),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5074,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1814 u103 103),(R Z5863 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6742,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z335 4),Z4143,(R (R Z7844 u44 44) u46 46),(R u4 Z335 4)⟩,⟨Z1205,Z5216,Z1205,Z1205⟩,⟨(R u39 Z1995 39),(R Z6166 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u121 Z2931 121),(R Z7018 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1364,Z5389,Z1364,Z1364⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6366,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7292 u64 64),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z885,Z4601,Z885,Z885⟩,⟨(R u96 Z1580 96),Z5562,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2634,(R Z6558 u94 94),Z2634,Z2634⟩,⟨Z3543,(R Z7521 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R (R Z7750 u46 46) u94 94),(R u68 Z162 68)⟩,⟨Z1103,Z5101,Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R Z5990 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),(R Z6828 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z384 u80 80),Z4188,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1235,Z5254,Z1235,Z1235⟩,⟨Z2072,Z6226,Z2072,Z2072⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7081 u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z634 78),Z4350,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1390,Z5423,Z1390,Z1390⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3372,(R (R Z7410 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z917,Z4636,Z917,Z917⟩,⟨(R u79 Z1596 79),Z5676,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2675,Z6602,Z2675,Z2675⟩,⟨Z3586,(R Z7577 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7621,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5793 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z6664,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R Z7783 u46 46),(R u65 Z202 65)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R Z1945 u46 46),(R Z6062 u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),(R (R Z6936 u80 80) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4240,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1300,Z5309,Z1300,Z1300⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R Z6304 u80 80),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z7162 u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4402,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1444 u124 124),Z5484,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6490 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3428,(R (R Z7467 u64 64) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7677 u64 64),Z35⟩,⟨Z1023,Z4720,Z1023,Z1023⟩,⟨(R Z1763 u106 106),Z5828,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2742 117),(R Z6692 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z264,Z3950,(R Z7827 u46 46),Z264⟩,⟨Z1176,Z5194,Z1176,Z1176⟩,⟨Z1971,(R Z6130 u94 94),Z1971,Z1971⟩,⟨Z2908,(R Z6981 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z546,Z4291,Z546,Z546⟩,⟨(R Z1339 u94 94),Z5339,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R (R Z6334 u46 46) u80 80),Z2230,Z2230⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7256 u64 64) u94 94),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨(R Z2581 u58 58),(R Z6537 u94 94),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3495,(R Z7491 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R Z7719 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5082,Z1076,Z1076⟩,⟨Z1818,(R Z5914 u94 94),Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z6778 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4158,(R (R Z7848 u44 44) u64 64),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),Z5221,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u39 Z2003 39),Z6178,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u121 Z2935 121),(R Z7026 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z619,Z4315,Z619,Z619⟩,⟨Z1370,Z5396,Z1370,Z1370⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3325,(R Z7331 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z892,Z4608,Z892,Z892⟩,⟨(R u96 Z1584 96),Z5573,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2649,(R (R Z6565 u64 64) u94 94),Z2649,Z2649⟩,⟨Z3548,Z7533,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R (R Z7754 u44 44) u94 94),(R u68 Z166 68)⟩,⟨Z1115,Z5109,Z1115,Z1115⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4195,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),Z5279,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6238,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3002 57),(R Z7097 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4355,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1394,(R Z5428 u124 124),Z1394,Z1394⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6438,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3382,(R (R Z7429 u44 44) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z938,Z4646,Z938,Z938⟩,⟨(R u96 Z1637 96),Z5682,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2681,(R Z6614 u46 46),Z2681,Z2681⟩,⟨Z3593,(R Z7584 u46 46),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R (R Z7629 u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z4697 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z1717 42),(R Z5804 u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u53 Z2726 53),(R Z6670 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R Z7788 u44 44),(R u65 Z212 65)⟩,⟨Z1152,Z5171,Z1152,Z1152⟩,⟨(R Z1950 u46 46),Z6077,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2894,(R Z6943 u80 80),Z2894,Z2894⟩⟩,⟨⟨Z493,Z4251,Z493,Z493⟩,⟨(R Z1312 u58 58),Z5318,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,(R (R Z6310 u80 80) u94 94),Z2189,Z2189⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z7187 u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4410 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1453,Z5495,Z1453,Z1453⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6496 u94 94),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3445,(R Z7472 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4728 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u39 Z1771 39),Z5834,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u117 Z2747 117),(R Z6708 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,Z4124,(R (R Z7833 u44 44) u46 46),Z277⟩,⟨Z1180,Z5202,Z1180,Z1180⟩,⟨Z1975,Z6145,Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z6995 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4295,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,Z5358,Z1344,Z1344⟩,⟨Z2236,(R Z6344 u80 80),Z2236,Z2236⟩,⟨Z3245,(R Z7273 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),Z4512,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u62 Z1518 62),Z5551,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2602,(R Z6545 u94 94),Z2602,Z2602⟩,⟨Z3503,Z7506,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R (R Z7726 u44 44) u64 64),(R u4 Z153 4)⟩,⟨Z1087,Z5088,Z1087,Z1087⟩,⟨(R u4 Z1831 4),Z5966,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z6801 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4169,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),Z5229,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u39 Z2033 39),(R Z6194 u94 94),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u121 Z2939 121),(R (R Z7030 u44 44) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4334,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1377,Z5407,Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6398 u64 64),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z7383 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z901,Z4618,Z901,Z901⟩,⟨(R u96 Z1588 96),(R Z5578 u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2663,Z6574,Z2663,Z2663⟩,⟨Z3574,(R Z7551 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R (R (R Z7759 u44 44) u46 46) u94 94),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),Z5114,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6014 u46 46),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2821 53),(R Z6868 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z405 1),Z4200,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6254 u94 94),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3012 57),Z7122,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4367,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1404,Z5448,Z1404,Z1404⟩,⟨(R u48 Z2404 48),Z6450,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,(R (R Z7439 u44 44) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z956,Z4674,Z956,Z956⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5694,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2690,(R Z6626 u64 64),Z2690,Z2690⟩,⟨Z3601,(R (R Z7593 u46 46) u94 94),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7601 u46 46),(R u1 Z5 1)⟩,⟨Z968,Z4679,Z968,Z968⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5701,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2705,Z6646,Z2705,Z2705⟩⟩,⟨⟨Z175,Z3860,(R (R Z7767 u64 64) u94 94),Z175⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨(R u117 Z1914 117),(R Z6028 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6284,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R (R Z7133 u46 46) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4388,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1419 u32 32),Z5475,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2413,Z6469,Z2413,Z2413⟩,⟨Z3417,(R (R (R Z7452 u64 64) u80 80) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z7647 u44 44) u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4707,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1739,(R Z5811 u124 124),Z1739,Z1739⟩,⟨(R u53 Z2735 53),(R Z6678 u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3883,Z7806,Z228⟩,⟨Z1160,Z5183,Z1160,Z1160⟩,⟨Z1961,(R Z6100 u64 64),Z1961,Z1961⟩,⟨Z2901,Z6962,Z2901,Z2901⟩⟩,⟨⟨(R Z518 u15 15),Z4259,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1329,Z5326,Z1329,Z1329⟩,⟨Z2219,(R Z6322 u80 80),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7214 u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4420,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1471 u61 61),Z5502,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6512,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3473,(R (R (R Z7479 u44 44) u46 46) u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7693 u46 46) u94 94),Z88⟩,⟨(R u117 Z1059 117),(R Z5070 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1799,(R Z5857 u124 124),Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R Z6730 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4136,(R Z7841 u64 64),(R u79 Z321 79)⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨(R u39 Z1984 39),Z6158,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u57 Z2928 57),(R Z7005 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4303 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1355,Z5385,Z1355,Z1355⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,⟨Z3261,(R (R Z7286 u44 44) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z864,Z4598,Z864,Z864⟩,⟨Z1568,Z5558,Z1568,Z1568⟩,⟨Z2611,(R (R Z6552 u44 44) u94 94),Z2611,Z2611⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R Z7742 u94 94),(R u4 Z158 4)⟩,⟨Z1098,Z5097,Z1098,Z1098⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),(R Z6817 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),Z5249,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u48 Z2044 48),(R Z6214 u44 44),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),(R Z7052 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4347,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1387,Z5414,Z1387,Z1387⟩,⟨Z2334,(R Z6410 u94 94),Z2334,Z2334⟩,⟨Z3355,(R Z7390 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z914,Z4630,Z914,Z914⟩,⟨(R u79 Z1593 79),Z5672,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2669,(R Z6584 u44 44),Z2669,Z2669⟩,⟨Z3582,Z7567,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7617 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4689,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),Z5790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u124 124),(R Z6658 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,Z7779,(R u1 Z186 1)⟩,⟨Z1135,Z5161,Z1135,Z1135⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨Z2878,(R Z6916 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨Z1291,Z5303,Z1291,Z1291⟩,⟨(R u121 Z2128 121),(R Z6298 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3041 121),(R Z7151 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4398,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 Z1426 96),Z5480,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u79 Z2440 79),Z6484,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,(R Z7461 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7672 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4717,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1760 u106 106),Z5824,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2739 117),(R (R Z6686 u44 44) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3902,(R (R Z7823 u44 44) u46 46),(R Z254 u14 14)⟩,⟨Z1165,Z5189,Z1165,Z1165⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨Z2905,Z6976,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z532 79),Z4278,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1336 u94 94),Z5334,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z6328 u80 80),Z2224,Z2224⟩,⟨Z3211,(R Z7243 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z757 79),Z4490,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1496 u94 94),Z5523,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6526,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R (R (R Z7485 u46 46) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R Z7701 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5076,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z6747 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4144,(R (R (R Z7845 u44 44) u46 46) u64 64),(R u4 Z339 4)⟩,⟨(R Z1206 u32 32),Z5217,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u39 Z1998 39),Z6170,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u121 Z2932 121),(R Z7021 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4311,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1365,Z5392,Z1365,Z1365⟩,⟨(R (R Z2292 u106 106) u124 124),Z6370,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3317,(R Z7304 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z887,Z4602,Z887,Z887⟩,⟨(R u96 Z1581 96),(R Z5563 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2635,(R Z6560 u94 94),Z2635,Z2635⟩,⟨Z3545,(R (R Z7526 u44 44) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R Z7751 u94 94),(R u68 Z163 68)⟩,⟨Z1105,Z5103,Z1105,Z1105⟩,⟨(R u68 Z1860 68),(R Z5992 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z6833,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,Z4190,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5255 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6232 u64 64),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z635 78),Z4352,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨Z2346,Z6425,Z2346,Z2346⟩,⟨Z3373,(R (R Z7418 u44 44) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z922,(R Z4638 u124 124),Z922,Z922⟩,⟨Z1597,(R Z5677 u124 124),Z1597,Z1597⟩,⟨Z2677,Z6606,Z2677,Z2677⟩,⟨Z3587,(R Z7578 u94 94),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4693,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),Z5795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),Z6666,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,Z7784,(R u65 Z206 65)⟩,⟨Z1143,Z5167,Z1143,Z1143⟩,⟨(R Z1946 u46 46),Z6066,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2891,(R Z6939 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z472 78),(R Z4242 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1302,(R Z5311 u124 124),Z1302,Z1302⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R Z6306 u80 80),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7164 u44 44),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4403,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1447,(R Z5485 u124 124),Z1447,Z1447⟩,⟨(R u48 Z2463 48),(R Z6492 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3430,(R Z7468 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R (R Z7678 u44 44) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4725 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1764 u106 106),(R Z5829 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2743 117),(R Z6694 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3958,(R (R Z7829 u46 46) u64 64),(R u78 Z268 78)⟩,⟨Z1177,Z5196,Z1177,Z1177⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨Z2909,(R Z6982 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),Z4292,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1340 u94 94),Z5354,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,(R (R Z6336 u46 46) u80 80),Z2233,Z2233⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7261 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4502 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1505,Z5528,Z1505,Z1505⟩,⟨(R Z2582 u58 58),(R Z6538 u94 94),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z7722 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,Z5084,Z1079,Z1079⟩,⟨(R u4 Z1822 4),Z5954,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z6787 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4160,(R (R Z7850 u46 46) u64 64),(R u4 Z346 4)⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R (R Z7027 u44 44) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4316,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1372,Z5403,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6382 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3331,(R Z7342 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z895,(R Z4610 u124 124),Z895,Z895⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5574 u124 124),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2660,(R (R Z6566 u64 64) u94 94),Z2660,Z2660⟩,⟨Z3550,(R Z7538 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7756 u94 94),(R u68 Z167 68)⟩,⟨Z1118,Z5110,Z1118,Z1118⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u53 (R u39 Z2818 39) 53),Z6850,(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4196,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z5281,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6242,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3003 57),(R Z7106 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4358 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1397,Z5430,Z1397,Z1397⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3384,(R Z7431 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z940,Z4647,Z940,Z940⟩,⟨(R u96 Z1639 96),Z5683,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2683,Z6618,Z2683,Z2683⟩,⟨Z3594,Z7586,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7632 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4698 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z1723 42),Z5806,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2728 53),(R Z6672 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R Z7789 u44 44),(R u65 Z213 65)⟩,⟨Z1153,Z5178,Z1153,Z1153⟩,⟨Z1952,Z6078,Z1952,Z1952⟩,⟨Z2895,(R (R Z6945 u64 64) u80 80),Z2895,Z2895⟩⟩,⟨⟨Z509,Z4252,Z509,Z509⟩,⟨(R Z1313 u58 58),Z5319,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2207,(R (R Z6312 u80 80) u94 94),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7197 u44 44) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4412 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1455,(R Z5496 u124 124),Z1455,Z1455⟩,⟨Z2507,Z6498,Z2507,Z2507⟩,⟨Z3469,(R (R Z7473 u64 64) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R Z7686 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1044,Z5057,Z1044,Z1044⟩,⟨Z1773,(R Z5836 u124 124),Z1773,Z1773⟩,⟨(R u117 Z2748 117),(R Z6710 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z4126,(R Z7834 u44 44),Z281⟩,⟨Z1181,Z5204,Z1181,Z1181⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u57 Z2921 57),(R (R Z6996 u44 44) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4296,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5359,Z1346,Z1346⟩,⟨Z2237,(R (R Z6346 u64 64) u80 80),Z2237,Z2237⟩,⟨Z3247,(R Z7277 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),Z4589,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5553,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2607,(R Z6546 u94 94),Z2607,Z2607⟩,⟨Z3505,(R Z7507 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,(R Z7727 u46 46),(R u4 Z154 4)⟩,⟨Z1088,Z5090,Z1088,Z1088⟩,⟨(R u4 Z1834 4),(R Z5970 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),(R Z6805 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4171,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),Z5230,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 (R u39 Z2035 39) 48),Z6202,(R u48 (R u39 Z2035 39) 48),(R u48 (R u39 Z2035 39) 48)⟩,⟨(R u121 Z2940 121),(R Z7031 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4338,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1378,Z5408,Z1378,Z1378⟩,⟨(R Z2321 u61 61),Z6402,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,Z7385,Z3341,Z3341⟩⟩,⟨⟨Z905,Z4619,Z905,Z905⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5580,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2665,Z6577,Z2665,Z2665⟩,⟨Z3575,(R Z7556 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R (R Z7760 u44 44) u94 94),(R u68 Z171 68)⟩,⟨Z1125,Z5129,Z1125,Z1125⟩,⟨(R u53 (R u39 Z1887 39) 53),Z6018,(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨(R u53 (R u39 Z2822 39) 53),Z6871,(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6262,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3013 57),(R Z7123 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4368,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1410,Z5450,Z1410,Z1410⟩,⟨(R u48 (R u39 Z2406 39) 48),(R Z6453 u94 94),(R u48 (R u39 Z2406 39) 48),(R u48 (R u39 Z2406 39) 48)⟩,⟨Z3390,(R (R Z7443 u64 64) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z961,Z4675,Z961,Z961⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5695 u124 124),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2691,Z6632,Z2691,Z2691⟩,⟨Z3603,(R Z7595 u94 94),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7602,(R u1 Z9 1)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z1659,(R Z5702 u124 124),Z1659,Z1659⟩,⟨(R Z2713 u124 124),(R Z6653 u44 44),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R (R Z7768 u64 64) u94 94),(R u1 Z176 1)⟩,⟨Z1130,Z5157,Z1130,Z1130⟩,⟨(R u117 Z1917 117),Z6034,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z6883 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4230,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5299,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3038 121),(R (R Z7136 u64 64) u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4390,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1420 u32 32),Z5476,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u39 Z2415 39),Z6470,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨Z3418,(R (R Z7456 u44 44) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R (R Z7651 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1741,Z5813,Z1741,Z1741⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6680 u44 44),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z238,Z3884,(R Z7810 u44 44),Z238⟩,⟨Z1161,(R Z5184 u124 124),Z1161,Z1161⟩,⟨Z1963,(R Z6110 u80 80),Z1963,Z1963⟩,⟨Z2902,Z6965,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z525 79),Z4265,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1330,Z5328,Z1330,Z1330⟩,⟨Z2220,(R Z6324 u80 80),Z2220,Z2220⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7223 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4478,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1472 u61 61),(R Z5503 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6514 u44 44),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3481,(R (R Z7480 u44 44) u80 80),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R Z7694 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z5072,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1805,Z5859,Z1805,Z1805⟩,⟨Z2753,Z6734,Z2753,Z2753⟩⟩,⟨⟨(R Z330 u103 103),Z4141,(R Z7842 u64 64),(R Z330 u103 103)⟩,⟨Z1198,Z5213,Z1198,Z1198⟩,⟨(R u39 Z1986 39),Z6160,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7008 u64 64),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4304 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6361 u94 94),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3263,(R Z7287 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z871,Z4599,Z871,Z871⟩,⟨Z1571,Z5560,Z1571,Z1571⟩,⟨Z2613,(R (R Z6553 u46 46) u94 94),Z2613,Z2613⟩,⟨Z3538,(R Z7518 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R (R Z7747 u64 64) u94 94),(R u68 Z160 68)⟩,⟨Z1101,Z5098,Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5986,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z6823,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4180 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),Z5250,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2046,(R Z6218 u46 46),Z2046,Z2046⟩,⟨(R u121 Z2945 121),(R Z7067 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4348,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1388,(R Z5416 u124 124),Z1388,Z1388⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3357,(R (R Z7391 u44 44) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z915,Z4632,Z915,Z915⟩,⟨Z1594,Z5674,Z1594,Z1594⟩,⟨Z2671,(R Z6586 u46 46),Z2671,Z2671⟩,⟨Z3583,(R Z7573 u44 44),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7618 u44 44),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),Z5791,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2717 u124 124),(R Z6660 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z187 1),Z3868,(R Z7781 u64 64),(R u1 Z187 1)⟩,⟨Z1137,(R Z5162 u124 124),Z1137,Z1137⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R Z6931 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),Z4236,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1294,Z5306,Z1294,Z1294⟩,⟨(R Z2131 u106 106),(R Z6300 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3050 u124 124),(R Z7157 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4399,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1431 96),Z5482,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u79 Z2443 79),Z6486,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3425,(R (R Z7463 u44 44) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7673 u44 44),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z4718,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,(R Z5825 u124 124),Z1761,Z1761⟩,⟨(R u117 Z2740 117),(R (R Z6688 u44 44) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3907,(R Z7824 u44 44),(R u78 Z262 78)⟩,⟨Z1172,(R Z5191 u124 124),Z1172,Z1172⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨Z2906,(R Z6977 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z538 79),Z4282,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1337 u94 94),Z5336,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2225,(R (R Z6330 u44 44) u80 80),Z2225,Z2225⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7244 u46 46),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4491,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1497 u94 94),Z5524,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,(R Z6530 u64 64),Z2560,Z2560⟩,⟨Z3491,(R (R Z7487 u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R Z7717 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z5079,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u103 103),(R Z5867 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2757 53),Z6761,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4154,(R Z7846 u44 44),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),Z5218,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u39 Z2000 39),(R Z6174 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u121 Z2933 121),(R Z7022 u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨Z1367,Z5393,Z1367,Z1367⟩,⟨(R (R Z2293 u112 112) u124 124),Z6374,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,(R (R Z7306 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z888,Z4604,Z888,Z888⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5565,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2639,(R Z6561 u94 94),Z2639,Z2639⟩,⟨Z3546,(R (R Z7527 u46 46) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R Z7752 u94 94),(R u68 Z164 68)⟩,⟨Z1108,Z5106,Z1108,Z1108⟩,⟨(R u68 Z1862 68),Z5994,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z6838 u64 64),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5257,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6234 u80 80),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3000 57),(R Z7091 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4353,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨Z2347,Z6426,Z2347,Z2347⟩,⟨Z3375,(R (R Z7422 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z928,(R Z4640 u124 124),Z928,Z928⟩,⟨(R u79 Z1598 79),Z5679,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2678,Z6608,Z2678,Z2678⟩,⟨Z3589,Z7582,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7623 u44 44) u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6668,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R Z7786 u64 64),(R u65 Z207 65)⟩,⟨Z1146,Z5168,Z1146,Z1146⟩,⟨(R Z1948 u46 46),Z6070,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2892,(R Z6940 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z478 78),(R Z4244 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1305,Z5313,Z1305,Z1305⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6308 u80 80),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z7165 u44 44),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4406,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1448,Z5487,Z1448,Z1448⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6493 u94 94),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3441,(R (R Z7469 u44 44) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R Z7679 u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4726 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z3962 u124 124),(R Z7831 u64 64),(R u78 Z269 78)⟩,⟨Z1178,Z5199,Z1178,Z1178⟩,⟨Z1973,Z6138,Z1973,Z1973⟩,⟨Z2910,(R Z6987 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z551 4),Z4293,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1341,Z5355,Z1341,Z1341⟩,⟨Z2234,(R Z6340 u80 80),Z2234,Z2234⟩,⟨(R Z3237 u61 61),(R Z7264 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z833,(R Z4504 u124 124),Z833,Z833⟩,⟨(R u62 Z1507 62),(R Z5529 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2585 u58 58),(R Z6541 u94 94),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3786,(R (R Z7723 u44 44) u46 46),(R u4 Z144 4)⟩,⟨Z1081,(R Z5085 u124 124),Z1081,Z1081⟩,⟨(R u4 Z1825 4),Z5958,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6792 u64 64) u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,(R (R Z7851 u46 46) u64 64),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),Z5226,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u39 Z2031 39),Z6190,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u121 Z2937 121),(R Z7028 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4322,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1373,Z5404,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6386 u46 46),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,(R Z7352 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z897,(R Z4612 u124 124),Z897,Z897⟩,⟨(R u96 Z1586 96),Z5576,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2661,(R (R Z6568 u64 64) u94 94),Z2661,Z2661⟩,⟨Z3566,Z7540,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7757 u94 94),(R u68 Z168 68)⟩,⟨Z1121,Z5111,Z1121,Z1121⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6008,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2819 53),(R Z6851 u44 44),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5282 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u112 112),Z6244,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3010 57),Z7112,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4360 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1398,Z5445,Z1398,Z1398⟩,⟨(R u48 Z2402 48),(R Z6446 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,(R (R Z7433 u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z941,Z4648,Z941,Z941⟩,⟨(R u96 Z1641 96),Z5686,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2684,Z6620,Z2684,Z2684⟩,⟨Z3596,(R Z7589 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7641,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4700 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z1726 42),Z5807,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2729 53),(R (R Z6673 u44 44) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R (R Z7790 u44 44) u64 64),(R u65 Z214 65)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨Z1954,Z6080,Z1954,Z1954⟩,⟨Z2898,Z6953,Z2898,Z2898⟩⟩,⟨⟨(R Z514 u15 15),Z4254,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1317,Z5322,Z1317,Z1317⟩,⟨(R Z2210 u44 44),(R Z6314 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7198 u46 46) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4417,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1459,Z5498,Z1459,Z1459⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6502,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,(R (R Z7474 u44 44) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7690 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),Z5058,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u39 Z1782 39),Z5853,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u117 Z2749 117),(R Z6716 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u39 Z291 39),Z4130,(R (R Z7836 u44 44) u64 64),(R u39 Z291 39)⟩,⟨Z1182,(R Z5205 u124 124),Z1182,Z1182⟩,⟨(R u39 Z1979 39),Z6148,(R u39 Z1979 39),(R u39 Z1979 39)⟩,⟨(R u57 Z2922 57),(R Z6998 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4298,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5360 u124 124),Z1347,Z1347⟩,⟨Z2238,(R (R Z6348 u64 64) u80 80),Z2238,Z2238⟩,⟨Z3258,(R Z7279 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5554,Z1553,Z1553⟩,⟨Z2608,(R Z6548 u94 94),Z2608,Z2608⟩,⟨Z3521,Z7510,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R (R Z7729 u46 46) u64 64),(R u4 Z155 4)⟩,⟨Z1090,Z5093,Z1090,Z1090⟩,⟨(R u4 Z1837 4),(R Z5972 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z6812,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4172,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,Z5231,Z1221,Z1221⟩,⟨(R u48 (R u39 Z2038 39) 48),Z6206,(R u48 (R u39 Z2038 39) 48),(R u48 (R u39 Z2038 39) 48)⟩,⟨(R u121 Z2941 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4340,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1384,(R Z5409 u124 124),Z1384,Z1384⟩,⟨Z2322,Z6406,Z2322,Z2322⟩,⟨Z3351,(R Z7387 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨Z1590,(R Z5581 u124 124),Z1590,Z1590⟩,⟨Z2666,Z6578,Z2666,Z2666⟩,⟨Z3577,(R (R Z7560 u44 44) u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R (R Z7761 u44 44) u94 94),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),Z5130,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u117 Z1903 117),Z6020,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),(R Z6873 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4218,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5288,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6270,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z3014 57),(R Z7124 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4374,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1415 u32 32),(R Z5451 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2407 48),(R Z6454 u94 94),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3412,(R (R Z7446 u80 80) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z964,Z4676,Z964,Z964⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5697,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2693,(R Z6634 u44 44),Z2693,Z2693⟩,⟨Z3606,(R (R Z7596 u64 64) u94 94),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R Z7611 u64 64),(R u1 Z10 1)⟩,⟨Z970,(R Z4682 u124 124),Z970,Z970⟩,⟨(R u1 Z1663 1),Z5704,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2714 u124 124),(R Z6654 u44 44),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R Z7777 u44 44),(R u1 Z180 1)⟩,⟨Z1132,Z5159,Z1132,Z1132⟩,⟨(R Z1919 u103 103),(R Z6042 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2847 117),Z6895,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4232,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z5300 u124 124),Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R Z6292 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7144 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4392,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 Z1421 96),Z5477,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u39 Z2418 39),(R Z6474 u44 44),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨Z3420,(R (R Z7457 u46 46) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R Z7659 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z4710 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,(R Z5815 u124 124),Z1744,Z1744⟩,⟨(R u117 Z2737 117),(R Z6682 u44 44),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3885,(R Z7819 u46 46),(R Z249 u14 14)⟩,⟨Z1162,Z5186,Z1162,Z1162⟩,⟨Z1965,(R Z6112 u80 80),Z1965,Z1965⟩,⟨Z2903,(R Z6966 u44 44),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z526 79),Z4266,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1334,Z5331,Z1334,Z1334⟩,⟨Z2221,(R Z6325 u80 80),Z2221,Z2221⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7226 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4480,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1473 u61 61),Z5505,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3486,(R (R (R Z7482 u44 44) u64 64) u80 80),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R (R Z7696 u64 64) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z5073,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1813 u103 103),(R Z5861 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2754 53),(R Z6738 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,Z4142,(R (R Z7843 u44 44) u46 46),Z334⟩,⟨(R Z1203 u32 32),Z5214,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u39 Z1990 39),Z6162,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u121 Z2930 121),(R Z7017 u44 44),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4309,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1363,(R Z5387 u124 124),Z1363,Z1363⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6362 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u96 Z3299 96),(R (R Z7289 u46 46) u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z882,Z4600,Z882,Z882⟩,⟨(R (R Z1577 u15 15) u32 32),Z5561,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2623,(R Z6557 u94 94),Z2623,Z2623⟩,⟨Z3540,Z7520,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R Z7748 u94 94),(R u68 Z161 68)⟩,⟨Z1102,(R Z5099 u124 124),Z1102,Z1102⟩,⟨(R u68 Z1857 68),(R Z5989 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R Z6824 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z4186,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1231,Z5252,Z1231,Z1231⟩,⟨Z2068,Z6224,Z2068,Z2068⟩,⟨(R u121 Z2981 121),(R (R Z7077 u44 44) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4349,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1389,Z5419,Z1389,Z1389⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3359,(R Z7396 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z916,Z4634,Z916,Z916⟩,⟨(R u79 Z1595 79),Z5675,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2674,Z6594,Z2674,Z2674⟩,⟨Z3585,Z7576,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R Z7619 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z4691,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),Z5792,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2718 u124 124),Z6661,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3873,(R Z7782 u44 44),(R u1 Z193 1)⟩,⟨Z1138,Z5164,Z1138,Z1138⟩,⟨Z1940,(R Z6061 u94 94),Z1940,Z1940⟩,⟨(R Z2881 u64 64),(R Z6934 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4238,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1299,(R Z5307 u124 124),Z1299,Z1299⟩,⟨(R u42 Z2145 42),(R Z6302 u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3061,(R Z7158 u44 44),Z3061,Z3061⟩⟩,⟨⟨(R u79 Z743 79),Z4401,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1432 96),Z5483,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u79 Z2446 79),(R Z6489 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3427,(R Z7466 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7676,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4719,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1762 u106 106),Z5827,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),(R Z6690 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3926,(R (R Z7826 u44 44) u64 64),(R u78 Z263 78)⟩,⟨Z1174,Z5193,Z1174,Z1174⟩,⟨Z1970,(R Z6129 u94 94),Z1970,Z1970⟩,⟨Z2907,(R Z6978 u46 46),Z2907,Z2907⟩⟩,⟨⟨Z543,Z4290,Z543,Z543⟩,⟨Z1338,(R Z5337 u124 124),Z1338,Z1338⟩,⟨Z2228,(R (R Z6332 u44 44) u80 80),Z2228,Z2228⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7247 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4493,Z811,Z811⟩,⟨(R Z1498 u94 94),Z5526,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,(R Z6534 u94 94),Z2576,Z2576⟩,⟨Z3493,(R (R Z7488 u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R Z7718 u44 44),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,Z5080,Z1070,Z1070⟩,⟨(R Z1817 u103 103),(R Z5870 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6763 u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z341 4),Z4156,(R (R Z7847 u44 44) u64 64),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5219 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u39 Z2001 39),(R Z6176 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u121 Z2934 121),(R Z7023 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨Z1369,(R Z5394 u124 124),Z1369,Z1369⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6377,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3323,(R Z7319 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z890,Z4606,Z890,Z890⟩,⟨(R u96 Z1583 96),Z5572,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2646,(R Z6562 u94 94),Z2646,Z2646⟩,⟨Z3547,(R (R Z7530 u64 64) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R (R Z7753 u64 64) u94 94),(R u68 Z165 68)⟩,⟨Z1114,Z5107,Z1114,Z1114⟩,⟨(R u68 Z1863 68),Z5998,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R (R Z6843 u44 44) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4194,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u103 103),(R Z6236 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3001 57),(R Z7094 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4354,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨(R u78 Z2383 78),(R Z6434 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3376,(R Z7428 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z935,Z4645,Z935,Z935⟩,⟨(R u79 Z1599 79),Z5681,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2680,(R Z6610 u44 44),Z2680,Z2680⟩,⟨Z3591,(R Z7583 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R Z7626 u44 44) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z6669 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R (R Z7787 u44 44) u46 46),(R u65 Z208 65)⟩,⟨Z1151,(R Z5169 u124 124),Z1151,Z1151⟩,⟨(R Z1949 u46 46),Z6074,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2893,(R (R Z6941 u44 44) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z490 u106 106),Z4250,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1310 u58 58),Z5315,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R Z6309 u80 80) u94 94),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨(R (R Z3076 u44 44) u58 58),(R (R Z7166 u44 44) u64 64),(R (R Z3076 u44 44) u58 58),(R (R Z3076 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z747 79),Z4408,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1450,Z5494,Z1450,Z1450⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6494 u94 94),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3443,(R Z7471 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R (R Z7681 u44 44) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4727 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u39 Z1770 39),(R Z5832 u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u117 Z2745 117),Z6704,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4122,(R Z7832 u64 64),(R u78 Z274 78)⟩,⟨Z1179,Z5200,Z1179,Z1179⟩,⟨Z1974,Z6142,Z1974,Z1974⟩,⟨Z2911,(R Z6991 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1343,Z5357,Z1343,Z1343⟩,⟨Z2235,(R Z6342 u80 80),Z2235,Z2235⟩,⟨Z3243,(R Z7271 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z840 65),Z4510,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z1509 62),Z5531,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2601,(R Z6542 u94 94),Z2601,Z2601⟩,⟨Z3501,Z7501,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R Z7724 u44 44),(R u4 Z152 4)⟩,⟨Z1082,Z5087,Z1082,Z1082⟩,⟨(R u4 Z1828 4),Z5962,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6800,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),Z4168,(R Z7852 u64 64),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),Z5227,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 (R u39 Z2032 39) 48),(R Z6193 u94 94),(R u48 (R u39 Z2032 39) 48),(R u48 (R u39 Z2032 39) 48)⟩,⟨(R u121 Z2938 121),(R Z7029 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4324,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1375,(R Z5405 u124 124),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z6394,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R (R Z7361 u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z899,Z4617,Z899,Z899⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5577,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2662,Z6570,Z2662,Z2662⟩,⟨Z3568,(R Z7545 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R (R Z7758 u64 64) u94 94),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),(R Z5112 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u53 Z1879 53),(R Z6010 u44 44),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 (R u39 Z2820 39) 53),(R Z6855 u64 64),(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4199,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),Z5284,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z6253 u94 94),Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R Z7117 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z644,Z4366,Z644,Z644⟩,⟨Z1403,Z5446,Z1403,Z1403⟩,⟨(R u48 (R u39 Z2403 39) 48),(R Z6448 u64 64),(R u48 (R u39 Z2403 39) 48),(R u48 (R u39 Z2403 39) 48)⟩,⟨Z3386,(R (R Z7434 u80 80) u94 94),Z3386,Z3386⟩⟩,⟨⟨Z942,Z4673,Z942,Z942⟩,⟨(R u96 Z1650 96),Z5693,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2689,Z6622,Z2689,Z2689⟩,⟨Z3599,(R (R Z7592 u44 44) u94 94),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R Z7642 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4705,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z1729 42),(R Z5808 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2731 53),(R (R Z6674 u44 44) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R Z7791 u46 46),(R u65 Z219 65)⟩,⟨Z1156,(R Z5180 u124 124),Z1156,Z1156⟩,⟨Z1957,(R Z6082 u44 44),Z1957,Z1957⟩,⟨Z2899,(R Z6958 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z515 u15 15),Z4256,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1322,Z5323,Z1322,Z1322⟩,⟨(R Z2212 u44 44),(R Z6316 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7201 u64 64) u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4418,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1469 u61 61),Z5499,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6509,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R Z7476 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R Z7691 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5059,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,(R Z5854 u124 124),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6725,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4132,(R Z7837 u46 46),(R Z302 u15 15)⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨(R u39 Z1981 39),(R Z6150 u44 44),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u57 Z2926 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4301 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,Z5362,Z1349,Z1349⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨Z3259,(R Z7282 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z851 65),Z4591,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,Z5555,Z1564,Z1564⟩,⟨Z2609,(R (R Z6549 u44 44) u94 94),Z2609,Z2609⟩,⟨Z3531,(R Z7511 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3800,(R Z7731 u64 64),(R u4 Z156 4)⟩,⟨Z1093,Z5094,Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z5974,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),(R Z6813 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4174,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R Z5232 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 (R u39 Z2039 39) 48),Z6210,(R u48 (R u39 Z2039 39) 48),(R u48 (R u39 Z2039 39) 48)⟩,⟨(R u121 Z2942 121),(R Z7035 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4345,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1385,Z5411,Z1385,Z1385⟩,⟨Z2323,Z6408,Z2323,Z2323⟩,⟨Z3352,(R (R Z7388 u44 44) u46 46),Z3352,Z3352⟩⟩,⟨⟨Z911,Z4626,Z911,Z911⟩,⟨(R u79 Z1591 79),Z5583,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2667,(R Z6581 u44 44),Z2667,Z2667⟩,⟨Z3579,(R Z7565 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3858,(R (R (R Z7762 u44 44) u64 64) u94 94),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),Z5132,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u117 Z1905 117),Z6022,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),(R (R Z6874 u44 44) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4220,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5289 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6272,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z3015 57),(R Z7127 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4376,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1417 u32 32),Z5453,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u48 (R u39 Z2409 39) 48),Z6458,(R u48 (R u39 Z2409 39) 48),(R u48 (R u39 Z2409 39) 48)⟩,⟨Z3413,(R (R Z7447 u80 80) u94 94),Z3413,Z3413⟩⟩,⟨⟨Z966,Z4677,Z966,Z966⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5698,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2698,(R Z6638 u46 46),Z2698,Z2698⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35921 ok35921)

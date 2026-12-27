import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139647037456484) (lf 90117) (lf 90117)) (node (lf 3959808043) (lf 1130525561790906382) (lf 3959808043) (lf 3959808043)) (lf 102762974726246480931749908) (lf 115457101795695841518534718)) (node (node (lf 13624270987) (lf 116560312827956) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 124805576359972) (lf 64324987297813) (lf 64324987297813)) (lf 17114587355) (lf 3473719)) (node (node (lf 12147925139) (lf 138552156323916) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 8190993956846249820172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8389533805) (lf 3473779)) (node (node (lf 6375612431) (lf 981901273710936148) (lf 6375612431) (lf 6375612431)) (node (lf 14698520779) (lf 7010483406417541988374) (lf 14698520779) (lf 14698520779)) (lf 2007157) (lf 954865384510095418))) (node (node (node (lf 1597579) (lf 100067101294636) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1022405086409916438) (lf 103915728511141) (lf 103915728511141)) (lf 14966907031) (lf 3178761)) (node (node (lf 5301739535) (lf 1080962874132430900) (lf 5301739535) (lf 5301739535)) (node (lf 9002857884217955877012) (lf 96763667775536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892579) (lf 3457357)) (node (node (lf 2214797333) (lf 139652204838996) (lf 2214797333) (lf 2214797333)) (node (lf 1135011022429913260) (lf 675618015605342222) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 7584211047) (lf 3473791)) (node (node (lf 3422855203) (lf 9298194960918998990938) (lf 3422855203) (lf 3422855203)) (node (lf 114912724033677) (lf 7231979448788838760480) (lf 114912724033677) (lf 114912724033677)) (lf 16443416757) (lf 819207))) (node (node (node (lf 319495) (lf 12214255662) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 124804905271322) (lf 62125695688749) (lf 62125695688749)) (lf 14564368537) (lf 3277077)) (node (node (lf 5436088337) (lf 139650191573046) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 1130522266342981692) (lf 1515577) (lf 1515577)) (lf 16108011688) (lf 3211609)) (node (node (lf 6107389979) (lf 136355548954736) (lf 6107389979) (lf 6107389979)) (node (lf 17047216314) (lf 8191147080333092323342) (lf 17047216314) (lf 17047216314)) (lf 16175194321) (lf 1035922481221517356)) (node (node (lf 810742502000967812) (lf 1022398488668962828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12396576851988690042896) (lf 882802290162434096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023607) (lf 17046757502))) (node (node (node (lf 1253509) (lf 138546787237934) (lf 1253509) (lf 1253509)) (node (lf 3959840787) (lf 1130522264463933472) (lf 3959840787) (lf 3959840787)) (lf 1126021967331868874) (lf 3375405)) (node (node (lf 3422724115) (lf 9150503897146556252218) (lf 3422724115) (lf 3422724115)) (node (lf 1116994424494424216) (lf 1022431477910601798) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1941731) (lf 3539301)) (node (node (lf 12684894357) (lf 1144026463994675276) (lf 12684894357) (lf 12684894357)) (node (lf 1630279) (lf 720657310414012436) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 981883683739484212)) (node (node (lf 3288670245) (lf 1130485979371716622) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 891820484533469252) (lf 14698586323) (lf 14698586323)) (lf 2056411) (lf 138547525812302)))) (node (node (node (node (lf 286739) (lf 1144040758250029158) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 1022407285298987028) (lf 12550758563) (lf 12550758563)) (lf 972894631594852500) (lf 1148555359906676926)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 1130507971215212582) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14967054497) (lf 3359035)) (node (node (lf 14295670933) (lf 819278) (lf 14295670933) (lf 14295670933)) (node (lf 33539064504365) (lf 7231916387398939181068) (lf 33539064504365) (lf 33539064504365)) (lf 7315693645) (lf 3187075)) (node (node (lf 4228079631) (lf 9371927890719907987540) (lf 4228079631) (lf 4228079631)) (node (lf 981896882577490058) (lf 828744800982728726) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121131061) (lf 13691297868))) (node (node (node (lf 7158066364012550996100) (lf 116559775957036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1022425977131155478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108007568621060246) (lf 3293449)) (node (node (lf 79174434898054) (lf 9372026952319524274228) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 855785090914435128) (lf 31339772698647) (lf 31339772698647)) (lf 13134604257418382426148) (lf 3440975)) (node (node (lf 5972959257) (lf 136354072559706) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 8191048001141289992206) (lf 69823216705591) (lf 69823216705591)) (lf 8523735143) (lf 3309953)) (node (node (lf 1351717) (lf 9372026973210245202010) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697804) (lf 999887084515459104) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147447) (lf 16107044869))) (node (node (node (lf 1368199) (lf 639022) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 1022413883174158368) (lf 132503030833321) (lf 132503030833321)) (lf 16711885013) (lf 3227927)) (node (node (lf 11879456911) (lf 9298276005921082507318) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 1022424880303865918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 893027) (lf 3440987)) (node (node (lf 12550627467) (lf 139654620758136) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 8191183109130111352846) (lf 13624729795) (lf 13624729795)) (lf 16174948529) (lf 98964972404782)) (node (node (lf 56628540203047) (lf 1022407284762116108) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226405969936) (lf 846777891189915704) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13872496543863466033208) (lf 981896877879017548))) (node (node (node (lf 1384601) (lf 1135026961187029038) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 1130525562998865952) (lf 12148170899) (lf 12148170899)) (lf 9224371956382669815962) (lf 3408175)) (node (node (lf 10403111059) (lf 9298113878533520130106) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 124807858061382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1958115) (lf 3506535)) (node (node (lf 103364831690900) (lf 9372062994310682837068) (lf 103364831690900) (lf 103364831690900)) (node (lf 126457193447558) (lf 7231952420594004721684) (lf 126457193447558) (lf 126457193447558)) (lf 2007219) (lf 1144013269854748677)) (node (node (lf 11879653543) (lf 1022407284896333838) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 999906875724759108) (lf 1728707) (lf 1728707)) (lf 8389500989) (lf 1135023663256404052)))) (node (node (node (node (lf 1204357) (lf 1144052852877934716) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1022418280415428628) (lf 33538393350181) (lf 33538393350181)) (lf 1098997070629994644) (lf 8523817073)) (node (node (lf 9731940491) (lf 9371864822732938641460) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 124805710577702) (lf 101716973625493) (lf 101716973625493)) (lf 122060287901856) (lf 3506491)) (node (node (lf 10268893331) (lf 16912449614) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665325) (lf 8191210129628363997196) (lf 103916399665325) (lf 103916399665325)) (lf 7315497005) (lf 3416479)) (node (node (lf 6375530511) (lf 9298239993616737894484) (lf 6375530511) (lf 6375530511)) (node (lf 51132458688525) (lf 855766398747000854) (lf 51132458688525) (lf 51132458688525)) (lf 7852564565) (lf 14227767301))) (node (node (node (lf 565253) (lf 136350985551916) (lf 565253) (lf 565253)) (node (lf 8707709976289488437388) (lf 1022405086678351898) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1777753) (lf 3244301)) (node (node (lf 1140973581) (lf 12214452278) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 101161714286648) (lf 101717107957911) (lf 101717107957911)) (lf 13208400242012121219110) (lf 3178833)) (node (node (lf 12416393367) (lf 16107044964) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 720654011879129102) (lf 4228309039) (lf 4228309039)) (lf 8523735087) (lf 810742499986800684)) (node (node (lf 88255274378863047984037892) (lf 1144046255204073572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523106831) (lf 6936768495413189017636) (lf 44535523106831) (lf 44535523106831)) (lf 17114800375) (lf 16644087928))) (node (node (node (lf 335897) (lf 16107044910) (lf 335897) (lf 335897)) (node (lf 1080961228892078224) (lf 1130507970812559392) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1794139) (lf 3211553)) (node (node (lf 14026940557) (lf 116560715481146) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297257) (lf 1022425980218163268) (lf 136901614297257) (lf 136901614297257)) (lf 1007727) (lf 3342685)) (node (node (lf 981886983751221386) (lf 1117004865827618892) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 46734412161093) (lf 7231979438893234110478) (lf 46734412161093) (lf 46734412161093)) (lf 1007735) (lf 131950321729582)) (node (node (lf 819747502366670982) (lf 1022424876948422668) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16174948497) (lf 882806688208945208) (lf 16174948497) (lf 16174948497)) (lf 1121531563521802424) (lf 1117004866834595916))) (node (node (node (lf 1812045835) (lf 1144050653250650158) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 1022420480512458788) (lf 12550824099) (lf 12550824099)) (lf 68725718556749) (lf 3211569)) (node (node (lf 14161240211) (lf 9298276008120105762874) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 1130522267685158992) (lf 105016045559979) (lf 105016045559979)) (lf 1859787) (lf 3457387)) (node (node (lf 2214813719) (lf 119853479051342) (lf 2214813719) (lf 2214813719)) (node (lf 5436416069) (lf 7969840197942238478356) (lf 5436416069) (lf 5436416069)) (lf 2023603) (lf 12214902838)) (node (node (lf 12416524453) (lf 882783598934523918) (lf 12416524453) (lf 12416524453)) (lf 1744981) (lf 1139548161054703804) (lf 119855827943514)))) (node (node (node (node (lf 1204359) (lf 7527082324569524437036) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1022425976996937748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14967054487) (lf 3416479)) (node (node (lf 13758505101) (lf 954862083760619572) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 882802292242808880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14497218720) (lf 3227973)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 5903633721598635327502) (lf 16980091067) (lf 16980091067)) (lf 16980484301) (lf 3359103)) (node (node (lf 158331889188880) (lf 9372081013107238862932) (lf 158331889188880) (lf 158331889188880)) (node (lf 51132458639373) (lf 8191075029336124031002) (lf 51132458639373) (lf 51132458639373)) (lf 16712114389) (lf 14630821978))) (node (node (node (lf 1613957) (lf 9298113870836938735660) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 1022424877887946778) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1549304248486395928) (lf 3211535)) (node (node (lf 2214731789) (lf 126456051843126) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 1022424880169648188) (lf 135802102669463) (lf 135802102669463)) (lf 16175128745) (lf 3342673)) (node (node (lf 12416458905) (lf 131956831289446) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866551) (lf 738668410388643854) (lf 140200551866551) (lf 140200551866551)) (lf 17114718439) (lf 918828890909671468)) (node (node (lf 99517413499043) (lf 9372081032898448162936) (lf 99517413499043) (lf 99517413499043)) (node (lf 100949364644900102929465358) (lf 7231916401692590342182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975) (lf 16912449543))) (node (node (node (lf 1187975) (lf 1080976068271767598) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1130512368859136032) (lf 1466419) (lf 1466419)) (lf 104576584825608357357895706) (lf 3195173)) (node (node (lf 7674638256168252850316) (lf 131953878499386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 124807723843652) (lf 833265998702641304) (lf 833265998702641304)) (lf 811051) (lf 3391845)) (node (node (lf 10403094669) (lf 9150539935839179931724) (lf 10403094669) (lf 10403094669)) (node (lf 112163408068740) (lf 7674728318260832927758) (lf 112163408068740) (lf 112163408068740)) (lf 811091) (lf 12080021509)) (node (node (lf 1035927981061849222) (lf 1022431474018287628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933395) (lf 882808887232200764) (lf 5704933395) (lf 5704933395)) (lf 1007707) (lf 8926298190))) (node (node (node (lf 11476770955) (lf 837768491972378676) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1130511269615927332) (lf 33538930286629) (lf 33538930286629)) (lf 6376087631) (lf 3424565)) (node (node (lf 10182981044251920580612) (lf 119860458373196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399583387) (lf 124809066020952) (lf 103916399583387) (lf 103916399583387)) (lf 1663147) (lf 3482023)) (node (node (lf 2214780943) (lf 1144034160575987790) (lf 2214780943) (lf 2214780943)) (node (lf 5302231115) (lf 7010456384819777716246) (lf 5302231115) (lf 5302231115)) (lf 1859795) (lf 12482723845)) (node (node (lf 1515689) (lf 1022435872199081998) (lf 1515689) (lf 1515689)) (lf 48933972254741) (lf 2089087) (lf 1135026961925505114))))) (node (node (node (node (node (lf 155655) (lf 1080990363332509798) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 1022401787740766228) (lf 11611234467) (lf 11611234467)) (lf 102762974726248130400518164) (lf 1148555360443678942)) (node (node (lf 11476885643) (lf 119858847760436) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 1022413883576811558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2089183) (lf 3227961)) (node (node (lf 14295408787) (lf 139651667968076) (lf 14295408787) (lf 14295408787)) (node (lf 9224218816401005428890) (lf 666609716838957068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7584194637) (lf 3252619)) (node (node (lf 1812127759) (lf 8486484175180238897236) (lf 1812127759) (lf 1812127759)) (node (lf 13758980235) (lf 720658409925640214) (lf 13758980235) (lf 13758980235)) (lf 8389599349) (lf 1080966174076698682))) (node (node (node (lf 1335443) (lf 102266124582956) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1130491477466808342) (lf 97318390243469) (lf 97318390243469)) (lf 16577716375) (lf 3211529)) (node (node (lf 5301985295) (lf 1116991671688265780) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424645268) (lf 124806381666352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1859779) (lf 3490125)) (node (node (lf 3825410069) (lf 14630551642) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 8191029986742780477454) (lf 1564735) (lf 1564735)) (lf 8523751535) (lf 3506559)) (node (node (lf 11208532131) (lf 9371981937213971415130) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697860) (lf 855771896305139744) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1135043461982617780) (lf 1106020))) (node (node (node (lf 581639) (lf 12482723886) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 1130525562596212762) (lf 62125695672361) (lf 62125695672361)) (lf 2040025) (lf 3293461)) (node (node (lf 5436219409) (lf 7822338321638029361206) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 124807186972732) (lf 66524279136309) (lf 66524279136309)) (lf 16644882600) (lf 3227993)) (node (node (lf 50031738707979) (lf 138554572243056) (lf 50031738707979) (lf 50031738707979)) (node (lf 17047216310) (lf 7010591488410552565774) (lf 17047216310) (lf 17047216310)) (lf 132507191877809) (lf 1080958477495304236)) (node (node (lf 810742502202318980) (lf 1022401787203895308) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101553901283135817486237712) (lf 936845485690978352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2039929) (lf 112159112151116))) (node (node (node (lf 1384581) (lf 1080980466318344238) (lf 1384581) (lf 1384581)) (node (lf 12282405043) (lf 124805307924512) (lf 12282405043) (lf 12282405043)) (lf 1126021967331868826) (lf 3440941)) (node (node (lf 5570207763) (lf 9298077849736501100602) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1130517868967493702) (lf 1531963) (lf 1531963)) (lf 2056429) (lf 3408231)) (node (node (lf 12684894349) (lf 9298239989218691383372) (lf 12684894349) (lf 12684894349)) (node (lf 56630151028807) (lf 7010510426915794632724) (lf 56630151028807) (lf 56630151028807)) (lf 2056437) (lf 98964972798004)) (node (node (lf 3825541157) (lf 1130488178395004942) (lf 3825541157) (lf 3825541157)) (node (lf 14295916739) (lf 8191246189211708604484) (lf 14295916739) (lf 14295916739)) (lf 2056379) (lf 981901275925528660)))) (node (node (node (node (lf 548883) (lf 1135039056419192944) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 1022408384810631188) (lf 12550758539) (lf 12550758539)) (lf 1098997070630109332) (lf 9408965512754617893054)) (node (node (lf 9887652990688889487364) (lf 136351522422836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 1022424878693253158) (lf 101716973740197) (lf 101716973740197)) (lf 14966988961) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 15435874382) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 7674638245168773726220) (lf 68723570860085) (lf 68723570860085)) (lf 7315693613) (lf 3219847)) (node (node (lf 6375563279) (lf 1117009263874310228) (lf 6375563279) (lf 6375563279)) (node (lf 1679437) (lf 8191183113528157863958) (lf 1679437) (lf 1679437)) (lf 8389566565) (lf 13691314252))) (node (node (node (lf 106501) (lf 119858310889516) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 1022431474689376278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1108004269683425430) (lf 3326217)) (node (node (lf 9664848006) (lf 102266795671606) (lf 9664848006) (lf 9664848006)) (node (lf 93696104730989123407855654) (lf 1130507972423172152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13134568224772871192612) (lf 3457359)) (node (node (lf 5973155865) (lf 138553095848026) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 6493974567954688507918) (lf 4228341807) (lf 4228341807)) (lf 7449927759) (lf 1105925)) (node (node (lf 55528357437477) (lf 9298276025712291807322) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 6936723459416915230756) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800679) (lf 16107217008))) (node (node (node (lf 1630343) (lf 14227767342) (lf 1630343) (lf 1630343)) (node (lf 132503030833297) (lf 1022418281220735008) (lf 132503030833297) (lf 132503030833297)) (lf 14564368537) (lf 3408159)) (node (node (lf 14026940559) (lf 9372080996614564446262) (lf 14026940559) (lf 14026940559)) (node (lf 101717107974313) (lf 1130511271360757822) (lf 101717107974313) (lf 101717107974313)) (lf 893003) (lf 3473755)) (node (node (lf 14698111115) (lf 139654889193596) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 7010609502809062080526) (lf 14161600707) (lf 14161600707)) (lf 1085498367919390896) (lf 1089582)) (node (node (lf 88858040197222780681601030) (lf 1022408384273760268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948557) (lf 7969849224932702535736) (lf 16174948557) (lf 16174948557)) (lf 16712130745) (lf 112159112331340))) (node (node (node (lf 756688309946728580) (lf 1135039055815114798) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 12550856883) (lf 1022408385884373028) (lf 12550856883) (lf 12550856883)) (lf 51133398294605) (lf 3440943)) (node (node (lf 12013723795) (lf 9298140900131284402234) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 138001997594694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2056431) (lf 3359083)) (node (node (lf 103364831690892) (lf 9372081008709192351820) (lf 103364831690892) (lf 103364831690892)) (node (lf 4899528773) (lf 7969822183543728963604) (lf 4899528773) (lf 4899528773)) (lf 2056439) (lf 1144013270325116980)) (node (node (lf 12416524455) (lf 1022413881966198798) (lf 12416524455) (lf 12416524455)) (node (lf 1728659) (lf 972886377337913414) (lf 1728659) (lf 1728659)) (lf 8389369917) (lf 1135023663390621780)))) (node (node (node (node (lf 1335429) (lf 810742494416715820) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1022420479438716948) (lf 26941055082509) (lf 26941055082509)) (lf 14967054547) (lf 8389599345)) (node (node (lf 11610988683) (lf 1080962874132250676) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025317) (lf 1022418282294476848) (lf 134702591025317) (lf 134702591025317)) (lf 14899937440) (lf 3522875)) (node (node (lf 12282175639) (lf 17046683726) (lf 12282175639) (lf 12282175639)) (node (lf 12685107381) (lf 7674512145478718750734) (lf 12685107381) (lf 12685107381)) (lf 16980517101) (lf 3441021)) (node (node (lf 10551960982613844508686) (lf 9372026969911710318676) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 51132727140421) (lf 882787996511272982) (lf 51132727140421) (lf 51132727140421)) (lf 7852564533) (lf 14228168788))) (node (node (node (lf 1155205) (lf 138550008840236) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 1130491477735243802) (lf 26941189316623) (lf 26941189316623)) (lf 66526426865689) (lf 3260685)) (node (node (lf 2214731791) (lf 116560447045686) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091751) (lf 124806918537272) (lf 105015777091751) (lf 105015777091751)) (lf 15503777959) (lf 3211601)) (node (node (lf 14563877015) (lf 16643981412) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 8191075022739054264334) (lf 69823216672815) (lf 69823216672815)) (lf 7449731119) (lf 11543085061)) (node (node (lf 88255274414891845003001860) (lf 1144052852273938532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232238784527) (lf 7231916400593078714404) (lf 52232238784527) (lf 52232238784527)) (lf 16712130791) (lf 16644104312))) (node (node (node (lf 598057) (lf 16643981358) (lf 598057) (lf 598057)) (node (lf 131953275011216) (lf 1022424878290599968) (lf 131953275011216) (lf 131953275011216)) (lf 52232909905995) (lf 3244321)) (node (node (lf 11879587985) (lf 119859250413626) (lf 11879587985) (lf 11879587985)) (node (lf 136901614297241) (lf 1022431477776384068) (lf 136901614297241) (lf 136901614297241)) (lf 909387) (lf 3318163)) (node (node (lf 10805797013) (lf 1135019264605536332) (lf 10805797013) (lf 10805797013)) (node (lf 55531042054213) (lf 855762000700489742) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 136348368306222)) (node (node (lf 1035920284480454790) (lf 1130511268005314572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131955422757008) (lf 972878680756518968) (lf 131955422757008) (lf 131955422757008)) (lf 2056315) (lf 1135019265209892940))) (node (node (node (lf 1812062219) (lf 1144052852273938478) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 1130506871569350692) (lf 12550824083) (lf 12550824083)) (lf 1567320846287667276) (lf 3260721)) (node (node (lf 7748434236364146507923) (lf 9372080998813587701818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 124808529150032) (lf 105016045559963) (lf 105016045559963)) (lf 1859755) (lf 3506539)) (node (node (lf 2214813711) (lf 1035947767908483150) (lf 2214813711) (lf 2214813711)) (node (lf 5973286981) (lf 846758099980615700) (lf 5973286981) (lf 5973286981)) (lf 2056419) (lf 12214919222)) (node (node (lf 1384613) (lf 1022424877082640398) (lf 1384613) (lf 1384613)) (lf 48933972369429) (lf 139105000128700) (lf 1080983766262743130)))) (node (node (node (node (lf 1597575) (lf 810742496161595436) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 1022431474555158548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564253847) (lf 3514795)) (node (node (lf 13758734477) (lf 9150539922645040398388) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 1130511270421233712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859683) (lf 3342661)) (node (node (lf 1677910037) (lf 131955623329876) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 6493929531958414721038) (lf 12685058221) (lf 12685058221)) (lf 16980484269) (lf 3383707)) (node (node (lf 1319065) (lf 1035947767908565082) (lf 1319065) (lf 1319065)) (node (lf 59928551661581) (lf 8191147090228696973344) (lf 59928551661581) (lf 59928551661581)) (lf 16712114357) (lf 14630838362))) (node (node (node (lf 1105927) (lf 12080021550) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1022425977399590938) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12691900403601361141784) (lf 3178773)) (node (node (lf 3288473613) (lf 131953610063926) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1022425979681292348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711999657) (lf 3424597)) (node (node (lf 14563942553) (lf 136354877866086) (lf 14563942553) (lf 14563942553)) (node (lf 12819316918) (lf 8191102044336818536462) (lf 12819316918) (lf 12819316918)) (lf 1974385) (lf 954857687928700972)) (node (node (lf 99517413531813) (lf 124807724097604) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644899552838074382) (lf 7010591501604692099110) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2089207) (lf 16912539772))) (node (node (node (lf 1253511) (lf 1117004865827602478) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 1022431475360464928) (lf 3691421747) (lf 3691421747)) (lf 104576584816600607743361050) (lf 3260709)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (node (lf 1116994424628740264) (lf 107760394666052) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 614443) (lf 3424613)) (node (node (lf 12684845205) (lf 9298113888429124780108) (lf 12684845205) (lf 12684845205)) (node (lf 116561454579844) (lf 882783598464761870) (lf 116561454579844) (lf 116561454579844)) (lf 811059) (lf 12080685108)) (node (node (lf 1384489) (lf 1022435872064864268) (lf 1384489) (lf 1384489)) (node (lf 6107586627) (lf 972880879779774524) (lf 6107586627) (lf 6107586627)) (lf 1007675) (lf 131950321729614))) (node (node (node (lf 13624254603) (lf 8855274923874838855732) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1022425978070679588) (lf 33538930286613) (lf 33538930286613)) (lf 8523604059) (lf 3473717)) (node (node (lf 10182981059645083369476) (lf 13691027532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 7010402336126691033100) (lf 105015911211163) (lf 105015911211163)) (lf 9224444023323630321834) (lf 3359091)) (node (node (lf 4228128791) (lf 1135039055815114830) (lf 4228128791) (lf 4228128791)) (node (lf 6107537483) (lf 8191048005539336503318) (lf 6107537483) (lf 6107537483)) (lf 1859763) (lf 12483338298)) (node (node (lf 1400875) (lf 1130522263255973902) (lf 1400875) (lf 1400875)) (lf 51132995510293) (lf 8523735103) (lf 126452763508836))))) (node (node (node (node (node (lf 155659) (lf 1135033558861054054) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 1022405086275698708) (lf 12550774955) (lf 12550774955)) (lf 119311307415701) (lf 1148555360443678910)) (node (node (lf 13624369291) (lf 12080414772) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 1022418281623388198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587355) (lf 3277113)) (node (node (lf 12147957909) (lf 14227767374) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 7010438364923710062604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584194605) (lf 3449251)) (node (node (lf 4228079639) (lf 9150566961834990714964) (lf 4228079639) (lf 4228079639)) (node (lf 14698504387) (lf 8191075027137100775446) (lf 14698504387) (lf 14698504387)) (lf 8121131109) (lf 1135009369605242938))) (node (node (node (lf 1597587) (lf 112161729380396) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 1022407285433204758) (lf 103915728511117) (lf 103915728511117)) (lf 1108007568621060294) (lf 3227913)) (node (node (lf 81605370723237347941498886) (lf 1144013269855141940) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499191) (lf 138000521199664) (lf 1499191) (lf 1499191)) (lf 1859747) (lf 3359055)) (node (node (lf 5972893717) (lf 126458467762266) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 5903651735997144842254) (lf 34638576148527) (lf 34638576148527)) (lf 7584211023) (lf 3539327)) (node (node (lf 12013838499) (lf 9150666044325327929434) (lf 12013838499) (lf 12013838499)) (node (lf 936861435992506508) (lf 882793494069411872) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523817079) (lf 15436128358))) (node (node (node (lf 1171591) (lf 1080966172666970158) (lf 1171591) (lf 1171591)) (node (lf 11216124826914795094032) (lf 1022407286104293408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1777817) (lf 3162391)) (node (node (lf 9731956877) (lf 1135007169977630774) (lf 9731956877) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 138001326506044) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 136355549855912) (lf 3359067)) (node (node (lf 12550627475) (lf 139654083887216) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 7674674275065304383502) (lf 13356277955) (lf 13356277955)) (lf 16175177937) (lf 1135001673023848492)) (node (node (lf 56628003282983) (lf 1022405085738827788) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396716465226540220432) (lf 972874282710007856) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147481) (lf 954875280114745420))) (node (node (node (lf 1253521) (lf 1117009263874179118) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 137999447457824) (lf 12550840499) (lf 12550840499)) (lf 1126021967331803290) (lf 3457325)) (node (node (lf 10134659219) (lf 1135009369000886330) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 1022435875957178438) (lf 33539064422427) (lf 33539064422427)) (lf 1941707) (lf 3424615)) (node (node (lf 12684796045) (lf 9372026965513663807564) (lf 12684796045) (lf 12684796045)) (node (lf 56630151012419) (lf 7231871355800711905300) (lf 56630151012419) (lf 56630151012419)) (lf 2007267) (lf 1080962875541815348)) (node (node (lf 3825606697) (lf 1022405085873045518) (lf 3825606697) (lf 3825606697)) (node (lf 14295916691) (lf 8191291225207982391364) (lf 14295916691) (lf 14295916691)) (lf 2072701) (lf 116557158842452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046255673950320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1022413882368851988) (lf 1417261) (lf 1417261)) (lf 9002984002601856041108) (lf 8523849849)) (node (node (lf 9887797105876965343236) (lf 138550545711156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447589) (lf 1022431475763118118) (lf 103916265447589) (lf 103916265447589)) (lf 14564335777) (lf 3440955)) (node (node (lf 1237015) (lf 16107044942) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 792710506405560332) (lf 68723570860077) (lf 68723570860077)) (lf 8389501005) (lf 3375485)) (node (node (lf 6375858203) (lf 1135023662652227668) (lf 6375858203) (lf 6375858203)) (node (lf 51132458688581) (lf 7010609507207108591638) (lf 51132458688581) (lf 51132458688581)) (lf 8389566549) (lf 638981))) (node (node (node (lf 172037) (lf 11543543852) (lf 172037) (lf 172037)) (node (lf 8707709976289488486540) (lf 1130517865746268182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108007568620961942) (lf 3178765)) (node (node (lf 9597698182) (lf 9297996782744185028662) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407855638) (lf 1022424879901212728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 107598678076771388835266596) (lf 3490127)) (node (node (lf 10268893333) (lf 139652607492186) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 6789122473134578204686) (lf 69823216705583) (lf 69823216705583)) (lf 7449927727) (lf 94566925844524)) (node (node (lf 55528894341157) (lf 9372081016405773746266) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027648652) (lf 7010510435711887654948) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523800631) (lf 16107233392))) (node (node (node (lf 598023) (lf 14630469678) (lf 598023) (lf 598023)) (node (lf 97318323159184) (lf 1022420480244023328) (lf 97318323159184) (lf 97318323159184)) (lf 136903762026649) (lf 3490079)) (node (node (lf 10805715085) (lf 112162668904506) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974297) (lf 1130517868430622782) (lf 101717107974297) (lf 101717107974297)) (lf 892971) (lf 3490139)) (node (node (lf 14698373275) (lf 954875276826361932) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 846754801445732366) (lf 14161633475) (lf 14161633475)) (lf 958563) (lf 1105966)) (node (node (lf 100616656707747) (lf 1022413881831981068) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027432081) (lf 855785090444673080) (lf 14027432081) (lf 14027432081)) (lf 16712114361) (lf 1035940073407561804))) (node (node (node (lf 1138699) (lf 1144046255204073518) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 1022413883442593828) (lf 12282388643) (lf 12282388643)) (lf 68725718605909) (lf 3457327)) (node (node (lf 14161207443) (lf 9298194943326812946490) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 1022439174492110918) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1958091) (lf 3391851)) (node (node (lf 103364428988556) (lf 981901273039798350) (lf 103364428988556) (lf 103364428988556)) (node (lf 5436416071) (lf 828743701471100948) (lf 5436416071) (lf 5436416071)) (lf 2023651) (lf 1144013269854748679)) (node (node (lf 1384615) (lf 1130504671069667342) (lf 1384615) (lf 1384615)) (lf 14698569923) (lf 114852565098911132447113276) (lf 1144030862511161428)))) (node (node (node (node (lf 1597573) (lf 11543101484) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1022424877485293588) (lf 33538393350157) (lf 33538393350157)) (lf 14564352151) (lf 211114689233008)) (node (node (lf 13758472331) (lf 1135006070466002996) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 1130507971886301232) (lf 134702591025301) (lf 134702591025301)) (lf 14899871904) (lf 3350935)) (node (node (lf 12282159251) (lf 119860995244116) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021045) (lf 666610816350584846) (lf 139100906021045) (lf 139100906021045)) (lf 16175177933) (lf 3473789)) (node (node (lf 10551960982613441822734) (lf 9298276022413756923988) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 44535388872717) (lf 999881586957320214) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461) (lf 14228185172))) (node (node (node (lf 1220741) (lf 139649520484396) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 1022407285701640218) (lf 34637770711055) (lf 34637770711055)) (lf 1549287205720621080) (lf 3326221)) (node (node (lf 3288473615) (lf 119858981978166) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091735) (lf 1022421581634715708) (lf 105015777091735) (lf 105015777091735)) (lf 9076870067985174806694) (lf 3244369)) (node (node (lf 12416393365) (lf 16912449636) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 6936714440123032567822) (lf 8523341879) (lf 8523341879)) (lf 16175194343) (lf 11543814188)) (node (node (lf 95119098552483) (lf 9298276037806919712880) (lf 95119098552483) (lf 95119098552483)) (node (lf 52232104501263) (lf 792723700545093668) (lf 52232104501263) (lf 52232104501263)) (lf 2040055) (lf 16912449541))) (node (node (node (lf 79791760605869320014184452) (lf 16912449582) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131953274978448) (lf 1130511269347491872) (lf 131953274978448) (lf 131953274978448)) (lf 104576584825608357357961290) (lf 3277089)) (node (node (lf 14027071633) (lf 12483067962) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 1022435875822960708) (lf 136901614280873) (lf 136901614280873)) (lf 909355) (lf 3514795)) (node (node (lf 10805797005) (lf 954875277900152908) (lf 10805797005) (lf 10805797005)) (node (lf 55531042086981) (lf 8191210130727875624974) (lf 55531042086981) (lf 55531042086981)) (lf 974931) (lf 139646903238702)) (node (node (lf 8486322021408760414342) (lf 1022425976460066828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 8191210156016643063868) (lf 1728595) (lf 1728595)) (lf 1024123) (lf 1135019265344110668))) (node (node (node (lf 9597722763) (lf 100067638165556) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1130507971080994852) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3309873)) (node (node (lf 1220629) (lf 13690847308) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1022439175163199568) (lf 103916399648939) (lf 103916399648939)) (lf 2056395) (lf 3539307)) (node (node (lf 4228128795) (lf 1117012562409111630) (lf 4228128795) (lf 4228128795)) (node (lf 5973352521) (lf 882786896999645204) (lf 5973352521) (lf 5973352521)) (lf 2056403) (lf 100064618463286)) (node (node (lf 12416589993) (lf 1022431474152505358) (lf 12416589993) (lf 12416589993)) (lf 51133264076869) (lf 139105000063164) (lf 1117012563281772634)))) (node (node (node (node (lf 1204363) (lf 7822230229749414133804) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 124804502618132) (lf 103915728511147) (lf 103915728511147)) (lf 16577667223) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 9298113875234985246772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 1022431476434206768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 827491) (lf 3375437)) (node (node (lf 2214797335) (lf 136353669906516) (lf 2214797335) (lf 2214797335)) (node (lf 16980091061) (lf 6789077437138304417806) (lf 16980091061) (lf 16980091061)) (lf 15906480301) (lf 3408255)) (node (node (lf 1319057) (lf 1135026961187111002) (lf 1319057) (lf 1319057)) (node (lf 100344827939109294114947140) (lf 828750298540867616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980549845) (lf 819205))) (node (node (node (lf 122887) (lf 1080962874132037678) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 1022431474957811738) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1777877) (lf 3195157)) (node (node (lf 5435957261) (lf 136351656640566) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1022431477239513148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16712081577) (lf 3473749)) (node (node (lf 14564139161) (lf 138553901154406) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044470) (lf 7674638246268285353998) (lf 139650796044470) (lf 139650796044470)) (lf 7584210993) (lf 981879285692973100)) (node (node (lf 774711505958748292) (lf 1022395190134030348) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1712209) (lf 882796792604295206) (lf 1712209) (lf 1712209)) (lf 17114783927) (lf 17046683653))) (node (node (node (lf 1384583) (lf 1135019264605519918) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1130517866417356832) (lf 3959857203) (lf 3959857203)) (lf 104576584825607806998102042) (lf 3211559)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424628740248) (lf 138001863376964) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 12684845197) (lf 9150566957436944203852) (lf 12684845197) (lf 12684845197)) (node (lf 954875284410613892) (lf 8191237152325639897102) (lf 954875284410613892) (lf 954875284410613892)) (lf 679987) (lf 12080701492)) (node (node (lf 2751782949) (lf 124803965747212) (lf 2751782949) (lf 2751782949)) (node (lf 6107586579) (lf 8191237178713918963774) (lf 6107586579) (lf 6107586579)) (lf 2072827) (lf 136348368306254))) (node (node (node (lf 10403045515) (lf 112162266251316) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 1022431475628900388) (lf 31339638464533) (lf 31339638464533)) (lf 8523604047) (lf 3408183)) (node (node (lf 10182981059645284720644) (lf 131955086458956) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227824150620029098) (lf 7305550241306580729868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941613) (lf 3391859)) (node (node (lf 6375612439) (lf 1135043453861691470) (lf 6375612439) (lf 6375612439)) (node (lf 6107553867) (lf 6493974572352735019030) (lf 6107553867) (lf 6107553867)) (lf 1728691) (lf 12483354682)) (node (node (lf 3154485291) (lf 124804099964942) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632900) (lf 8523604031) (lf 131950321729636))))) (node (node (node (node (node (lf 548875) (lf 1144040758115811430) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 1130491477332590612) (lf 11611234443) (lf 11611234443)) (lf 1098997070630109380) (lf 1148555360443547838)) (node (node (lf 7453250302387237781643) (lf 126455917625396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 1022421580158320678) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14967054545) (lf 3309881)) (node (node (lf 14295441557) (lf 14630469710) (lf 14295441557) (lf 14295441557)) (node (lf 1548349) (lf 7231871351402665394188) (lf 1548349) (lf 1548349)) (lf 8389501029) (lf 3473785)) (node (node (lf 6375563287) (lf 9298140914424935563348) (lf 6375563287) (lf 6375563287)) (node (lf 14698504331) (lf 8191147084731138834454) (lf 14698504331) (lf 14698504331)) (lf 8121131093) (lf 13690830853))) (node (node (node (lf 1597603) (lf 11543363628) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 1022424877619511318) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 999917878626533526) (lf 3260681)) (node (node (lf 79174434898054) (lf 8855473082258443518004) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638441930791) (lf 1022420481854636088) (lf 34638441930791) (lf 34638441930791)) (lf 13134604257418382426180) (lf 3408207)) (node (node (lf 3825475609) (lf 131956025983066) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 7010456380421731205134) (lf 4228341815) (lf 4228341815)) (lf 7584210991) (lf 3277185)) (node (node (lf 8338730055520019054755) (lf 9298239996915272777818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 972865486616985632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147495) (lf 15436144742))) (node (node (node (lf 1237127) (lf 13690830894) (lf 1237127) (lf 1237127)) (node (lf 11216124826914660876304) (lf 1022408385615937568) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 16711884953) (lf 3211543)) (node (node (lf 10805715087) (lf 9298140897932261146678) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 1022439173821022268) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16644964520) (lf 3391835)) (node (node (lf 14698111123) (lf 138555109113976) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 828740402936217614) (lf 13624713411) (lf 13624713411)) (lf 132507057660081) (lf 1144008872278605868)) (node (node (lf 56628540153895) (lf 1130491476795719692) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396716465226540187664) (lf 7010609525898806263864) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8120901689) (lf 954875276826345479))) (node (node (node (lf 1384593) (lf 1080983764853276718) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 1022439171941974048) (lf 12148170915) (lf 12148170915)) (lf 1126020317460381850) (lf 3522861)) (node (node (lf 10403094675) (lf 9150539925943575281722) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1130522267014070342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1941675) (lf 3457383)) (node (node (lf 87971266199692) (lf 9298276018015710412876) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503777987) (lf 792714904452071444) (lf 15503777987) (lf 15503777987)) (lf 2007251) (lf 1116991672560844852)) (node (node (lf 11342766245) (lf 1130491476929937422) (lf 11342766245) (lf 11342766245)) (node (lf 1794259) (lf 972885277826285636) (lf 1794259) (lf 1794259)) (lf 8389566525) (lf 1035944471454072916)))) (node (node (node (node (lf 1138821) (lf 1144052852743716988) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 1130500273425743892) (lf 24741897609229) (lf 24741897609229)) (lf 1098995421161226388) (lf 8523849841)) (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702859493557) (lf 1022435873809694758) (lf 134702859493557) (lf 134702859493557)) (lf 14899937488) (lf 3473723)) (node (node (lf 10256632912558071889926) (lf 16643981390) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570810925) (lf 7231979437793722482700) (lf 68723570810925) (lf 68723570810925)) (lf 8389500973) (lf 3391869)) (node (node (lf 4228046863) (lf 9150666041026793046100) (lf 4228046863) (lf 4228046863)) (node (lf 42336231399437) (lf 7231979443291280621590) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517) (lf 1089614))) (node (node (node (lf 303109) (lf 131952938975276) (lf 303109) (lf 303109)) (node (lf 8707709974640019669132) (lf 1022435872735952918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1108007568218308758) (lf 3195149)) (node (node (lf 1187857) (lf 112162400469046) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1022435875017654328) (lf 101717107957927) (lf 101717107957927)) (lf 13208400242012121219142) (lf 3539279)) (node (node (lf 10805780631) (lf 15435874404) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 7010483402019495477262) (lf 8523341883) (lf 8523341883)) (lf 8523735119) (lf 810742499852582956)) (node (node (lf 88253503491431971867082756) (lf 1135033558256894052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232238784583) (lf 7231871364596804927524) (lf 52232238784583) (lf 52232238784583)) (lf 7986798647) (lf 16643981317))) (node (node (node (lf 335889) (lf 819246) (lf 335889) (lf 335889)) (node (lf 131953275011240) (lf 1130506871300915232) (lf 131953275011240) (lf 131953275011240)) (lf 16711884953) (lf 3522847)) (node (node (lf 11879456909) (lf 12482887738) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297269) (lf 1130522266477199422) (lf 136901614297269) (lf 136901614297269)) (lf 909411) (lf 3539291)) (node (node (lf 120409073868939) (lf 1080976068271784012) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 8191201123528620867598) (lf 1613893) (lf 1613893)) (lf 958547) (lf 8926298158)) (node (node (lf 127005875298467) (lf 1130507969470382092) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178579089) (lf 7969876246530466807864) (lf 132505178579089) (lf 132505178579089)) (lf 16711884985) (lf 1117004866700378188))) (node (node (node (lf 1006739467) (lf 1135043453861691438) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 1022418281489170468) (lf 12282388627) (lf 12282388627)) (lf 68725718605901) (lf 3522863)) (node (node (lf 12013756563) (lf 9372026955618059157562) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 1022435876628267088) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1958059) (lf 3441003)) (node (node (lf 103364831641740) (lf 1117009263874179150) (lf 103364831641740) (lf 103364831641740)) (node (lf 5973286983) (lf 7231970434992514236436) (lf 5973286983) (lf 5973286983)) (lf 2023635) (lf 12214255621)) (node (node (lf 11879653541) (lf 855762001170251790) (lf 11879653541) (lf 11879653541)) (lf 14698569875) (lf 139105000128748) (lf 119855693725786)))) (node (node (node (node (lf 1138823) (lf 98967589650476) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 1130511268542185492) (lf 33538124849165) (lf 33538124849165)) (lf 16577716441) (lf 3260675)) (node (node (lf 11611021453) (lf 1144013269854961716) (lf 11611021453) (lf 11611021453)) (node (lf 103915996881045) (lf 1022424879364341808) (lf 103915996881045) (lf 103915996881045)) (lf 122060287901856) (lf 3547567)) (node (node (lf 819738705199775878) (lf 14227898452) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107373) (lf 5682272792713718054926) (lf 12685107373) (lf 12685107373)) (lf 16175177901) (lf 3506557)) (node (node (lf 1318945) (lf 9372062998708729348180) (lf 1318945) (lf 1318945)) (node (lf 51132727140365) (lf 7010483408616565243930) (lf 51132727140365) (lf 51132727140365)) (lf 16980582645) (lf 14630469637))) (node (node (node (lf 1351813) (lf 7822338316140471222316) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 1022420479841370138) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12691900403601361141784) (lf 3162383)) (node (node (lf 5435957263) (lf 12214632502) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669479) (lf 1130507972691607612) (lf 135802102669479) (lf 135802102669479)) (lf 16712081639) (lf 3260753)) (node (node (lf 14563877013) (lf 17046683748) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 7674584203072756809742) (lf 8523341871) (lf 8523341871)) (lf 17114734831) (lf 11543830572)) (node (node (lf 99517145063587) (lf 9372081028500401651824) (lf 99517145063587) (lf 99517145063587)) (node (lf 100949364644900102929465414) (lf 882795693092667428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712130743) (lf 16912523388))) (node (node (node (lf 1106053) (lf 17046683694) (lf 1106053) (lf 1106053)) (node (lf 1080961228892078224) (lf 1022425977802244128) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 104576584825608357357961242) (lf 3293473)) (node (node (lf 14027202705) (lf 126456320278586) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 1130522266879852612) (lf 136901614280857) (lf 136901614280857)) (lf 811083) (lf 3375461)) (node (node (lf 12684894363) (lf 8486457149184428113996) (lf 12684894363) (lf 12684894363)) (node (lf 97926090784102505085681668) (lf 7305793436785970806798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974899) (lf 139647037456430)) (node (node (lf 1035927981128999046) (lf 1130512367516958732) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107603027) (lf 7969876248729490063420) (lf 6107603027) (lf 6107603027)) (lf 1040507) (lf 1144026464464650316))) (node (node (node (lf 10403029131) (lf 102266661453876) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 1022424878559035428) (lf 33538661834773) (lf 33538661834773)) (lf 69825364451407) (lf 3375413)) (node (node (lf 10182836929063844724740) (lf 116561923440716) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 1130525566220091472) (lf 103916399648923) (lf 103916399648923)) (lf 2056363) (lf 3285391)) (node (node (lf 6375612443) (lf 1135026961187029070) (lf 6375612443) (lf 6375612443)) (node (lf 1663051) (lf 5903651740395191353366) (lf 1663051) (lf 1663051)) (lf 2056371) (lf 1144014369970962486)) (node (node (lf 1450153) (lf 1130517865209397262) (lf 1450153) (lf 1450153)) (lf 51133264076821) (lf 1139548161054703804) (lf 1135026961791287386)))) (node (node (node (node (lf 1335435) (lf 8043591158634331406380) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 1130488178931875862) (lf 103915460059277) (lf 103915460059277)) (lf 14967005335) (lf 3383707)) (node (node (lf 1171471) (lf 9371900851529957670964) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 1130522265537675312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843875) (lf 3440973)) (node (node (lf 5972893719) (lf 138552693194836) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 7010438366023221690382) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 3441023)) (node (node (lf 2617548835) (lf 1144034160576069722) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939107644646129676) (lf 8191183119025716002848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980549813) (lf 1089636))) (node (node (node (lf 188423) (lf 1144013269854748718) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1130517866014703642) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 3227925)) (node (node (lf 3288604689) (lf 138550679928886) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 1130517868296405052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16644964582) (lf 3490133)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (node (lf 139650796044470) (lf 792711605917188110) (lf 139650796044470) (lf 139650796044470)) (lf 7583965233) (lf 94566926286892)) (node (node (lf 810740302977712260) (lf 1130481581190922252) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62127843434573) (lf 7674728336952530599984) (lf 62127843434573) (lf 62127843434573)) (lf 2023655) (lf 17046741118))) (node (node (node (lf 1187973) (lf 131948912164910) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 1022435873407041568) (lf 3959873587) (lf 3959873587)) (lf 122610245001371) (lf 3227943)) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424628641944) (lf 1022439174357893188) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1958125) (lf 3506533)) (node (node (lf 10805747853) (lf 9298140910026889052236) (lf 10805747853) (lf 10805747853)) (node (lf 116561924366468) (lf 999877188910809102) (lf 116561924366468) (lf 116561924366468)) (lf 111830139851395718072385586) (lf 918833288956182580)) (node (node (lf 3288670247) (lf 1022399588314824718) (lf 3288670247) (lf 3288670247)) (node (lf 1745107) (lf 7674737355146901635140) (lf 1745107) (lf 1745107)) (lf 2089211) (lf 138547391594574))) (node (node (node (lf 11476787339) (lf 12080234548) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 1022435873675477028) (lf 33538661720085) (lf 33538661720085)) (lf 1827035) (lf 3424567)) (node (node (lf 10268876947) (lf 136353133035596) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029082) (lf 7674485122781442850828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7584194661) (lf 3424627)) (node (node (lf 4228128783) (lf 1144052852273938510) (lf 4228128783) (lf 4228128783)) (node (lf 13758980291) (lf 6789122477532624715798) (lf 13758980291) (lf 13758980291)) (lf 9224480056518695862450) (lf 918836587491065914)) (node (node (lf 3959791659) (lf 137998239498254) (lf 3959791659) (lf 3959791659)) (lf 102762974726248130400632852) (lf 69826975227999) (lf 139646903238756))))))
set_option maxRecDepth 524288 in
private def p20633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317c2574811897a12dc2b585630ba229cc2f18811059e23743dd8855127a22fc1968a0e9023204453ac7bb00d520462f1824b038623742f1832110662234184881094e7177c4a54811835a29ca3fcc6b30c5f1c2c31747eb86822aaa3eac34105751e86064806a8ee704ec24bc0d300d5114e3fc881100360f2c24384490faa0d643f087eb06aa11dc2358be8846f1e9c2ef87c10b5614a42f0879b0bc61df42e9874d065a08040e282cf0eba0c2c12e82e70d1e1a3434986f90e0a1a5c37886ff0e4a13742af84530c0107162ef87c10bc61df43a6832d067a1dcc0e48a88836312f453a81b1156e24d42f18ac5153e12dc2a48ac1157e0dd411f85df0ba6178c3cf893711aa1e843ce8cb3125e02bc12580d3092e14a42d5882d149e213c23a81ff02520cb411b8199038a3212562ccb904962b1255bca7509d62ada562c8d5061a20b255bccb70a952a9606a806a953f17844918449122e11b45624a95812e08b253ac1b1126a29d416985df0bc60cf465e8ab7184e0c2c46a4a758ad6158c22785d093030f442a547f18fe21fbc03541b18ac615ac0d888b7888617420d8c5df09d607e425b85cf036226040cb8cb70a9622dc49b4a0f8392273a45bc23f196e174c2f1879f11aa24bc24b8cb30a5216ac23a824b109e0c84100832d059e08dc0e488b6930326040d881f909d6178c65b83210a960b3c2ef85e30f3e32f465980d3152926060d881f909d632dc2a5824b197106c64c085cf096e07e42ef85e30a76016c08c82d702720b4c190820d036232f45078a75152b0cf45284a75817e091c33a81990da6195a4e7c5df0bc60cf465d41b1841a177c2f18549044a088419e81d7197a2b3c5448041159a273c53a8375005602f40cf8055036219643114a0f8bc60b4c2ef8cbd141d26060fc89350bbe13ac2f18cb50a9632dc1698cbd1302077c507c33d152926060fc8cb7026a173c183898103c212dc16085df0bc6235449b892f184e127c29485ab0b1e097414184b1192619ea4c0c5e10aea158c5078a9f08162a941fb8980997b177c2f188d5126e0ca445b4cbb83ae2a2265bc79f07a232ca65ac5cf096e07e42ef85e30a9232dc19082cf05ae24dc11f879f1966034c65a4cb7847e092c65b8cb98f3e32ca65bc5df02720b4c49b8cb58ba6178c46a892f116e213c24b85290b560ca40e3820108ea08da659c7a300d526064c0846f07962552657ccaf0c4932c61ba812908760f243618caf8e061ad2656c24b00d520063ff880100d532ae2ef85e3068132a61e8806a994f0bac650845c882307840d744098812159c208434b86960d142034bfd862e2ff2652c27304e23182651c5d904be0504603845719431a4c34b86ce993f177c2dc85390c0931462f08c50993b17746284c9b8daa1ab264cc0d700d5325e34b8692992b1a04649c6f90dcd315e2ed832918ad324660c870c8d4b1c6c3524c8f819202a2646c4f10af2119a645c3190bc617d2644c1f505c1321e135834298c7178c5f6830317de09c41398c62982b178c2f985f50ad23052642c6550c4f189c02a4bed8bc613e4104820b17d9320e38186828d0f1b4c34344b38966130a640c6f109b931fe29b86028e1f17cc2b384608c3318643874c7b8a3a31ea63ec205062e31ee04d822c98f31c6c3624c778b3a17ca63ac3190bc63022304c5370c111a1602a8685059110b60518b5e87cb0f8c1f2802884a707dc126424f84a6019c1274427885a15bc2134c738b76180a638c4a1094a074a637c6c50dd611542ac84dc8c3f187c37584dc98db17b4635c4dd0e1a1c6c3754c6983d20932366c6cd17e2308230dc61b0d99319e04d822e98cb1c443634c63870e0e140144c6187060dfc0144c17982e1b1a078c085069a03c40144c5f98b21c7a62ec4a3094a00a262dc7150d431be4350466f87ae11ac22a461d8c3a19ba335c4b10cd6316638286e485bb0b7426e42378c02312c11b4c5784be0b9a62ac20104be0bba629c133022d31462ce85ee989f1b1438d869c989b1b1438d870c8cdb1be43364c4b8cda1be43904c4981ca042a623c04903a11a1634286278dee189a622c34506d10a8e01b81e7034606fa14cc2990ad20a8a621c3e708c5310613282fc987f15c42be8424882f122c2a544138826105c2bf4c3d806a04d40354c3b834606f261cc1f3098530de2518358986b07a40f38228800f178c10284fa8003001c00083f906ad30ce02481eb00d530c60f282c4985f012c0354c2d85be0b642cd82a09857054c0ab82a09853057c0b182a08cb31c2c32c4c2583ce3092613c2d71109309602481a303a9308e30f870d0bd9064e19580a3032530862eb85ad066a1802264c4c90bda1c3430f86890df60b9c26c855e89931324266855f05ce307e37f87050d193076224849298371a8c26e861b0de5306638d8688982f186438e4bff893a164c2858bfe982b139c17e4c1384ca0a82608c5dd0a360c7c2cb85f0981f17042bf4c0d8bc20e042334c0b821205a2604c5190be9301e0a082ee980b1c74601c7110d15300612e82e697ff06b42564bfd840a0c025fdc1410402115c2ae82ee8ddb137438e82dd8e221bb216dc2dd00d20b6a5fcc5d907ae11b422a4bf7868a16641ad4bf58bb205041754bf38e361c622fbc59d0bed2fc630d872297df119c2be830297db119c1f683ef0051) (ReplayFast.packedGroup 6 0xb9c29686890d1e1c6c37c86d70e1a1bc425385ed09ba0e341bb83ab0f1115ae2cd856a8d87176c100832505cd0b96019803705c91ac601a80370d07099418982a08cf70a0c335c6dd0df219ea32bc2190c2b1b6c38286628ba713bc2a545778cda1a3a2bacc1f0abd15ae01a803704c615aa11dc52d0b5e0724335823a8ad70b3c14f44eb835a29c2206c9cf00a90b961028317045d0b1e29b8604838b1b9438286a8836307140198037036213dc163854904560f2c01a8039096e12742f085df0ba615d42f18563081a142417287f7101e1e14402874506f607fc29484dd0de21be436582370fbe1fa423b866e889f10fc21242e58a1200d401c849d0bc2177c2e985750bc6158c2c582e5089d114e37c86dc881b00d401c849d0fae1f343bf87d30e721f2429481ff0a0e162c18682370f86103423b837d08da308c63742c7838a00cc01c84b7036213d41d382c70f6d113e11b840d8f021cec3e287ed0fce1f8c18681ff0a520dec2378c6c85cb162c2838035006600dc01c849d0ba615dc2b1835508e2129c4e98a1714f21b6c38287130bda0c1c10b827f05421cba163c58b0a0e00d401c849d0bc2177c2e985750bc6158c3cc87bf0ef61e943c4852906f611bc11b879306aa0f5c25386d70db61c6c38286c50dd61c4c22d84dd05ca17b211bc4490819071616386c3097a08dc0d88453038a158c2b584eb0a96125c2ef85e30c2a03240358cab14a2195c46f8327089e230416985d08caf15ac2f18563089e17441698637865e0cd4455461589d6152c2b1856b092e29742ef85e30a76170c4f380b70cae26fc1a086b10d6e294438486f70c6e1c9c30a868300de01cc4e38a3302ba29942f58a4e8d0700f419b80a48caf113c03580cf0892271c52e85e109ea29941d4839711ee11b447c42c78362114c11b81c509d6152c25e8919058e1e9c4fb818102f22bdc20c8a2c878b14a425742c7818206c4229823709d6152c0e286c312321fac09385df0bc614ec2e183410892066432986550cae1c0c37b86d30d061adc39483c7078a1854029837107160b1c1af83351595246636185630ad612f427582370a9606c422981c50bbe178c29d85d1123202bc06489d7137e1adc37b865513c227ec0bf8341159d2786094819893af13ac11b854b036212f422981c50d8615ac2b185d1123203242ef85e313ee05fc1a08acc923301ac4eb8131145a24640bd8acc93af01ac08c853b018226fc35b86f70caa06624dfc3c7078a0dd41b6837107162b9c56b834506b1246616985df0bc60cf2312c7030c4a015246bccaf00a91fae25e85cf089e01ac06489ed0bbe178c0bf87ea8f431b6c38287128dfb04c403546c38ac615ac25e84eb046e152c0d88453038a125c25b85e10bc61b0c1b48021004a1bf452e8151191e28fc0b989f68dfb12dc0d88453046e07143618369004213ac2a58c8f097a114c11b84eb0a9606c40e286c3096e0da401080250dfa17842f181510f420ecc0bb89e28f431e8450089e3084205c44f047a182f205cc50f842114851bf62b1856b092e17842f186fd02a2323c3d044978ee6125c2e847a194d228cc4f384210306288a37ec5750ad6158c23a83b30f421744214849702621bf23d0c773088e1bf63d089e68c8b1c2432246c3897a13ac11b854b0362114c0e2856b0ac61bf422185d1092e15d429d85c3085604c403580af019e032446b8af114ba0dbc09484390d861c0c3298237097a13ac2a581b108a6071424b819914b9235e1b683b113f6279c4df812908721b0c38186b507920e5c4ff47a78192113c03546fd888608dc57181b108a60714275854b097a15d42b585630a76170c2e88ae706ea125c52c80c1025210ac21c81310d8601ac38180cf0d6a275c1e4839715d5125e09c849688771c4437e855e838b12dc21d81c48eeb0ec43ba41c5808e15ac2bb8049057a07143d3443b8b16141c25b8ac0846f06c4229858b0a0e12dc25e849d0ad6158c22185d107a210ec11b856b0ac617442ba8c3d081522e645c88230616205a45cc30d061e21da324ca730c9110ee22184b7097a22e42b585630ba2162c283849d046e15ac2b185d10b8601ac61e8119027204c421d83cb06bd10ee5038a2301ba00b4530843b14a922e62b58563088617442a4858b096e12f42f085d30bc614ec2e183cb06be2b140358c3d02320b5c09882d31536283c49288d71232221c45c846d07ae097418583290b5a1322507c49d0ba615d42b585e315ba23444598329141d2b762d5858b0bc2174c2f18add06aa21f445788f9119a096c185832908da0f5c2644add95ae285c1fb8adc9537177c30a892112061ca41aa86d31536195c62fc0bf0331309e018843b87f210ec07c870b8d8218f6385863c958b162c2838ac1893a08de0248236957f1b0c381881088770dcc21d49cf8c5e188a408c6530331114e25e81b10bc2177c2b584eb0ac620442a589cf0ba2114c55bc44f1951273e4e785df0bc623744a5832d10a929d62d585af119519fe382867e939f12dc25e8ab7139e29d255bc4eb10222602555c5930dff1c1437f855e939f016c16989ce953f1c0c3614a898e1218da539c7030ca5204625b84bd036215ac2f1856308861744539881100b60b4c54489cf939e24f442a81c9117d2a2646e8329117d283e2d58529085610a423a83610c02)) (q (ReplayFast.packedGroup 6 0xdcc00042eb8bb60baa253c49d094d03de01680f6895f127c25741b3805e06ca0d7c02f035d0d5e0188356811700ac045408d80560232047c02b011d043e01f810e814b00f405241cb8082072a07ec02d01f903ee01680fa81f300b407c44b1893e12c2363c7110db11ade38d86c6801b1bdc006465b8dee196a319c6f70c6519ce37b86728d331bdc35b46978e061a6232fc7030cbd18fe381863e8ccf1a5c333464f8d2e193a35fc6d50d7d1a8e36a86a28c9b1b5432646d38df2320233cc7050cf11aee38286ba8da31c1436d46958d2a1b4234dc6950d351ae634a86b88ceb1b4c33a455f8e02157a363c6fb0abd137637a84dc8c571bcc26e46298dde137202ac62b00a9188e31480548c43188c02a46178c420152006c61700191a4e34986970e4a18022abc47b065e0504174855d0bae0bac26d855709aa180438e87110d8e1172173c5db05cd0bbe2ed82ee85d3176c17442ed8bb60bb22f6c5d50bd918062eb860088b3176422c445d8bb2117222ac5d908a9115e2ec845688b7176422d44a9893a12a2255c49d095512b624e84ac8e4f012c39345df808e314a20bc5df082d0b1e2ef82c6938f011464749bf8a3a31f2053c515014d06c62ee81b09233178c5fe46098bbe1822407c5df18fd20162ef8c7283cf079c62345f78bba17da3ffc5dd18ed1fde01a8c488fd7012c62247e98bba30223f3c5e118851f8e2f18c408fbf079c61d41d38092074a0eac04903a9076602481d886d3012c1b446078bbe181a302c5df0c09180e2ef86028c17177c30541d78092075a0dec037037911962f0846488c7178423143058bc60c12234c5e108d111862f0846088cf178423345f38bba17ca0d3c4a5034d02b602280ac896b128425a40ab808a02aa054c04501510276019809c821700d40854117808e045a0e1c037038506fe01b81be838300dc0e0435980720d621aec03906b90d6e01c835a86bf00e41af42fd8bc60bf217fc5e305fd0c062f183008607178c18145f58bba17d22f8c5dd0be117be2ee85ee8e33011438c46f18baa1bc23e9c5e119191f360248c708f8b00e461b47c380722fda3d3c851039224e23c2c94310aa0904419420989e6082c104857f0f030fa41f580288e8b13cc3a2477f824a309a3a2c4f1010e317239dc025003a0e22394c16f02d201dc04e46ad8bae14bc1dc860117e21ab238cc0cb0e311c9e1a483688e33020405447098a6211f40518c21189608f210cc50b035a0862378c5d90bae26b2375c04b084d11362cc844d0ba11a0616986808dcf0f2c23f83888dcb16d436ec599087e1742345c205062e055411644478692111a11bc599046d1a2609981310ba1111e223842a8d030b44035452d893e14b42d781c90961087601a8039043919962b384150ba1105e2d882c685cb1be4332421d88921022053c03300720f2c1d640578f6e175401a8037014e1594250857b00ae0b943cf874b0ef61e9410e875b0a0e162c2b582a1053e1dc418382c1064a097c0e485af0bda0aac33f871285cb015c05387b70362163c2b685d50f3e1d2c3bd8507061608742f6870d0e361a243628323065a1b9210ec4f10af2159401a803300720eac207878908e21e4a0e8c37d17f1015e02b8063014e31c4250805f006600dc3a587a503a21d6c2b5841706221dc4126873503922a0c4e5821314d5074605384a10f4a1d2c02b806318e2018401a803704ea07443b882d903922a14505827d14d507460d880a70ada1bac3df879f09421edc17286dc814f00d401b81b1014e074410e879f0e961dec3ad849d0a620804196856b0ee212dc2d6825f0f4a072425886e30dce1c4437c868b0d02315c155830705820a62341c313082f00d401b859b182507460e886f1043b00d401b875b0b361a0a0e8c5b70ad61dac2418c7e814f029c25b821d00c209d403182d900ae004c0e88035006e1d2c3b887a50666072420b8bbb16c609f45d644178bf20d0a10ec063014e00e402f8033001e00540d8821d0f7e16c463f8537058e105c240848b049a0eb41c480070675087605381b1043a1bc63df85b106760b1a362c201180108760d887bf0b620b1c01a80330e320bcc0b340a7836216dc362821d014e1c243cf87b70a0e12742c785d5006600e43a5877b0a620cb4185820104ba0b9c344868f0e361be438686f10bda13741bb83ab0f120e441c68341161d1c2605387b705ca12dc3cf86dd8b1e1b72053c1b10b6e1b1410e80a70ffd087602f806318fe14dc375821d049a105a053c2750f6e017c0078057002600dc03181b10e121c9c1268321096e074c39a830f035a2eac5d8874b0466029c59a472783621b1438485b70f7e087601a80330022003c00a803918fe14dc240848b082e05441d6816d0712087427d47098b6e1bac3df46c58f3e16dc3db827503621b1425b870906421c6601a803302dd1c262c786eb0f7e1b7639a81ad0e960cdc28385d50f4a16ac3a58531093a12a436b871b0e321b7430046eb86720b1a372c2c70f7d1b7623e878e8d8b1edc283849d0b6e163c2ea8033007206c436282c70f7e1d2c29886dd0ef60c2c100825d065a0b9c344868f0e361be438686f10bda13741bb83ab0f120e441c68b0e8d571be435546dd84d6081418b82fc8d8b12dc3d283230f6e141c24e858f0baa00cc01c82e50ef61d2c185820104ba) (q (ReplayFast.packedGroup 6 0x195633986549a9b07dc64c4083810a020c27d4d19819634626a5c26700512a961a28358825f04bc55242c78b760b1a6a4ca65000e351e0a4814518b90e761bc839c9a8b165c5004d438ace15bc2e84665884e16d433284249a83128c25085790ada0da42124d3f8a26327211cc527047115462a9855109b934f624f85210c3d34ee2f985970b3e222a69cc4a306b534de1f3848508c1330608d8cc09a6b04c415a81169a6701bc058808c8397067c0e54d318032004409b806a87430e841ac43cf879e0d62118c01d0151089e11384e7046134be05e8395011934b6038808c9a5707e40354d2987c2119a693c651033134960f98c2e9a470f842314d21802200640354293801e005c035428b85260a2c2bf42b986da0ebc1e0407b8c5e0ae203cc07900f613ea68fc02d03321944329863d0c4a000c07c44738bd611ca55fc02d157d33de28b8cf69a3b037c13e80f68e17009c1ad443581f21c2c21a4d1b81d2177a68cc07f0151345e2548d158d8e1b8a689c07d18b92a9e2798d1294df0b3c67a4a11808e012465c427984f229bc553827f142127d605989f49a2708bc504822c9a2309fc6424d0f806e00cc1174d0d8172284e038808a9413129465b42799a1a284c13c8a089a1b09ec13e8a70992b0b6c64a82de9a1702e406089d8857318f415c4d0980ea02a2683c54914d1341629d8a689a071284680c1f9098533d62528cf48cef306433b4cff827a0b824ebc0bf13ad33f62b685790942128c1b4842a99f7136c22d4cf9894a06fe0f981be943f14241aa8a1e99ef092c2a54cf583e206fa679ca4b148a09f450241d383d2074a678c1f905b133be03484c099db15942f741478296051c01444b383da12ca3fbc12d0fed33ae2ce8a0086031474117414f829e0c02674c585094d151e0638a328a87151c2a184fa99cf0d5466a4ce583e2070a18ac513062a3102625c3df1895338e2dd860699c30f9c21248118c4a2042626c5e31899337e23f87e699bb11fc56742fd84d60bf266dc53710093366369855e99af114c3654cd5894e0e74669c6a30dbd33462408602999f07cc0e143e387c60d62666c2630afd332e0ff82e6875b07cc2604235897a015c03540ed846a072a075c0ed01d615fa1d2c3ad09ca0e9265fc0f7058a1a1c3214abf997e1882000c0010119014e2a2854109f501460298051009e2afc21a4cc98522042a34dc5390c150d5e1ab869b0c6931b60348c6c998f137c27683a8998b13b426f816307552b8e27684df15c5330e2de86069957324c2af40c5818a32aa660c0dd01f106960d281be857303dc002808a85630ae4158857e997f18f407c4cbd80de029265dc075018a02a265cc57b0ada0af2138c20514ca0c5c1328271045a08bc65bc1ef037d32d62d0810919670a741508cb183e206f2657c03900d522e645c888d10660c2446e4cab80ea0272653c3e70851226e2c885930b0a226a651c831061a236a1e1c1dd0785325609a82a0991f0fdc07c4c8d8f0210a2079c0f3005132160cf81ae9903088c0de4c7f8192093263ec03900660e9a37bc1c90ded31de2f1826b181d31ce06380aa98e30cdc2988600965f060c59746af8c9e1aba637c25b17e1307e2848c1e98db019412a4c6786f60e7a61bc5b7186d318e0fe8bee94870b3c5214c57840a0c5c17e4c5584022fd2629c33b0c093136135857e986f166c61b4c4b8b4215fa624c1ad0b2612a2622c25b0dfd310e18586c49487098c5214c418b3e17c261dc32b04021b6a61bc2cf0ba1309e05c808e984705041764c1f86aa12b2609c34306260bfa587c109161d30260f7825487770df429983ba980f028c1bc823d0c3a1372600c4d708a92fde2c7850f17ed1be62978c208d9b04b408b44d582821be422b84d50d992ff62d78bfb839214b464a82aa97ef0c3c2f64bf1893e16bc37f42ff84ca0bfa382c5330e090c061058300929f0df41bd894e97df028c299823897770df4051853307712ec612f82e8975b07ac0eb4bab8b4204242054b6386b2102259ac3df08152c3e2d0829c95ef04e416f4af184ca0a72532c31714c92bae097811695cf0e0456548d783fe097417643c391ae0f0a571c09b07552b7603f80ac95af04e40354acf87021182566c5b90a72180a565c51d01360ea2562c5950dfd2b0622984a6953705346314a79833a1262539c3df080d01561ab869b00a929a60fc84c094cb08141814a6186260c0a52ec5610ade102a52cca4f08b1295619786930aad19d603e80ac8c47188c33a82448e37142438d4a518e3a31943374a4f989a17b2521c59b0539185e08786450c2d28fe03e89c6946701f40544a2d88c2288e27285ee943f129c50bc3fd0d7e1b7a507c0cb015527ee1be89fb17f1281e35586ca940314642f749ff89da180a4fdc6cb0d560ee24fbc3d713db0df422a49e78d761b224f1c025022d2786074811693af188c33a824687d7109c21283eb022d274e23f83e708c1273e0fb84c08e370d5425347118a0e17b2387c20105dd1c2606480aa8e0b07f4369470385ba1b8a337c37b0cdd1c062ed8ca68df70cac5fd44c98baa132237cc32719451bde19887088477127c11d46f5818232c2379c5e10e1d1bbe2f18bee8db7176c60346658ade1992362c5db0d890f1624f83c4882300bc20846d98a3a319a36ac32518a919be2ec866e8003) (ReplayFast.packedGroup 6 0x135c36d831f04ea135c1948cfb1a7e20a46f689168db71b6c18e88888db734fc18e888089af1b6c2c3860d0b522b0426b892a95831b6c3068e0a8abf2b042af4e0b860e0ca4703871d1c131be44884e0798062ec409f8cde8db70c7436d831f19f718444448307105e359451189308db70c7418f8513060e161c2d48e071c16359470485870b521b6c4418cfb1245382e41586db104d381e194825f19be04fc70382e89c132424511887e9c0f325c39286f9121221fc4138a23835a142c6b344658a5e11dc300446388c611942b38a2290c314c4297886085230a440b74cab893e32ac2964c638482318a702c09507060ea26fcc5bf085137de051847d16a90eee05183ba9b1f37e42f745758a5a34542ba42ef84be17640a08df71b1e0bba603c201180d380e1738c91992217b2700cdf71b2d37fe33c8282980f143424f8c069bfb028c5a54dfb807200cc1d54df98ace118267dc3291bd91b6e194825f08ee1b6a600c7130e1a1bfc63c8c008def07f437b4c078392301a177ccfb05dd2e2e1bc8b8a8db70f5c29786010e3a10ec18385f48aeb161c38d44d788f6135a290c1c90a41135e193825f0bb60f5c0a08df708ba136c26b85750db537de193825f028236226fac4ff048231246f9c61504310a2612e82888cd706b4624866b051119de12e81ff035a0bb433b82889be30cbc6654def88f629446384dd5863237526f6c50b1bd5279e37f86c908a90ffe1ff89e708a937ae66581ad1acd37a628985f49bcf167c18e85f29b1b05042ed8c3b1b121a346c6845c9bcb14cc1bc861e9bc71b2c6d3c37d1b4d3786277822c87db0e141f6846088d3052c1c384689bbf145c1164ddd9832308a6edc16902de01dc0a84c55865631526ecc14d14c909be136826e890b0cec2424dd78a2617ba4ffc46308ca15bc4ff4c6b893e14ac63544d99806136416e4dd58be6159c2b48dd49a6f34dc27684fa9bab053418184f908cd374e01b80350541374640784750cde1b2c229871a9b9f11dc4fb4dcd98ca300221dc5db180610ea6e5cc1713d937262b3842e9b8f10a421383e906d112162dd84850c0d371623a8acc9b8714646204dc18aca17c26dfc14d17d913ee242880485f30be427d443b89b210ea5d1cb53172205e45d14ca5863609941028d490db206e46524dbd828235fa6ddc263020a0b3414e4c1b98360e725b4c3d716d133a62dd8424942f161c1aa8a1719d136e61e5851507020ea2006c00d0c8136de2e082089b6b0d0c62b4db386b60eaa6d8c5b50b3609941048a609b5f09a42bf44d989b2156c1734ca7888616d46534c3f88da30fa530c26514c136b62b384669b570d541ce4da986f21b4a6d3c5330da53696024804b0969368e236847913ed1fe63fc83c09b430c5c54d45218a42169c2584d9f86262a6a6cec14d19bd366e06f80f69b3300b401884009b2f05046c14ba787f22e9a6cac50b094d334e6698c669b270f9c2bf4d9188fe3382633c46b18cd09be137802885d7116c26d82ea99d30d546744d7789fe0f5c2c3837b06aa35dc674813f0dbe1a8c35f839f0802022407a816c9abf357c6bf4d8f8d1a116c6c6c4d70dfd2da66c48d7e8c531b44314430181362da41804d8b81ce042a6c4c5db0d921b3c37f8c9709b20bba6bfc46b1afd2f4e0a0870096d30c6c0cd81051b092d265b48b4917a50c0628e84ef198e0c0468781bb1ad9361e01b8033044d31160a880e702dd00960128150979f16a4622467d893e19f25d4c379073d2e7e067809c971714443694b7f83ea09325b5c0e91a690d1e1a3838896d32f4c1fb83fb179d2cb65988b8303222ea258ecb1d16592d265b483f516d52cb65cf8b7f03222cb258ecb491716060458e4d85813605ba6c1c3d708f20df422e4d8188f219ba33ec1c90cf935fe1eb837b08b535de2358d769afb1adc36b4d7b89be13b41d14d7983ea0b7a6bbc59109fe0f5c1aa837b094e335c22d4d7582de033c3944bd397a62db41fc8bd0987f0f5c22d42f78afa0bdc2334bc5987e177c2174b67978a2d9c1fc8bc080ff19d4056807f060535ce2ba8bb098c3145c1e5809b0db20ea40dc8c6087df0e140a3846308ca0fbc1f6c3870051073e0e781a6870b0fb41c284609ae3325414d4d6f84ca29926b6c3cd00d535ae28b8205045133761f38cdc996f14741808cb7045929661bd846f14b135a62fa85f309be158430248378a12142c41b46f38bea13943794d1789fe345c2964ccb84ba0c246654d678b261a3c22984a8980f14cc6034d5d84d6357268fc1211a3d111e1a68446997f048c65f42098bc6082237dc5db0df5135623d84d494ab11ec52a4d6584be35926abc1231aad04be023812e9a3b048c68e4d1183ba3442620c31d188132160ee8c8499d313fc6744aa789c22a9a664c135199132f60588cbc990307bc64046f988fa1be21e2c5ab07891b562ed86d48d3716e434d41b189c606c20f3c1a303cd1f7e01b87de9acb07fc19482e6969305e40be8b489a970ce417e426984d2352a652cc61194a05141814435824a10d25ddc4791775358e18f85f49ac311dc22c4d5f99420bb233ec43b0cfa0aaa6aeca650499356e01f811f0c4928ce0658a329ab3110c2134c8f81be0494647412b825618926abc27d01f9355600d835a9a4f18bc6934d538a760f4a6a8c4df09de08a26a7c54907a5)))) (q (q (ReplayFast.packedGroup 6 0x2f32573cae71796183449b4bcd860232925e5cae7179614dc3098930979715842418602978f026c28e8bb0968714dc6684a2d8ace15842408a2d19a1281e5038bba95cf167c49a4aa98b32174254ac5b119a127b60d68702841f083c1cf47038cde335c41e46ff87962b9a36dc51715291b1606982568d1b041c204467b87960e92254c449093110d628982f78b2e17ba138c71b06aa334a105c7030a5906960e4893e810302044a5828511be0c6449b87bf0f82053c4968c750ffe17d448189210a2611ac6bb8944829f36fc36d4081850a237c0d2892d029a170c1528c1305b6381c0d2892d12260a1446f8857029a0a940518331086a0d0c5a1820b0102053c17b8304834b244c0d2890306f214342ea828511be170c152846f04e20b6c703888f10ae0cc421a83430292246455488350e0a1c545fb4271834a240c489828511be0a94138826506f214342ea88571b6a20d4254870484e30694481846f12261b2c13883d707b62482138c47913d9069649b828511be17542c18913034a20d42878613128a0a943df87c104e224b41e584a906fa145442b81fd0a660b7430f86e30dae14b449f85350a9607dc6ca824d069e033c1d244a9893a24da21ac2a510ae0d0c05680a306622d0a138ca9b0702053417b8bed06860c120d2c28511be0a943e087bf086a026c28e8271028a0c5c1028c7b0db207bc63081a51b6910d63098944881b10346864285801a24dc00684a9111e162433d894b0a0e12744928e07054a170c16d82ef1242097c2ed82e3067a215c19286c50d1e1a342298679179e10f414280e3179610d41b984a689530bbc006892104be176c2d485a102120c744a58583095220d418688570d8624dc24e868f0d1a114c37f8d9507aa0a0a443c515110d12a6177800d12420c744a58583021216843e087bf063624dc2838857178e0b0414c829d035206ec2be84a917561b5c2258c1900d61b540ce813f18152f1e00682ef12420c744a58613128a215c19282a505c60cf418d825f0b52170c5fd893f0972301c5e385eb1799301e18d810915ee0b7c6c2844b07c62eaa18ec31d0ffd0f8e1f1840896d30dec369494f906a06b444749258616223a41ec591183d201623f8ca68e37164438d41cf84da073a377c50b18911b6e18c814d060615a46d486ee8cf70bbc006825f124217dc3ff8307063a24dc703888f0cf620d233fc067098d19ee2858c49035a19ea2fbc31f0a3617da2afc4810abe17bc6c7856109da33422afc48109be1394668856f08c10c9e241880485df0b8c15283270abe0bbc2408b6885df0c9c36d82ef0bb60b8c152833b193e20f447c884d120e382460389248abf0c9c36d861305de161c2d4825f054a23f428685db05c612142dd8483124e180c4a78851159a0f5c28f82010cfe24e2193c6db001a0bbc481847105c60a942af892d07ce11fc234833f12260c9c42b80ad1b95157e00682ef120616a412f85db07ae157c49b4a2d89da118236dc6db107a24ac15282e3090a28b26b9c47f092928b6006894b0db720f46b18de71ae60b8c15286db090238042b0856f14591b6e19386da9c130c9442646db8db6220a703c2c3111d35ce0068de7111e358c6b9455f8b0e157a5b4c33b0c11157e24e83550a12157a41ec2ef0b0e00342d4825f05c60a94193814116d220f44814d638a36358a36dc9230db620aa33fc49f19b10bbe17782e3054a20f2177c67f0c260bbc18585e5058609d400685c305c60a9416d894507960cfc1938bc706422b9c5e6846d125919fe006867f1c0e33744d64e0785de1fa418f8d73864e003449b86db106919fe33f82a505c60cfc2e182ef04ea0b6c1eb82c30b0e16a412f85db0fd20c1c1938141155235ca5d8c3cb114f0ea41d2837f06b5221e1e5854a8cd319a411e42ef854a0b8c41e8e0905de0b8c152883d001a33746ff483d890616ec700467f801a161c2d48bb112fd0bbe7038e0905de1fa4183831f0b76097c66d8483159a181c191883d0dc6300c17386c30cfd20f641e883b0a42221a41ec83d0a5a229a704c00d111d381e6e182ef99ba161c2d4825f0bb60bbc66d8483159a382430989271272381c4284e0984be176c4958855127a381e1eb8caa85df33742c3800d0b5224b41eb82ee959f12045674e018676181a6ffc92d08da11ac4a58dc3120537ae0318037006a018416f82989b97028c5a94c1b86f2306a6d4c4e50be1359603283d2902f222441d8241102d33ee161883a85df0c9c17746c384be1b0a66dc48319b52ec61eb8e009717241469f890c958314bc5c54a5186b2103a409c50d1b511ee62ed853104021b4a36dc58504be0b0c0d68ccb061237fc346467f83fe204a006c00d0c1a19fc19485a904be24ac156871d180630ec42a467f8c1a003448886f90e3a300c66f813f0daa215226bca510c0110ee23284771b950a0e1a7840e801b184400683290bea17cc2cf84fd0a26146c44489311bd620ba006c28300190f6e1ef843d17550ab6488846512550aae21485bf0fd50a0e30686db060e0a0c6b2831b10650a0e30686db192e1c94704400d8c1a1b6c26b83070b522234161858912221ee43da832904be0a0c006892a85070ca437c8e070e39050e21e8492801b119438f871d0cf219fc601843b050a0a0c15682ab17620f741ed8cc1033e050c00646db8c22) (ReplayFast.packedGroup 6 0x139c6fd46a397b22dcc1fc8bda8d2701fc2f084f1070e36ba325c307061234ea315c5ab0c01181e1eb8ac488b311e422c457784022fbc2bb8bf48b93154423245c58942130a2d0c46f0bd9167e24e850906f218aa2cdc1f3037915d603f82a1053a07c457b456386fa35822aac077005112ce2f08d9288d315742aa832d0d261c3a216c32f08fa18021ecc07f006e00d414f408181022302107cb7107f62f5a0ebcc3503ad06a623c842c834311a445d407f834201fc10781a909062b3466d861309660f6457385671176166c49c852d0aea1b8c47e8c65159e368c49341a9834212cc1ec8ae70b3e16042b08cdb0ac6120c3038acd0c060c8c2d088bf122224f40518d17047606a411f8785062235422d0c561034201fc10783d90b3e2b9c2598cdb0ac6120c30383230ace120c56685a105de239447680a30a4215d411d86e911c614fc64d8acf177623aa2d0c4ff093a22b446284031a6e231a2b1c59f128512ce0d0807f0b921bb2234c2ef11b10f662d08563034212cc19c807f15ce17142e4807f0c26068466d848315ce083c2b3892701462b3c1ec88fd08d20d5423880ad16b517162e285c999b6184c42845c599b6171430988d88b8b141c24e84028b43158c0d0807f19b6166e309890c8ac70684259833915ce12742cf88dd10aa244466d894309fe100c516892a8807176c20144b383421584219c4830c0d0d4e1a984a688230504611855d08ad0ab6156845c880711e40a0837d17da1a3c36583f39876157422e419382820df40c9864b18ca300c22e855d0e1d083e1f9820f00fe1684309891a87e7336c0d042ad8d9e193c0ca420f8b3e168448f41a18b420ab4490820f07e611c40d082ad1225083e156807f07e616042d08ae70c262514481820f060e14545d885070ace05744898c0d03a224b2107c2ad07e61f043df8ae70a0e127410788350822215c6cf891303fa100c496441180fe0fcc156820f106a184c4a289030b4214545d888df061a0d0442b891319760cac6fe420f855a01fc1f989030c26083c4a244038baa2612200c30d10690fce156859f12950f662d0835e87030e0428a83cb07450e7647982ef11950a5623c89ac851f0324634428b820a05ba0d0c58115ce01fc0d085550b8a287a0d0cae706aa0e2c2d085670a121c6c36f86a31b560d7c56d8379073e02f422987070d7e1b5c03f849d04ea16042b285630ac20a5450f84010866171c5e8828f05162f645db82170d6e038407b86410c66196c0d0808b082201b40378bc1138e2d6a14ac07f0b3609d42c083d9052a100c2e48be7024603dc31d863d0c8a19440cc8ba509122fa41d78be1083612cc5c98bbd0552043a14ac07f0b8e0fcc5e8829516e90ab603f860d055a11f42cf8910855b0e74156859f11ba01fc1ce85a50b3e1ee43908c7110a91ee61ce859f10aa0e7403f859f12221ee42d28ae718e21c74632886111c220cc6b7813f1b06216a470c5d7093a142c0fe8da710b7216c495486188a61c6c573485b99ba2402376c59f10a90ab603f860d065e16042cf8ae700fe1ee442d88e10b4a175c24e88330a1607fc43086d70e363654480834f0a2a0f2c1d1837707022444156852f0dd921865f988610c01216e03f859f073a216c470c6111285216e1ce807f0f721694573859f0b420cbc5e38901122214bc30087d1979e1c823e7c61113211ee62d0859f123e0e76306807f8b3626d403f894883a311e4503407f80fe0e740e8859b121d074657389590a0e175424e859b0b4224744188cdd12520df423b81d10d961c14429439d80fe0e74107c5a1178d01fe2cd85a1123a083c36587150b36256457385070b0223fc23885ed060e166c4298ae711fe0d544ac8471136a16842b4890f1b9e24a419b847d014611fc1af8bdd16ba01fc1a0420f8f9e1f442298ae7107a06a41aa86a112b2141c2ea839d093a166c487852f06f2083c409839f106207ec0448517045e214c18887b911b5083e3508379041e2b023e8c59b11fd1f3e57389590a0e175424e859b179a11c43e887cf12ba367c4a888e10a5e216c369837713a5216e100885a85bb07f416e4bfb86aa306a5f6c2011b4d2f362d0859b12b211b448e4a0783a211b452749b599b60e724d5cd8908b926961e58498931f0f5c1aa846b080125d65f6866e92df0d54669883c873b25641ce859b11cf183c4a0439d8b36243c4ba859b11b62f341ce895912de2b9c28385d5093a166c2d085670f661ec448e8acf1252368c1be86cb0e0a239c41849758b36168448e8ae712b225bc10085070baa12744ba89859bc6368a4bac39d179a166c2b38acf125125be2cd885292b3166c2cf894691cf0c445e5439d8b36167c1ce886f0b3e166c1ce89b5179a167c2cd85a1132a259c4be83bf0df628b44d546fb940e36021cecbcd0b3616841ce89590df628b44c2486581ae0f4a37dc5a10b36263c237837b12de14941df886508f22b9c28385d5093a166c2d085810ad22eec3538c651806186416e84590df617b40fd813f11ce0c1c181439d97f62f342cd839d08e228b44ae439d934a2fec57385070b36301c4ba895d077e0d541ce869f0da21c6a603ca2d179926965fd8bcd0b3628b44d24bfb95ce166c5fd86cb08a61c6c47f4bfb8b36368c4874bed8d962f3e229871a979b166c4a44ae78b362b9c4994bcb8a3a)) (q (ReplayFast.packedGroup 6 0x43a069c2a701ea13c42bc84e1094615940bc81910306294c56f8a3902ae0554567848909162ae41d38ad914a22b541fb81010bd6256a00cc0f5157200640fa8651011213842b285f10332294c09c80d3059e33d46448aa714ee095c10b827f0e6208d2167c2cf047d0a9e38489f2803307d436086510af606645298139185a35e400c85c30b9e10e456a4019894a07c40de84e909421f545348cf715a621845044011892e0a9415389991592004400c833b068608dc18b8cdb049d125e0fb856d0aca1dd4030805b092e17123bac2c10942273c5128549008a012c5088ad313e61dd45684a2583ee034c27084a10aca17144e785ef046928261b68ad093d701d405780a88837106c56849df8af61594110829d14111d5e0a980e50ead266615282a915d6289a4c0c9f31a1227424a7c163157124fe27884e111830e8c0624807894212fc11f853b048a2a5a2fec3230bf91d5e02387448c172b7c2fec60b0bfa024a371c0b3017e27aa363c03516b50cc60f685c4834b1b1c0b8817313bd024e42b809306620692049c0931181069604988c1034a215a363ca2103062792073c035094a128c03e80e700510cf612f81ff1c05075625084a503b1069604984a1094a07640d2833d13022a1a0d2c09309e615ec36381d50606088425084a503b224dc0d28a6b062629944a746c78942129404981d90d8e0d0c54346c7812612843ab81c9100e351a0eac093094226043df87c10942129404981d9150607542b684e90af613842518565126e27a4363802915b620d4505854b0ba2166c25e8a6b035a084c44789cb053e034409b82928d8f024c4f484a1127e24dc25281d9150607542b684e90af613842b285d10a5a1b8c3638adb106a282c2cd86ef0a9612f4535888f04260a7c4e580d11a610e761ce8998932f26644c98613132d282e4ae8944901307d4278857909c215941d4840b019e30f23bbc36915a11d5e3bb880903921d5a4f4c081129126060d2885683ab12840ea8a68846f13cc2bd8bcc83ab340c2e78951046e1f5468185cf0942024c25281f903aa15b42b2898113d2125c24c49e9951a13c42708039006631f43eb8a8b072a272a4c0c857012627a20d2c1a5118108de68185cf0942024c25281f903aa13a42bc84e10946152c44383d106b2254461e82371302215c4f4c9e9039223024f4c4a1127d26065478a8b14160fe44904951808e33f23eac4a11a0d195e0988d211a6913ae46f832511810aee0fc856d09421594534849717790a3e333821a847f07dc2e2422f894a2542080c9d1072e2b4a049cacf0942024c0fc84c302020c1c4a589370a0e1efc3e08093116e13a427082cf05a623144478981047e092c41a8857035a1bbc0fe865682031efc4a587c1126e024c45b822f14de0b3c16988c5111e040412584ea8203024c11787bf0f8222dc1698101118908be2508d010125040627484e1130103ce4e28a4904262912049cab7020208bc508857b0aca1efc049829f063604240b28835124226146ff8bc48127223c3df8937156e2f44080822f14220a3c0498321106a351c0d68a45144a05c451a40938af213cc2bd84e1094a128c115816501260574079428f8f7e2adc0808a1109e6138425284a3051e08ac049811500510a3e44787bf126e2adc5e88101045e284445b84e909c20c8441a8d47035a291451a817313d2283c2a5422f8af6159414d8937176e252a080cab7142213cc2bd84e10aca2dc4080829b126e252c3df888f04f2039462e828f14e206b441a8093045d0a3e44787bf09d213c42bd84e1124a0c3c46f8d49106904060808317116e2dcc080cab7142215b42bd856505760c841ec829f02b604040b28745051e1f520f4c1e90f990aee5eb8b7117a2284415d81f7049a31fc067874501ca059a5ebc06300be093215dca110ada15ec1798d470576017c6344bd1894212945e881d317a2034c508856d09d213c4279857b09c20aec0fb8bd7068209346878d4897af034c0ab8d5d06812f4645b84e909c2152c2468bcf891635025e6cd4706052f165518a81042627725dec4e909c2152a22cc37d08b12ade55b81f30b892ade55b88b7006e28442b684e909c212942b284bd0b3633dc2a5806b0d122dc255bcab70ada15942e84ab7916e00dc50884bd156d091e0f280bf048d2ede27984e10452223c275c4eb10692e4e252803703de32b40de4b75880a34e25b9c56d0af609243e687d489d70c3c27543cf8072128c1e7868096e3128425281d319712d6e0af81530e892b9e2708dc0930b12942518984959f138467648b7959e22da56dc7c10f7e13a4278857b09c23522567c4a114d12b16270856502c617c245bc4a1097e15b42b288b6958307b43e649c7894226d603384c0932b12842518368930b051c3e9495d90ae090441a495982b6040c0b2874484431294110895183de06f2206ca5313a228e405c8121081923ce0748d1291db170419c843291d707f46fa48e787be10f42ce840a91cb252c4a286131291238630688e68f9f1f3c4ca48cb81a62dfa3dcc3df0f71231e30787aa84df09bc60748c5897a01aa217c5610ace10ba2dcc5390b72369216ec50f05b922b646c88dd0c26236a430c0371a4910be023804b085d216e2b88bc48f73166463b470f865e31c4602870e8e0f1e4c3ca806a8d9b039436646ed89f2) (q (ReplayFast.packedGroup 6 0x27cc01e86210c5e01ec3208047094a128c01b8cf904ea03dc06d80df005228e403b800993a206f4699400380f619040238019155a048c0018a77006e23cc51c80df01ee09d467c400380f619040618a9700222b4c0578041008e00645568123005a09f468e80f71472000c00488f30c4200cc32c89d1042606ba061c019155a03d44ef8a771a3a28fc51c40af815e02dc05e898080f70044569865b00f6030c0cf8a9703d22a2a03dc02d00222b4c0208019155a048c3138043132a2b42020c37506da106c56a401180322ab409180f50af612842b2807b008228e406f801104ea0a7c07b89df0c82190c54b86730d0e034c4f980b5197e0b2415285c3184a2a2c119880681a7032c0208a3901be0064556801104ea03d42bd8565053e01ec2508cbf054a309454580d314a608c44cc40d3808228e406f8019155a004413a80f50af6159414f812301ee18f432889df18be2a5a008c0411472004452980c982e6283c4f9401180322ab425084a5019200440e98a8a819333e453b80411472037c00c8aad0246032407b86410c662a5c07089d10426034a070ca9719f229dc0208a3901be00645568123019203dc32186870c82196c0708211129d038600c8aad024632145458c31054a0752069c0710176022a064c019155a031e13e8cf914ed010600c8aad0082294c063827b02ae2ae2063c01901ea13c42bc857b09c212942518565018e27440698a77053e032455c8aa7042e1cc4397814715b2103c1d5881f103a11ac40c40d38082294c063801901ea13cc27084a513be034c0e081570459034e00c857b01ea159414e80c980820322063c04102aa294a020c041016628cc4f9407b8942076c0f28a970a921302020c019155a048c0cc8019155a048c07a89bb093612843298c83008229dc4ef8a9703ca33e413a82c90b8630e2020c6531906194432c863d024600b40f1827d1aae03dc16482c50006002407180e10b52161c31281af03661adc28586d706a5006606980ed01a6294c0638acf024201ec02080190c7a03d42bc84f309c215942438ad9081e2b541fb80f901fa1e4c48f879501b609d42f58d4718ba33d455c807704560c82076c0930925034e0638a9700f6010400c862f01aa055c0aa8ab913a2085405d808b00da01bc05489f2819f15b4274848b0bfa2b7a064c15714a5031e3ea804080f7010400c862f147201ec4e880c70faa2a5a063c0bb0192284a03dca3900f6031c54b80cf129e037c00c863d01ee09d413f8cf514ed033e09c804101a200cc00c86590236289c619812f151607c453b81631572084468840c7808200cc06f80190c7a07d406380f7023604bc51340c7894a320453b827f129d01ee5298a39197605cc4f9404f82ee2b7a020c0190cb200b40638a8b0082067c03d8a9703be033c529812101a608cc4f98cbb01da033c0638a8b00f62a5c0ef8041009e00b44e880c9081903b603d8a97018e2a2c0168041003219640cf81df019e294c09080d3046619d44f940d395a614fc0278622819f01ec54b80190cb2031c545819f15a618bc27484e1019e2744562816315722b642a5853f0bd6250a067c089019206f404740c9894a08341098cb114ed01ee00c8659018e2a2c0cf862f00f627cc06489d100de033c529808b041a08bc0ee8a76819f01ec4f9817f1592034c0b98a2716d628e2064c1f5019e0324112824c819312946408a77018e2a2c00c86590c7a2ae413f8d11041a032403b8a3901be03dc09088cb14a5032627884e107462e7a03dc0190cb2031c545819f0c7a011403d8a7701da294c09080c9006601d462e80db04422ae413f80f6844313c42708225118103260638a8b003219640cf807b01da294c31789d10192083461381bd82022b62064c0c916fd01ee02281f5003218bc252803719ea06f46408275041a274403d8a13023628e44798a2681db006432c80c7151629dc07689d103bb077455c82171a2107764e880190cb2031c545819f0c5e055c51c8ad9020234b2076c163127e03b455c419f95a6129406180b7017a030454b89f313a2294c0b18c81127e2ae453b80ed841a344200cc019018f07ac3e64019803233f4049c1f90b9e1712027c4a101da2b4a00cc63901262b2400c804f152e031c0fa8656818f128425180c901ae033c4f98ad313a232f41d88776809f013c05780bb016a2602027c0931592013c0fc8656809f2a2c0ef80190ce2271c29d8244803304c40278a8b008200b42508019152e077c11989f3022e007405480af018e032c5298ad302421884076c37515aa173c6804093864603b40cf83370125067e2b684e90c0903b6545867100322a5c0ef80ed15a6030c29f824481db2a2c00c8a9703be19c42508a0f13e602d46828244803307d4098804f1516010401682d905be1f5456980ed0b9e2b54092837500321882076c57b094a159406080bd14a627446408c28809f2a2c2b684e9054e0ad4564860b009e04840928a5309122b52027c02d00320b3c15a8ac90262011c152865d03f2013c53b819f01da27cc14980a8809f07e401b806a8033129402781dd03be29dc54b8221190200644e842cf8262011c25082cf03ba077c53b8a97172629a2167c0af056a2b2415280410cba12843108d0114de173c53b8ad5033e0dd40768ad3019627ca153c2a50c8e289c11ac11b01ba) (ReplayFast.packedGroup 6 0x28aa01ec03d0012000c27084a306b213c41d48077013e15e41ad85650816040c1c581070072129467e8047022e00a4036808d0c5e19440528041033102962508a69079e340a01ec00309c2128c1ac84f1075215e41ad8bab13b601dc4e68cf91392078401e80090252000c03b809f09421fac4ea804306de204204fc0bf0172273203dc129023a28ba039c05d002101060948127155d00f6017802b1391006606089f4802300e42bc84e10946159469c8359081638140818c5c80130024001801913ca00f402789c50056128c1ac838b1a720fc453180cb008a15e4250856500ee292405d804100e6297c20580111462284c31886350d2a11cc52687eb14ae010c03d8a4503c20324525808f83f230f203dc29719f101ce02780770082271452480bb09460d641c58d3907e22dd40498a051496048c04786310c7e03f413a8cf919e50106252820d0b3603ca01ec4a306b601d421f84a306b201d41ad80450ada13a427084a10aca174453488090a9500660018019007a034c3e240198006128c1ac80d309e215e427084a30aca006201ecd39089201d200ccd3906b2102c0af83a88013000c2518019007a0d6c0018073014a15e42b2840b09421fac0048489008101ce2bc856500e6000c027809f00721d5c0018b7509421fac2bc856d085500f625087eb14ae0ec41da8a5b14ce128c1ac838b009e271469986310c7e34e41f885790aca00f4502840b19821064510403d953e013c4e280b1005634e41f8803916ea297c1b7803d1442356c08f81db086e170c2e2403d8212040c083865f013e129402389590e8a2a9c4f081c1054a291403b8ac11492291c0f082330395006600184a1003200f43f58a56807b000c25180af009e34e41ac838b007a27541f8809f0af2159405a8a29008e01ec03940b59a6618c431f8183198228ec0a98a18815f000c25087eb000613c4251835909e615ec2528565014a2b2c0578a190b3605540b18ac514f630a455d8303016d00f625087ea8033000c00c803d018502960af80ae80e71234205406f82a6102a01ec03d016202d4063804f00ee273201ec4a306b20e2c01e86311a66036a01ec63f09460d6c1f8857909e613842528565019e00f4002806f00e6031c02789c302a6055c20589c1045a024c07d859b04f100f601e84a306b20e2c05286390c5e023406dc0c701a715b425085650796123425f8a690ba1031e251835913b213c4279857b094a15945658155158a058c0af859b018d033e251835909e213cc2bd84a50aca01dc0578acb02aa2b140b1815f1902031e18182a1157a286c05b8a7c807b128c1ac8ac1007a2a341198a9d03ee13c427083a9019a2b2c126403d9582013c03b803d0056272c11989cc80ef128403b403d818e2b042518359007a2a0c0678a8503ca03242468a8e819f13a4250888714d1031e31f84a306b208cc1e580c681930dbc09540c789460d6c1f8856d0942159426084bf14d2273c0f98a9314da355c5068b750ba1030e25084a314b6013c1ac89c5071601bc058808d0c5a2a240528ac1148e08cc52480778a92273a00cc01914c6006400183bd015e13c4279857b094a15940aa8ac502c6057c1818ac3143a1f145658cb3094a070405b8a80803313c41de836d000613cc2bd84a500ee00640578155158a058c0af8303146e280c3e28acb1a7232d40e08a35016f09fc43c8895061a206a057c4f109c2128c1d4835880f7040c36340199462006405b89c500de0e5c3fc808c80330ef405b803d00721384251856502b200640ae8a05144217c408d80dd00f61f8424c8d3906b20fc42258099157e076c035407b82ba17ac526407780ee128c1c5835880ef15e4278813f08ce0db4279857b031201dc1838303119e05044834077816e01cc1e0818b0d6618bc04686b50c7e04fc04f83bd09e615ec03b807b06062b1c55a8483068101ee278857909c2128c2b2807b138a0ea41ae8161081501ee0b18a5f191e0594502407789e213842518359075201dc0b181a50832299a03bca4d09122b1a03ac4e909c2128425f823f0a95013e25183a080832bd41d88aec8033011c07480c280130ecc1da8ae08007000c50a8041147200240a98a528013002456f8019030227ca004c01913e60024244841914a605e45134041803227cc0048041091205cc5294041803227cc0c58ade803301045138045000628540738018808301045698045000628540048ad9006a039420c8c5d15be01b403a89d1020202f404686350d720ae420d4041808a000c50a80e7147200242468487009e294a00cca39003205c452940098032294c0048a3901920102004cad50032294c0948003142a00440ad815913e62ae44e880b3001201bc693808a8083126400ccad900062854278857909e615ec270815f02a6058423383ab14722ae45738303003204042f5895f0282238a00cc56d09d2033c2458ac90c060d02008c04501cd00261068217042a29dc1178a968007000c00c8aad01ea07940f18a9713be29da001c003144e037400c8aad0246002407b8275018d002606e8019155a048c31d8645021e0a9415481d51515000e0088ad300322ab4091802d008e010403d8641015e000c4f9803d0c4218bc03b8a7704fa347407b8a3901b60024061c4a5094600cc2aa407780222b4c057802d0082006455681230006))))) (q (q (q (ReplayFast.packedGroup 6 0x5c18f809c818f15842b3842a8167012c02383e7016502e60258047087e02ce2da842a814f01fc14f408d8262107c1588117084603aa031c26300c501be0078d2a80c71704625406187be16d4227405f895e07141db403d801e350c0fc8ad680770f840378d22807316642054037801e00ea01ac00f1a9900ce00780470df900562c6846d149e30fa009c021070636ca007c033001e1d2c3bd801307b209642b8826300720c943b84013806a1ec400a80130f7e018c030803505be16f4007808d060e00cc3bd874b040203943cf858b0a0e00dc2f6870d18f230645a1880f0f3211d4208403780261efc01b80e4807300d4007808d060e00cc3bd874b04021ec400987bf01ca1e7c2c585071c06184c3d580379686029c3cc846f0f1100d6019800f002615ac01c87bf0e961dc42d8825f064a00d41608bfd0f4a14e4629403580721d2c007856b0ee20c9412f820100261efc072879f0b16141c030805f006a00dc0318299060e1b0c701868f192602e429687070f4a11b429c8a950f3100e63bd8033801e01fc358400f801e1d6c07380b30f6e1e240198735061e038a019c05f00c6039c12a8033006e1474376822a802b1eac05986130f6d003e3c7874b018e1cd407b805f01ce018c063825107160f4c079800f0152005401c81fd159a0da401e80f9014600cc01b8aff166e084c59e40f98a220de43ad80e701660efc1c9880b100617542c7830f18d617b207bc48301e5031e299837900be039c1c583d3001e02a43ad80b3006a00cc01b803901f2028c5ac8aff166e2c4c07b839b04fe09f41408b45018e11d41dc86a70c3217b43db40c781e603ec2de80c70c0503ee030806305b1031e26f80c681f3028c07d80e701660efc405850d0eb6163c2ea8533001e017c054803901f21e0c12e830b0402310c701868f072627c440940fb81e60c8c051848300be039c1c583d301e6003c0548033002a00e434d8369007a0e5458083af15f903e602f80e700c6095418b8d8681ef00cc01c8b5907322bfa079c0130f7d039e0098cdb0f7d039605987b6818f017c019803700c613bc29b80c681c71d2c3cf875b0e6a23ac3d540b381c610d4059403d807a2d645ae83af16ad02ce00980f30eaa203429380e701c635143eb8509043a03942cb805f006600e403185ef0be6146c183874704a207f41208bc116122a641c880b31bce1daa079c0630982120c56640e781c6351410e801300c2017c03188010e9e1f943e5855f0fde1f6407387fd01db0efc37d40e7886a038a072c0130fae0d543f640e38f3e379c3ad801300c2017c03185930f7e157c3cc80e31bae34fc05385610e0e37443c440e380c6131a064c50b0165004e00987b701c61eac06480e30f3e358c39a850b0e9607f424e87ab0a26175c030805f00c634fc383878f06aa379436b8bff18821d6a071c74b00261edc0728de701c5039629d805f00c60952071c61101c61cd418f8d8681c70904030805f006e00e4031879f0f621d6c10e8d45035a1c1c3c48355176503762cb85f281b70e5c5df40138c1e004a063c2550455004e009806100be018c383821d018d034e187850d093a06b406d8bff01ba2fdc38a82e501a61b4a06ec38d07320a3c26e40db861e143436b86e10da2187c333871304360e445fb40d3871e086a064c0a70f11015e2c68477140d004e46380130ee2015c063c60d0f61015e2b5875b0bca015c3cf85150a2e1e2406e87348027231c063806300260a9462385e5006600dc01c860d0e961ec41c084b700ae1e243cf87a50a2e0d540e48bd70e6a2ebc58382131771031e06985e500c2017c031860d018e1fcc3b087f500ae1fc428a85170f92037439e40c78c1a034c2d685e5018e096c3a487650ece015c28a8def0ebd031e1eb860d01a616b42c685e50bae031c3a487650ece14c402b876309fa145428b849d0ebe1cbc1bd81fd19b1031e23683d70c1a16b42c680c701b603243a8833308761f6a064c46d17ee0f5c0318013054a311c2d6858d0bca175c01a803900ae13f428a85170bda1ce439680c90e7e0d5419981c90cfa09ec5b240db8b5a1d4c199843b0fb9031e2d685d70e2630045f880c708ee1f6c3ee84b70ff5034e069860d01b61ec2069c58d0bca038c46380570f3213f428b846d01a61cd2071c00d0f610386236858d0a1a293c33740dd86aa11c406740db8d061dea069c329061a0cf2067cbf70f422ffa064c743096e1d0201fc03f0c2d031e24e8aaa8187143452c40c18316060c5c240bb9666061c58c408d811a37aa05cc035007201fc1ec857d081d02de5cb8b2f170102d65d28ba716c102ce24e861f0cc20862058c591143d02be37783091be5027e12e859508e2143404f40a586aa2ffa04fc30b19220ba2046c07f04c6374a03dc0cb07a501de42b8073865e210a036c5af1955013e1de848e808b18a437740418a12339a01ec03d17ca0ec45f1403d876a0ecc5ef4019911a18344454009801202e405989bd141e342a004c00913d60062004c0770dc632ec04f40038006002421e8d38807707dc03540118b2619aa004c009000600e42bc84a1094615941ad835907e2102c5d58107071633e401e804f02b2026403980110b8a13046178047008a00ec02485c30a7601ec00c804115de29fc57289f9151e0db401783b10785010637a8a3d02e2) (ReplayFast.packedGroup 6 0x2ec00582c502fa0302009c095002509a618d826883b32eb40ec40bb827e02ea0bac26b02e90e6e23c83ba832711e40c9429f88860a7a02fc52b00bd0e5e0be8181164101de03b80730656237a0f3c5611b9107660f381d904ce047a1c9c4ff0a0a20b2143c5f30bea158414343918b7a0cea18fc48d198d0c0618f8300871f087408d438d90fa23ec4668ded10490e2e144891f120211ac4954383897601aa0c7cb83031e2cc21c0c877110221d4177888a86af138427883a286a7049c342433d89be3782027c04f109d0ce61878820855f140427f893483ab007c19c4025855e1f342bf4021804200920b8c56503a902de0b880b68673008c0a840c183022c5a05bc0b701822c940c78b76864b025c0354299810600a20b8c0c102e205fc0bd8b1683eb07bc0fa8298863f0c9418f4333836e029a192c17902fa2d0218fcb1b03022e1a18ec53b049d0c065958b7d03222e6a172c7bb0c1e1f0216fc19b033a01aa12ac53b04a90a7627184f50751095647288e10c22251a120c74d04821cda111c60f11b906ce31b8856810318440404055806201520c2c223173d05de135825482eb09cc0d941738b7e10aa0b8cb79172e05e459340c1818206240ba81851631030605b817302e22c7a05dc00b018205c40bb8b228017002c06080ba80172c945bb8191173100163bf83f9000a002c14e42dd82c217ca09cc493091e035609c80d500dd074e23d846d0c1a0b7416f861b0e2e1c8c0e9828f125e183c49884b712650b7e23d82dd0c1e0f5c236860d0b1a27dc22a84cb0bda1c345f9828f121a243c25b890a85bb11ec19b846d05ba1c3463c89f7066e212216ec1d3109d035e06b8d4e818305cc06042cf98a2139469441ed809207b403542c98b22165445242c596f605e4594409f827e027a160c33919850aee2bf8407069e000a15cc1f303f2029a158c89b114616544c542898512245423788f6851311b423888f8809f0ac42af884d009e211c27f85d910920df42928dc310761fa424e8c75063e210c40a81ff0089013e42784ff0bb212741bd804f08d611bc4258855063a17dc3ff83191076205442186ef03fe1b5c30f85251091013e027861310a9013e427804f109613fc2c28c9d0a3620541448475087a0ae41df8848857316741bd8cd5069e101c1ea84550d96114c18e86ef10750a26427804f109610f4027884b05720a24158404f86f613fc2c283d712ea0d5450b847519aa10c402742b98ffe124c0b08a5c8563184442b42a989a6133c4f3429d9a5e0e541ab429b88f6115a14bc263023d0a4e2ae82e8851f14a43154289993a0a1e26f86028507371423c890a829f0904057412f80f2027201cc56f175500be2ec8b68805b185410d402b825e1ebc01c802b0f22163414b86bd08a60a0c3ce402b80561e1c37281f9029e1302015c03100060a3c14487910d3e00ac1ed87590b1e0c2c3bc802d0f721dba016c679005e00b412d828705821b92015c2890d421c5434e8c79051e1e44224837b08de1434395802b005a17b42a7858f08aa1d6423a8bab0212123c2498b0301a200f2144c50d05390a0e01780310a0e0a0a0a7c44904e226940cd80b900d500ee6b2849080731ebc0a7812f0f2e00ec24080390c1e1ef201cc44907c200e4083872b0f5209c413c403b8b32112401d427187a229e201dc03b1839053e3d7812f05361cac3c887970b1a09c43ac82890ef208643c68307029e0a4a144c58d06160a2433c871303a61e72138c72b0b6a0f9c23f89d3070a09c214dc7910f2e11c4149ccdd0f0d053e286829318b617b2097c7b50f5e04bc6088732825f00ac0178435025e1ea43c885050ffe0c1c3ce829b0dc2199c10d81ff06321de2097c4351a8a165c015802f0e561ea43c38505025e1e5c2f9879d060e20f43708667029e086c0ff8778825f00ac017812f0f390a9e68a83c4853713fc14d42a18e42060a14fc5b51b210a76015803106f611bc1cf429788da0a5a144c02f005a0c2c144429b805e00c4255429787ae3662149c02b00622ea2147c58d08da0f5c6cc86bd0d4200ac018850d18cd0a0e2c584ac846f07640138368801f003c11b4281801e0aea13dc00f130909e600788c484e3003c349426f801e09ba134c00f1795053e007814e84b3003c1f64255801e36da128c00f1b4109160078db08463003c6ba422f801e35b2112c00f07dd08860078ca8843b003c1344219801e2a6a10bc00f1919085600787808413003c1044211801e1ca2078c00f01e107a6007868083c7003c1f24029801e00a2035c00f00d5036e0f180db17860e545e040db8732036a0f1cb0d16160e4c58441e18ae217420eec085071107562bc82830005074e2c5871083a3003c64c41cb8bb2181a069c5d501a5071647087ce8383175416e41bd865615da0d9c57d10b5064e1958192835f14246d541a58b1a07420cfc5d917d9062e2c68a068023142c0084073866e01ca057c1ff015d061e2988468830714bc21641478b22263a098c50904e104be284896e81ef0c2407b412b80fe30aa094c5bb0865048e03f8dba824301fc578411f80fe0a6a08dc07f0541045e03f829c821f01fc2d140b987be02e2080c32b1b1903f628a8bb081f7175440940f9866e37da07bc5930ced03ce18d830081cf003c0fb877281cb165c2f840e387be10fc01c401780b2)) (q (ReplayFast.packedGroup 6 0x33405c844301660f9423a87a30f361e544ba878a819b05f406684bd0796145416f89a50892229a0bec0cd0796145405c88a6819b033422189a4819b12f416f805b07e6221c06683cb1af602e40be43f3819a12f404d824c87e3120c24941438906050a075c0eb0bbd0fbe0a0847906fa0fca1eec58d07b905a66ed845f02d10fae2ea83ee87cb011c37543dd86fa11b41cb40e594ca321c48c4003800603920d7cc4f035d0f3e18c80dc864b11e41be853301463154100832b028206f40c9868f0d221c0405f866d0d5619341ee823d07362eec0ca81df06da047401f422d87be07520f9c32d0a2e081418b8d6b045a07cc19243c990aa215c307885087870f3c470886d0c2621c21d7c40111bd0c3630683bb061a20c21d6c99311de0054454439d8a5633621cac07f1ae10dce28b800686e3135c2948975135d0dae306891c86af249446f435386a624820c3c8d1109622cc0a0818709a90d4e48188570df6244a198c3eb06d2278c6e34239814619b43558bbb0a7e08e200ac1410b1a097418585ed002a1c3426d8ddc860b03b448940a792d6029c4b242f9919a0f0c47f42bb8b4a31c2154c3e5123503ee29980fa854f0f7c674420b854e1c6a0e3c3e70b82338421483690226071a029c49f0402082a000c00100a50a6600082f884cf0004133428180020e720bfc00102fd04be000812e80c70004031426f800209ba13dc0010f7108fe00084b2810700040414079800201e2119c0010a8503ae00080ea842f000462641eb800231da0f0c0010825001e000800683ab00042bf41c7897208820b8c115042d03961d78c2081bf11a4182408d800216d4372808d154a10aa06ac60f1259029e30989688127251c45f828511b901d60e384b080a315a40f04037923e00ce307891a806300042e6808c804b240430788fc8013164c14c400583d60092001c4d1055100060028473006e15cc15d800100a209ec00284a10aca12fc6eb838a800300dc0018af906e6002400284a1097e00cc29d8af3006227741ca80bd07921ad435986970c5e0002018c00500062be4004815f02aa287452080df0efe340c018405180060d3c1ab83cb116d00de0028009091a01d2000c0011a5e28740388153148100ce5e7800880632be42e38ab2801300142398acf006e001425084bf006608fc27488870012121c21e84f10af211841c54009806622dc001899515d20dac021853b14c600240028031047e024c2e2833115462acc0ed81f3024e275c3118bc5197608ca01bc00500e900ce24c827b116e0f2c4ca8573057615b42bc8033085604b436687f7044209d40ed82cb0716115c001803114c62ba457c8ab30012010c2e383528067126413d88b7079600cc2b982bb071500ce0018a6315f228741fc805100060fe41b980091a3d003e47083f0800b110c4a88033001e1234002400f800a0354019400584f6000c1a78357000a1384072800f006605c409d84f30af611240ce8037014e0eb408f822911720e2c56141718ada15942e880a7850200ca002c033000a1234002803300060d3c2bd84e10b9e039c1d6835705ee05840b1827b014e05c41c581d4800b00cc00280d58ada159406a85d084672a8c548823313f9075627984e10456000c1a7835715462acc5408af313ba075450e400580660dc4001834f09e215e4270856502ae05840b1840707461f4c17b838b00090eb627484e10942152c1d64033888615b42b285d1093207e42508a6907a200cc67e449b86f2017a22bc4570005125e3be875d06161eea1b8c00306e20dcc57740058b86000c57c8af3143a00144ee448b83e6047a244c1390ba111ce02e85c488d32b7405b44679b5a17ba22bc36b06e62b920eac39503a911562e082bc807b16d42138429009600f2211c42313d110e62e38438889f251c44682c3117d095647288e104a910fe309861105a910de2da8d43085510ce27385d2885b10ac5528406884716942d688bc883f0f7c21542f98bc60be210bc4270096085a20dc5610ace10a2208c84119f6214a1b7c36b06de2f9a207c8db058622aa1d0c3a1121d0f861f0840a843706b4285821a881b184447f43ff9102247416188b287ef220c45a82c312510fd6493861312510fc64b1861112cd0fbe287870487530f2c28a83a887db2144027c04f10a50f96308891c87b312745fd43cf90e621ac308886e84fb01fc13e43c391ee0bbc457427d84fa17421e0c60d12510eee30688da876b183447f43b392260ec6306890e84ab09544a1434992f618444be42eb86920772149c29305d50ebe38f871d1b9a072a15dc56d05750b66083810905b10aee2b2857b0af20aea1d3c263022d083e19788cc831f083c351417b82f6063c5d1420f841e0fd41fb8b6e873b01fc666433382b21022162c50f05890b561ce89b8853312742ed825d1afa2ffa13ec2d705a9099e068812e805b142c0ff81ad005a2ffa0d0c1a11281084e1338332801b27a446988b5001a24a20eac27d042620620d0c1a1123505fe0ea802101d20a620bdc17f02f605e45a9417f972205fc59043a191620b0c43f439f923624c41aa88fc872f0f5c1ff432d8492092c035431b89ca13b42a542d585aa01aa0d9c1b3065a2142162c507105906ce19b884482fb355413c40c188a62ffa05dcb2d072e2e540bc8b5e812b18dc27581b28017) (q (ReplayFast.packedGroup 6 0x379c27f849d0bb220a4425852703fa220410888eb0dae0c1c30f87e903dd084641486ef1101000e23d80028417161c2c48585113108261f1840a840f14340d242039bce222a0fdc2e300ed07ce159829683df0dec47b41e9988a05aa0e5c2770395068e23d892680b309ac10b82bd034601620f2c2cb03760a5a0f1c5c1050105de45988d1050a247202ec4830b760174301402182ee005e00b802083bf005c0f941c7802e071a0e8c017070506fe00b832c8363005c1c74199802e0b7a09cc0170271061e00b81d081cf005c073406f802e01ba047c017011d05fe00b827882fb005c1374177802e09a20b4c01704b1059e00b817682a3005c1284145802e0912097c017045d03ce00b80f28233005c1124111802e088207fc017043903c600b8218806b005c01a40c7802e32ba035c0170429016e00b820880b3005c078404b802e07a2024c01703c500a600b8028808f005c035401b88d602ea00bc0490bf2005c07f805b0f75005e00b801b0a26016200dc0170096011c2f7801b018d03fe3dd860f0f5903e60ad83e081b70c240ff825d14460bb202cc0590a320f4a02ec4df05ed012607c87c08037121c2174017809203e43d682e500b201746b1825705ca358c00d87c10c221ecc6a280dd0f16005c1ac824101b503e602480f900ba16e426240f98096011c2418d588093012408c80f90f76144c07f40f98222105c07c411980920b1c02dc00100b504463e083370e99012666d80010092016e3e0860d0f65012602d8049008e017400080f90f76144c62082e1191617bc2b08569057a0cfa07fcc410eba1e8c6458d630efa37b439b40f980ba16e426140eb94ba1024552842481d3124c0a98b6281c30ed448140df8c1a24ca068c36b124102fe23e88e1069102d623e82948167034404e40a187ae132203cc48113fd01d669b8075068202d203ac0b306ae01e418580750142236203ac49700f20c2c05983570a7601d445640b98a4a0de41df83b8816701e418588cf0bf2125c4218341016502d605687bb10aa2444059c47f044a007c04140ad86ae252a041c0ad01f101e603c803f1106020c44780a189022d0c1c88608810701e4000801880f3222401f8883111a1d74309860f1116223c03ac4430b6212045168488807f21dc446887f028217ac22c86cb0d9e19b4355864f192e20ec23c814104020cac0c985331776028c5f7839b18761b5405f836d047a065413081df023a1d6401f402f954200ba030c44b0d19017e213841b07be0aac53940558b3a28042ce843d00aa375c47382dd093219fc1e940558b3a10f453983df0bba0232028c3df0859000e2ca83d70b5a096c001404d883a03aa021c0e915d500c60f08494805716d42e887c30cc9009e01381be804300ac18b8021137e026c01880431b0a042c38583a5079631b2021c031178e067418b82050db230244df4031862e081436c89bf03de0b7c18b82050db226fc0f7809b1b0a041c11783a5080a1262015c3170136081465b402184e6051453240078cde1b2435d870304fe051a000c4b70086000406688f9086a12f405982df000e000403084b70886033423d802112b625344ab89550f8e162c297837d0b56141c138849900d60ef408c805f06c20d8c1b2802b11861be419a87210d5a114c64980a1094e01d402a402b83d2044c21b4021800e12f405982df0002110c0668499077a23d4297847b120227ec0518846800f000466d80cd1205000621a84bd01660b7c026802b00c2336c2da8443019a06c40be8271093201ac13e80b5000200c43fb8111022601441088db51bb500062a08545097a01ac25b81b1000e04bc108816b187a03fc5198083086e05441c5872700020bec0bd40078a8215142a484bd00d616d40d88021040a001c6ef844700f100862da84b70172081c1018add042a0d0401040b98a8a152425b81b1000208a4393873b02d2332421b40b58a8215142da827d097a01ac25b81b1060e037c07080010e4e02d422380b900f301e41c440b5877a11d425b8113012a0e2c1a980b5030d0386190820704062b7410f8215068200843fb817f02cd00862158369004202da06fc5410a8a16d413e84bd00d612dc0d88317025e0384000829905ea0bc40b387f701bd038618385b504fa11d439380b90fee044c34481670b0204fc0618833127a22fc488894b0dee215205cc5b5086e111c04781dd02cd02d64ba80e1136626bc53a8370809b12dc021c29f0e4e274a015c0b3097a0b7c221849902fa11d405c8061016612dc66d844303620ef41e884350de200ac021843706c21c9c00081fb009a02d44d189ad133e25e4295850d07b102d605a8971041625ca05ac3790a5e0edc3548c9b18b2167c1e2899a809b260c4c4896d0b56126a021c1e9122a22d44918907125a1f4437c402b816612f4110812d02fa10840d880310232152405c80cd00c20d7c2e184b70056110c1b780b516ce2d2405f819903ca194c1a88a9f0086013421c8bea86df018448a4351816a2d9c05f881106de0d445f0417d816612f416f84430925018622180cd036216641ef817d154a0234030417d8b32110c53940b9816616d422180cd036202e42cc86dd07be29cc04681388173336c21a80b3097a12dc22182df092611d405c89ad133a26844c3871b0b561b5c5f98c7110d102e623889148167) (ReplayFast.packedGroup 6 0x209c41580bd1045020e05e804e8103003c0408d63106102060078203001e0204494890f06fa020c47f8479012a236c18c87ff126627b448e4095810224a4487837d0bb214940ff806d1265020e6758c751b861fa448e88db11160c1c499814101ed02064878525001e375446d8de70bb607fc325888b12660974036837706f223fc28c87e908ce04fc0ae82ed07561a3c1a780c080db1274282804480bf07f442940538afa09b40778168801f0204309890f0102184c04188bd0a7609541938483001e14e4429805f1276028c23c81c900a60f5c48e8143087a0a9c63982371675014e04086130a7609544298083117a0c9c29c893b0392014c007805f08f20df4051812909de120c2ea809514c2222c12d858f00d902562ea813f0cea0bcc22e8b3b169e076436485e718de222a041c0530a7623b412a405381021404309853b04aa014c2de885302f6334427689d280a7020430988db0102184c45e85010baa14ec12a8327001e147c29c890f10a6017c49d837d00a5020629d82551a6e017c29d8255128e244442a80a3064e14e449e81290646120c03d88ad058222fc290823b0dd214fc64d8bba80f701ec34786cb07dd01ee100823880bf14ec1fa892a80872e845a8818117b900ee01d800f08fe33742f08d9d13a604642428cdf070a139427c84ed0e3207cc402805f047e0d74222848d03e60cfc05d81a1022202540b8804303220e6417c404384ce05740df81b5045100ee0218805000200ea021c04308fe07cc3f34043808634dc6ce833e8087010c03d8d9d0c6d01ee23f8ce313d1010e6b9847f13a6337c1c2808502a6010c0cc8cdf08fe054c2a389d309ca367408c8157042604942fa807480872bdc16d81f102ae06c2007c47f0086017c4e984ed19be052c6ce813f100a14ec66e84fb047e091c03d848d0102003c0a381af017611c416a88c911e202fc2d6825f0e1e0f0a040c081067e27a44878083009d091e4e984ed09f61394402847f092a055c2fa8254847f11fc1c283e71bf20da421340438a7600ee23f8cdd19be010c68d803b13c107ce0218d1b092506de2e0823e834f234448280bd122905ee49488db017a243a0b3c31302a609942ba412d8f4e22ea095c1ff093a175c02241218112086a08fc49d06aa0dec28481ff07ae176c05281ad00121b5c38185ff0c3d019e0a08d5e80cb047c0fc839480b7019c15c8039808e023c245403184ca00e42f1807f004600c201cc4990047336c02d826500720c0c01185e303c601a408881b700c901a62f181e304ca0c0c3f181f3034e01960a4806a80b700e41a187e2807301fc0b383430046044417f8265007201660a98059025500e617f802300fe059c4f08251007101660f8811680733464132807f00b613e418a83cb13a605ec01c838a8047099403f805900b616fc0b380690046095c61c8c9480b30194132807f0bc61f8c181812d048e0d0c12285c103e6048402c81590466377c3ef4247825a091c3f1412d84ca0c0c3f18b6b025a0482123c06504ca091c1a140238046096616b8257820a0482128c26504a2045c08d813d03e20442128c13702220994127c1f90915091e22a824585960b3402341eb99de16cc22641c787be2cd40f586cc81d710f423f8cdf070a017c07581530d9a071c2484027804e0d62121c9a9005a26c20d1c1a308f624a20d1c611034509060518852847b08f405188570c1a215211ec9130c1a2442117c91307622442112c47908f6244a0e2c1c5125908862cb8dd71369087e48689110c1e244a06ac92b01aa249a10ec47108de2452053c1351b15003e00780a681c303844804041808225820b8cb8f16a205e45d0402387a205fa00ec01d004617040b8421985c232240f88228841707dc0cc89a483b71b443774037806e24820e2c3c11255070e10582b0800b0adc00241af8b8610fa0d5c515074500d60738035091d06465888afb03222c120a3c1c5132d04c64c688e9113a02bc41c405f887a017a075c3df01d504965ea8b8d03222d2a074c2470caa317a067c46b035e373a05ec32b06fa11e40a084030ab215342a9855b135502c623f8cdf070a03a2016c0bd00820054067802d079614541d1809904a60c6a016c041019e022405e80150a2a24841a780b10fd2322c183888f106a00b446f40b1824a02c2067c04101fa0052058c0b1111d02f60208bc7002902c64a580cf1069005605880150082005c46f40b1808202c46a2888f106a24841278a0b017a0496236894a817b06b46678bb48163095400a80410a32322c46f4015911e097400a8835061207fc6ee86d70ddd00566b182e31242005449089b70a0e11b41d640159ac6127427f801510e6100c4bf401589fe12742368015107e100c44b408b88da0052038c3171ad50106490890300e211ac1eb859312ea02c41bd8041077a10c423a848e80e322443b68769113e0dec1aa846b05920f5c10c847502621c6c0588041017a1b5c36f843106ea0ef463c86bf1afe051c09280711b36190434c86330c4e022c0ed820d0356070c10e8d81078d087610681db0a76090c24886c506be2eca092c3d708d60d540a3812507f908664ba889e81ef0f5c0ff825d01ee0bb4347869108a6186c5ff83fb08b507360e681a6842f244c2af8906842b1034481421184220c646f4891a8423358c0f7c917122a)))) (q (q (ReplayFast.packedGroup 6 0x336c1938acd09be13b4039801d054e1fac0ce848f08120f4c0af83aa803b0014241807900de01cc19d819d007a0ad40158cdb186e00740cd810b064e13b44e9848f07a6331457188b9031e001403d8785026101ee16281a7109501e60398483159a16ec160819b066101be19384ed19b6065c4e9800f00dd01ce66d80bf1a6e065c037807b017e34dc21e8443091a31cc19384ef09062b3466d808702aa0c0c0ba87eb1af601cc040800500f1021e00280bf1a6e10f42218c73064e336c241831f00e6020403cc07910d502062f583f5121a06a4428407b817e34dc21e8c73064e336c241830702c60c7c039c07300f2249c4868289035101e6002899112c625ec4d3846b035101ce002886710be218c435820710b101be46c8927121a064c428406d800a00dc00080ae80cf061c24a405d800a08f41204055829a01e2028c005075e252a027c005015d012621e80b08087052453240418dca07e416c402d8972011a014c1c700a1004e12e832f05d100262e0822c800b001466d80091ac620bc002855f1ac6379c004805d128200b426f8c8b124e17d41838c9d0a7202d40098041102e00a443d404183fa176449888d91236243449c850b04ba0f5c1be8054805b0c9c0024029837a224a009c00500ba0fb2004c00500ba003a002c049005a379c0218d6300820c6400280091052245c44088f7106e23441bd8ded0bf604aa004cd630086379c0168041000a0c64183847b001219bc3678c970aae25d446a4009919a23ec43e8825041e37b2002c0431bce0014014802d0092010400485130632004c07e81630132057424c84950152106405240098632003c6b181c30bb225044448931105e246c46c85a5093a142c1eb825d1bda047c0ff80090bf623f466c834f0a320ddc1d14041800a003c024802d008611443f48de90346010448d40498ffe0c64014843d091e11d464e851b0ffe0c1c24c8ceb0b3a34fc01680050086003c417806711fa2364205837b03fe0f5403d402d800a379c021802d1a7e02e2014c0431bce00a42ce802d00861144014859d00920844002831918ea37a423d80408093358c014859d1bce010c01680290b3a0ef40218049009e234446a88d90796233406788ce809f00140074049800a003c02780491bce010c5c5890d0796242447a811f10fd013e4138049805216740028043009220c441683bd10521844067882f07962092024c0290b3a00146f380430092222c2d2806d1132013c0c1406d800a379c024888b0b4a07fc297804306fa176424e850b0da60a82024c043000a0cbc184852f08ee332c0248c970a161c9430085a51265015624f85a7073901262978080805300a46eb800500920aa449040499bce001401485ef0a3617cc6eb8a01008611441eb800f048625042d28319073e24c446c8889001220ba020c00f11fa25d44984029940210f410485f302c210f402a8492800b379c2ee85971a8a010421e87ff1a7e327410484df09ca139c28d8067093201b40ad810302ca01cc67285cb19e201bc53480cb039e021c01480490696001425a40738082351421e85970412019c24c8d3f155216cc11083d280db04d40f5406782c21ffa020cd450086379c033804110fa23ec6b183cf104a01cc46640679bce010c2ec845106f600b403382111102245c4688d63086a20a448d81ff0a4601b2033c0431bce02ec4428d6301ba0f3c416830711aa07fc12e80668177010c6f3802d008611ec4ba402d805a24da021c043017624a4060892d0c22249c2898c8b068103060608d63008624b4469832f1bce20ac4918ded1105030618c8c148177010c1e78de71ac624b4491888311a620ac039ca231be1010e6f38d630086144c6eb847f070a363c667803500e6124c1c384f90ad200ec222811109721c9c0f38115039a00a201ac495091e0c6c09d8034814b0d0405b4043808611fc039c46302ae1bca021ccdf014a11fc24a80c1146633741c280bb06ba37541a08073073e010a060c493017f110c00740b9801e2512052cde71ac6375405d89210172223c46f8835126e085c05285db03fe142c24e86d71bca215a05dc43d0ffe167407c82ce81733374481405399be11fc02981b6816b16142c488a0815f034448f4095816a25dc23d897e8107088c46f408183fe0df42eb8ccb09b2325c38e85c880f70cbc5e9404f8e3a31946cb4015865601ea007c00f002a020c04080951ac6157c05783190ffe0a1c0f78475009e03b44ba8908815f00540078083010202541bd8d630a06013c05c80af0dae02ec05f88230dde235205fc0bd0656209c6f68908817721dc05e887e815f149c2ec861f0a9a02ba05cc1fd0402208a057c5270bb234f430f8283093a15642a9855b0202235204acd630abe14ec415888312460254469814f07d902060408611001e02bc6b18834815f020c0408611111e005400789370dde1b5c35280af125a375446f80db1bda06340c480b9122502be24e888f0a0617641bd802d0ffe0c6446f81ff015e14f430f40839bce003a00ac00f1bce003c6b180810c2214ec0418215111e20d449b8a0119d631d400a856711be24b4606813f01b5020e04180958632120c14340839ac60e4c05d8083012a0c1c3f48d6906460e32041c55f10fe220c04188768177157c48489230106235204ac53b07da157c6b1839311d6) (q (ReplayFast.packedGroup 6 0x9ac532804302a2005c18b820502b2004c0b1801b80c21262001c00f040a0c5c09880ab0016054405f80170bc6000c152826b05fa040c070804f00862994191837b08d60f5c020801b009a029c3fb8013093202140a3404d82de0614026806780ba0402026cb4d162a2ce413f888e803704fc081847502c60564080805d16622c541568b3f023a08d43248c5e8007003c1028317026202ac005847502a202fc00b810301c2013c00182db08d619bc5e48ab1168e2e743648179171227a421186cd0032072c5b64013826e05c2005c205062e003c09885e30156004c532800b0ad209ac02684928027003c1028317026202ac00b80bf01c205440818493002601c40718107009e019c00d40138bc6004c0f9841d082a10f4135807903a9004e18b800f017e05441028131015603c4081820d163a03dc0718301020201741128013166503de18b800f040a04c405580f6820f112c0af40f7817e054418b800f02060814098801702020174112804716be112c06e40f183e233fa05fc00f0299023e2e08441020e044c204808f16c5018610285e3028e057c1a380608153045434580e3033101061358a65027e11ec14d8c17001e005c1028317015204c41358c5706460a3c6ec8a650c1a24ec016811f088a044c0ba804103b902a605d82bb0055021604285c108aa02a407c848705d604b409340a9893211140f6408f868a107a014c43d005100fe0b380308007023c07b803f01e227a4211860d003222f419a80030bd602fc1d084650e3a31942b1813f01c9000e07889e901ee183445e8335084600fc007800301520e841be84650e421c7430c818301c2049400b8c73082201741a1883113de0faa0c1c50d0b4103c600e8002807f000c00e803f13d2108c0758a550a5e0e82001c00f029a000c0c1808e800703dc4f483ff0006074c047400381ee27a430688bd00320ffc18385eb000603c41fb418387fe03dc1c0808b081d023e01d83f680ab14ec02a4007811e001a04fc09f000d04ae0958006826b04d400341818356001a018c031000d04c60988006824b0494003406b80d6001a016c02d000d001629d8004806b00d400340238046001a0bfcdb9000d05ee33d800680e301c4003417586e6001a0b9c6ff000d033606680068003000400340ef8a7603ba0b8c1df000d05a61d48006806f14ec01b41658866001a0b1cddf000d058618d800682bf06fc003415b8a7621920abc17f000d054e5e38006829f2694003414d99b6001a07ec0fd000d04460888006829735ac00341478466001a093c6e7000d047e29a8006822b145c003410f8a2a001a085c24b000d03e61e5800681d30f4400340e38492001a061c307022902a62c180a8817f03dc18788310586047a054c58f111500fe07b803f0616103a04fc20b110d001e07c801d000d01d62248499079a012e02580e280df01d405f4069862201a202cc15700b101061f4810e80670c4c12c402583f2042a009c12701d1001e4a280330bf2001c054803711c209ec00980a911c200cc00385f9006e112461b88890b1e16dc2cc85d105a60b4404f847b00de06cc0a0830b051e030c49c802502760102009c0a911c200cc00385f9006e112461b8889013e1c74601814700de05041858012828f02a44708033000e17e413d8036808304bc25440338066010405440e387b6038c0838cf08083010447040f9800e246a04fc09f000e246c66e8048813f001c48a801d000900ce00380330151022e0a0808b0616097426684cb05da328461f4007829602a44a280f91112001c4938d9d19ba337c46c81b3013e23f2003c0f91112052c4a280a903a611ec185830f11b220bc00b88fd000e24c207cc14b128a051c0a580a9117600ec493894508da0f5c19a85ad087603e20a5c13d1282052c45d82ef00aa23620a5c32709da02a415288ed11b21ea4428890d13a6249c19285e90179051e054860d1282050e2218c368267161c1cb4067826610640334139994600aa094c0bd017503ae05c83bb11bd023e66e80ea811b038c2cc843d14e60f7c047813909320f34046401d8252120c21e801d092501ae0188167182501a610285e303c601a40dc806a826b008c095413184961b6a020c04101c504b61a6842a817f00fc44140a3866e02ea02ac05500e704a405f813480ab04c402a88ed064e04a424181350a720c8c2218851121a0fd4051851f09de137c1be8479127204b424f8143105e0c5c0eb80731675050e0fe81c10cd104c6098813d8252110c09a413b833a066c0e84135803a0fc2098c00f015104ae129843280630c4c018405380a600ea092c43d1349047e060833910e904560788074812b040c04a84790765043e1b38172821704f402340d5851a0a42002c00501a9040e00281c4812b001404a4101800a08ba07cc005043d038600280e0815b00140564075800a01d201fc005007d03de002844e81df00141e44037800a00da049c00501250096002802481bb00141c540db800a0aba00cc005003103460028934819f001441940cb800a2402060c005117d02ee00288548173001446e40b5800a2442058c005129502be002896a815300144a140a5800a0c82043c00512a5020e002885c810300144af407b800a247a03cc005021d01ce65d8709067901be002808311b100f6002892a805700144a3401d8906) (ReplayFast.packedGroup 6 0x4a005c0030002004401d805d00860eec008805d000e003401d8015003a00a41ed804d07ae135400540158006001400880cd002a00ec02e80430032026c18640198006005408780f91c0a03340028307002205a41d2837f01fe093c032819901aa2c3c1ad4015800600441ed80fd00220014183812304c60264007c039002900160018005021e03e4702801100fe006c0018019001e00140668011013205740aa8159006200540214019800a004400c8003021e03e4702807f003705a414e837f006a058407f81f7033207840a740198006003c00f80b50a5e001c01e8005019a00ac2d280110136026400c8a55017100660018313026a2982007c00f000a000c0668020802b09141d3400f8006003c0088005019a01ac00a803b0082002c12f832900320f6c02640198b1a11b40504015800600441318005019a003c03580f900a60f6c02784790316143c00a84310932027c0cb80f30326205200ac00306fa11e45fc86c90d760f5c236858d01f20f741fe80f5069e0ae40bd8181013602641268160801f000c0088005019a178c02e8313006231cc0338b4d08da018c02d40058006004400c8263001e00141898031004606740958a6100b20662007c01d002a143400380270022003c017892907b6247402b890e801f009c0358007004e015400a8583003a1434003801107b608742f6870d18f2006c6de800e8037183400a4019804e001c008805d001a00ec00a83db03a6013200ac01107b601ec003801f004e00ac2d2803d003a37bc05d40118022000c00d80010031004e034806716a90046001801500260b14008860d0bae00040038053125220c406f852f06fa127437786d700be187a00ac003002600442eb80b5019e14bc000800700aa0df4068849d0dde142c36b861f03fa02ea009c0030022001400980b9016a0974003803d08ee000401585a502821c3c05d4013800a004430680130e1a306400a802700d6001c2ab8928804f000c00040138006163c009801d002a060c0008021800e015200ac003061600040354013800603e40a98acb087a13b404f401184ea0114013825d002200540098027009201b4025868f003e141c24e8027004200dc0378060806f02f401b406f8006007c0b9801d01f600da025c04b05cd01b6100803680230114013825d04ea012400f820d0a1e07fc0528013035a076c0088d670cc603d446b821b027e02240b64045803e008413a804500c2030c0a88015006e14cc0fe801300061bbc06986e1003a199c090817e808b007c00280150a1e00841be85d5006e004c29981fd093a011202ec00300b900a6006846f0085002e005802880cf002c033406b801603aa034c00b01290186005892c80bb002c03540518016014202dc00b00d901560058102809f002c027405380160402026c00b02ed012e00581fa8093002c05640438016024a020c00b08450036005800c807f002c03b403b801627a201bc00b10ad00ce0058340805f002c4a440278016237a010c00b1225007e00580b08037002c4474015801620d2009c00b126d003e490800b80060532004c19d001500160208003800e01cc00280090006007c03988de80070054307800f00260c4c1328003028a00cc02d812f088612640ce8155018e0e92009c055111e01540018021106a215c0fe852712ba005418785d512260df40648936801301cc00a860f002a0b8c4898009015a0f6c49080130d96368a009c937093a00544898501033e215a004c003002a244c280800f034a00dc3728d05027601d2001c073002a183c00e8007125a009c4908003002a11bc41a83db111e2fdc38a801508de20d42808857063a257429381fd005d000e0138007003a00542808003003e24b449088df08de0f6c00d888f0b1e17b43868c791832237c0a080770525000e00185e3004e007c4908599002609ac0044013803e009c0098920804f001c0028015003a03bc3078304803f183c00ac01f01620054003847b00790056003803d004e00540678505003e02c429180b506fa00ec336861d0e4202ec30081fd0aa100ee63180ba804f007c05180b0802b0054003803c802b009c01080b50172005405d4027804e007405a80ed0175009e00784430b6a01ec1ed859914e61744025819d012e023403a84a909c613dc013815b0455007e02a80db1a6e02e405a81290079007601f801d015e34dc0a6808100aa233401d8082803b00fc4818043003a21f401f8903003e233447b808b1a6e23e2021c043001e0f6c0248143115d012600f82a505f200fc09e8902808700fc0a68902803f00fc00f890280830004001403f807e032c3078000807f17e4070403b802a021a00fc0550299001e23f85e102320e1400f803f008200ec1f3800700f205f2020c00f007f00fc0ce8cdd0002110c6a9848e807f014c66e84930092110c03c402993d222f430680c080370c2c0374017820a045a005c19b02ad000e0018d6f062e081400580551a9600fa005c0031ade0524007806900d5000e0078003017e02a40724003817e005c001800b002736d42b485710051002e005800308ea054405f800f022a005c18b820504d60bf408180e100862994191837b027e004c0b7801b0296040402e843d011e126419982a304320ef41a3845502ea043428f81950d5e0ee200dc26b00860544083801a8027))) (q (ReplayFast.packedGroup 3 0x3a40828156801f000c002830700220034011813900a2003c3068042801f000c00283070022003407482630246003a006c003000a0c1c005816502c60044006826500a2098c013830d008500360018011000a0c1c127800b001a0664018801301b205ac03e800703d1004e1278047004a005a006c011000a0c1c12781990931002e00283070022002c091800d03ca025c023400d800600340488011000a0c1c005812304c6055c016824f098500360018015002202740ce80310066000c00a80b3013a067424c801100620314005803f001a056424a8419016d00360088263000a0c1c521811b0fbe001c2e082bf0832) (q (ReplayFast.packedGroup 2 0x4407a8109009e001c06e805501ce000c00a801d06f6002c00280110062125409c84750265002e00180090022042c071800b020a011a005c0030012038c0028307001606640b740098006002c0028307002200340048227037604440cc828a8013000c0028307001a002c0078013001205ba009c0030022) (ReplayFast.packedGroup 1 0x12005406b8009000212640fb81988003000c0008011000a0c1c00a80090016001c0fa81990461001e2188009002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20633 : (runProg 6 (evenMask 217) (s20633,get4 s20633 0) p20633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h100 h103 h107 h110 h112 h114 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4692 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),Z6092,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2161,Z3237⟩,⟨⟨(R u65 Z214 65),(R (R Z5342 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1308,(R Z6386 u110 110),Z1308,Z1308⟩,(R u112 Z2430 112),Z3577⟩,⟨⟨(R u78 Z472 78),(R (R Z5596 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1497,Z6728,Z1497,Z1497⟩,(R u53 Z2755 53),Z3839⟩,⟨⟨(R u15 Z714 15),(R Z5762 u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1905 117),Z7193,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2946,Z4382⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5089 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z6174,Z1113,Z1113⟩,(R u107 Z2233 107),Z3351⟩,⟨⟨(R u15 Z290 15),(R Z5404 u114 114),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1339,(R Z6477 u110 110),Z1339,Z1339⟩,(R u121 (R u117 Z2544 117) 121),Z3675⟩,⟨⟨(R u4 Z557 4),(R (R Z5616 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1548 u96 96),(R Z6913 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2807 53),Z3884⟩,⟨⟨(R u1 Z819 1),Z5830,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1963,Z7453,Z1963,Z1963⟩,(R u121 Z2982 121),(R (R (R Z4447 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5209 u32 32) u87 87) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1186,(R Z6278 u110 110),Z1186,Z1186⟩,(R u107 Z2272 107),Z3417⟩,⟨⟨(R u4 Z352 4),(R (R Z5442 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,(R u116 (R (R Z2715 u100 100) u114 114) 116),Z3726⟩,⟨⟨(R u15 Z615 15),(R (R Z5647 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6979,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u116 Z2891 116),Z4170⟩,⟨⟨(R Z915 u114 114),Z5958,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z2052 u48 48),(R Z7663 u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 (R u107 Z3041 107) 121),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5266 u87 87) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),Z6332,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2342 u110 110),Z3527⟩,⟨⟨(R u1 Z395 1),Z5529,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1446 u96 96),Z6630,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u117 Z2738 117),Z3783⟩,⟨⟨(R u78 Z690 78),(R Z5697 u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1765,(R Z7078 u110 110),Z1765,Z1765⟩,(R u121 Z2930 121),Z4282⟩,⟨⟨(R u4 Z982 4),Z6036,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2115 121),(R Z7799 u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4548 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),Z6114,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2184 u110 110),(R Z3261 u128 128)⟩,⟨⟨Z228,(R (R Z5348 u32 32) u96 96),Z228,Z228⟩,⟨Z1313,Z6416,Z1313,Z1313⟩,(R u112 Z2487 112),Z3589⟩,⟨⟨(R u78 Z485 78),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1505,Z6821,Z1505,Z1505⟩,(R u53 Z2759 53),Z3866⟩,⟨⟨(R u15 Z719 15),Z5767,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1919 u103 103),(R Z7244 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z2950 57),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5117 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,Z6206,Z1124,Z1124⟩,(R u107 Z2238 107),Z3357⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5414,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1349,Z6497,Z1349,Z1349⟩,(R Z2582 u52 52),Z3683⟩,⟨⟨(R u4 Z564 4),(R (R Z5629 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,Z6929,Z1566,Z1566⟩,(R u53 Z2817 53),Z3891⟩,⟨⟨Z864,Z5834,Z864,Z864⟩,⟨(R Z1974 u110 110),(R Z7483 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3003 57),(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1221,Z6302,Z1221,Z1221⟩,(R u112 Z2280 112),Z3425⟩,⟨⟨(R u68 Z366 68),Z5506,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),Z6570,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2722 53),Z3737⟩,⟨⟨(R u78 Z633 78),(R (R Z5651 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),Z6989,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2904 116),(R Z4190 u87 87)⟩,⟨⟨Z935,Z5974,Z935,Z935⟩,⟨(R Z2056 u48 48),(R Z7693 u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R Z3076 u52 52),Z4482⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5290 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z6340,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2347,Z3538⟩,⟨⟨(R u65 Z424 65),Z5549,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z6638 u110 110),Z1470,Z1470⟩,(R u117 Z2742 117),Z3791⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5706,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7120,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2934 121),Z4309⟩,⟨⟨(R u68 Z1002 68),Z6046,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7812 u110 110),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u64 Z3173 64),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z6126,Z1087,Z1087⟩,(R Z2188 u110 110),(R u64 Z3269 64)⟩,⟨⟨(R u78 Z256 78),Z5362,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1328,(R Z6434 u110 110),Z1328,Z1328⟩,(R u112 (R Z2502 u110 110) 112),Z3595⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1531,Z6853,Z1531,Z1531⟩,(R u53 Z2763 53),Z3875⟩,⟨⟨(R u15 Z723 15),Z5784,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1933,(R Z7261 u110 110),Z1933,Z1933⟩,(R u57 Z2954 57),(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5124 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1128,Z6234,Z1128,Z1128⟩,Z2242,Z3375⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1370,(R Z6517 u110 110),Z1370,Z1370⟩,(R Z2635 u52 52),Z3689⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1570 15),(R Z6942 u110 110),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2821 53),Z4128⟩,⟨⟨Z887,(R Z5859 u114 114),Z887,Z887⟩,⟨Z1984,Z7502,Z1984,Z1984⟩,(R u121 Z3026 121),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5243 u32 32) u87 87) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1231 u87 87),Z6316,(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2295,Z3470⟩,⟨⟨(R u68 Z373 68),(R (R Z5511 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1429,Z6602,Z1429,Z1429⟩,(R u53 Z2727 53),Z3749⟩,⟨⟨(R Z651 u79 79),(R Z5660 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1723,Z7001,Z1723,Z1723⟩,(R u57 Z2919 57),(R Z4238 u87 87)⟩,⟨⟨(R Z964 u87 87),Z5998,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u112 Z2076 112),(R Z7708 u110 110),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3101 u128 128),Z4504⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5311 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),Z6362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2365,Z3546⟩,⟨⟨(R u65 Z431 65),Z5584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,Z6656,Z1475,Z1475⟩,(R u117 Z2747 117),Z3806⟩,⟨⟨(R u15 Z706 15),(R (R Z5726 u103 103) u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1831 4),Z7132,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2938 121),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6069,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2136,(R Z3206 u128 128),(R Z4628 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z6142,Z1098,Z1098⟩,(R u107 Z2222 107),Z3331⟩,⟨⟨(R u78 Z269 78),(R Z5376 u114 114),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1335,Z6463,Z1335,Z1335⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3635⟩,⟨⟨Z546,(R (R Z5612 u32 32) u96 96),Z546,Z546⟩,⟨(R u78 Z1536 78),Z6902,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2787 117),Z3880⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5788,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1942,Z7304,Z1942,Z1942⟩,(R u121 Z2975 121),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5155,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,Z6262,Z1153,Z1153⟩,(R (R Z2267 u43 43) u48 48),Z3384⟩,⟨⟨(R u4 Z345 4),(R (R Z5438 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1377,Z6538,Z1377,Z1377⟩,(R u116 Z2699 116),Z3696⟩,⟨⟨(R u68 Z589 68),(R (R Z5643 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1592,(R Z6955 u110 110),Z1592,Z1592⟩,(R u117 Z2843 117),Z4142⟩,⟨⟨Z895,Z5872,Z895,Z895⟩,⟨Z2001,Z7570,Z2001,Z2001⟩,(R u121 Z3036 121),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5254 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,Z6324,Z1235,Z1235⟩,Z2319,Z3489⟩,⟨⟨Z384,(R (R Z5517 u32 32) u96 96),Z384,Z384⟩,⟨(R Z1441 u96 96),(R Z6614 u110 110),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u53 Z2732 53),Z3776⟩,⟨⟨(R u78 Z683 78),Z5669,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7010,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2926 57),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R Z969 u87 87),Z6006,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2093 57),(R Z7744 u110 110),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4530 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5329 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z6372,Z1299,Z1299⟩,(R u15 Z2416 15),Z3566⟩,⟨⟨(R Z462 u14 14),(R (R Z5590 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1481,(R Z6674 u110 110),Z1481,Z1481⟩,(R u117 Z2751 117),Z3830⟩,⟨⟨(R u15 Z710 15),(R Z5731 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1874 53),Z7179,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2942 121),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z6082,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,Z2151,Z3211,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),Z6106,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2162,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z5344 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,Z6402,Z1310,Z1310⟩,(R u112 (R u107 Z2433 107) 112),Z3583⟩,⟨⟨(R u78 Z473 78),(R (R Z5597 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1498,(R Z6744 u110 110),Z1498,Z1498⟩,(R u53 Z2756 53),Z3854⟩,⟨⟨(R u15 Z716 15),Z5763,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1907 117),(R Z7198 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2947 57),Z4406⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5102 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z6176,Z1114,Z1114⟩,(R u107 Z2234 107),Z3352⟩,⟨⟨(R u15 Z301 15),(R Z5405 u114 114),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1340,(R Z6478 u110 110),Z1340,Z1340⟩,(R u121 (R u117 Z2550 117) 121),Z3677⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,Z6914,Z1553,Z1553⟩,(R u53 Z2808 53),Z3885⟩,⟨⟨(R u65 Z840 65),Z5831,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u110 110),(R Z7457 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2998 u114 114),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5222 u32 32) u87 87) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1195,Z6284,Z1195,Z1195⟩,(R u112 (R u107 Z2274 107) 112),Z3418⟩,⟨⟨(R u4 Z353 4),Z5444,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,(R Z6554 u110 110),Z1398,Z1398⟩,(R u116 (R (R Z2716 u100 100) u114 114) 116),Z3727⟩,⟨⟨Z619,(R (R Z5648 u32 32) u96 96),Z619,Z619⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6983,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2895,Z4174⟩,⟨⟨(R Z916 u114 114),Z5966,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2053,(R Z7674 u110 110),Z2053,Z2053⟩,Z3052,(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5273 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1265 121),(R Z6334 u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2344 u110 110),Z3530⟩,⟨⟨(R u1 Z396 1),Z5530,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,Z6632,Z1447,Z1447⟩,(R u117 Z2739 117),Z3786⟩,⟨⟨(R u78 Z692 78),Z5703,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1771,Z7098,Z1771,Z1771⟩,(R u121 Z2931 121),(R Z4290 u114 114)⟩,⟨⟨(R u4 Z984 4),Z6040,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2117 121),Z7800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u117 Z3149 117) 121),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4714,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),Z6118,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2185 u110 110),Z3263⟩,⟨⟨(R Z249 u14 14),(R (R Z5349 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1316,Z6418,Z1316,Z1316⟩,(R u112 Z2489 112),Z3591⟩,⟨⟨Z490,(R (R (R Z5603 u32 32) u96 96) u103 103),Z490,Z490⟩,⟨Z1507,Z6823,Z1507,Z1507⟩,(R u53 Z2760 53),Z3868⟩,⟨⟨(R u15 Z720 15),(R Z5776 u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1924,Z7245,Z1924,Z1924⟩,(R u57 Z2951 57),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5119 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,Z6210,Z1125,Z1125⟩,(R u107 Z2239 107),Z3359⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z5418 u32 32) u96 96),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1363,Z6500,Z1363,Z1363⟩,(R Z2583 u52 52),Z3684⟩,⟨⟨(R u4 Z566 4),(R (R Z5630 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1567 15),Z6934,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u53 Z2818 53),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨Z877,Z5835,Z877,Z877⟩,⟨(R Z1975 u110 110),Z7491,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3010 57),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5237 u32 32) u87 87) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1224,Z6306,Z1224,Z1224⟩,(R u112 Z2281 112),Z3462⟩,⟨⟨(R u68 Z367 68),Z5508,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1422,Z6572,Z1422,Z1422⟩,(R u53 Z2724 53),Z3738⟩,⟨⟨(R u78 Z634 78),(R (R Z5652 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),Z6992,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2909 u128 128),(R (R (R Z4202 u32 32) u87 87) u96 96)⟩,⟨⟨Z938,Z5978,Z938,Z938⟩,⟨(R u112 Z2070 112),Z7700,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u116 Z3087 116),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z5308 u87 87),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u121 Z1274 121),Z6350,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2353,Z3539⟩,⟨⟨(R u65 Z427 65),Z5564,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R Z6640 u110 110),Z1471,Z1471⟩,(R u117 Z2743 117),Z3801⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5707,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1822 4),Z7123,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2935 121),Z4310⟩,⟨⟨(R u68 Z1004 68),Z6054,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7823 u110 110),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u64 Z3174 64),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5057 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z6130,Z1088,Z1088⟩,(R u107 Z2216 107),(R u64 Z3275 64)⟩,⟨⟨(R u78 Z262 78),(R Z5369 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1329,Z6450,Z1329,Z1329⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3596⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u78 Z1532 78),Z6895,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2781 117),Z3876⟩,⟨⟨(R u15 Z729 15),Z5785,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1935,(R Z7268 u110 110),Z1935,Z1935⟩,(R u57 Z2955 57),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5125 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z6236,Z1135,Z1135⟩,Z2258,Z3376⟩,⟨⟨(R u4 Z339 4),(R (R Z5433 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1372,(R Z6518 u110 110),Z1372,Z1372⟩,(R u116 Z2649 116),Z3690⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,Z6943,Z1571,Z1571⟩,(R u53 Z2822 53),(R (R Z4137 u32 32) u96 96)⟩,⟨⟨Z888,(R Z5862 u114 114),Z888,Z888⟩,⟨Z1986,Z7504,Z1986,Z1986⟩,(R u121 Z3027 121),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5244 u32 32) u87 87) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6318,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2306,Z3471⟩,⟨⟨(R u68 Z377 68),(R (R Z5513 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1430,Z6606,Z1430,Z1430⟩,(R u53 Z2728 53),Z3756⟩,⟨⟨(R u78 Z679 78),(R Z5661 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1726,(R Z7005 u110 110),Z1726,Z1726⟩,(R u57 Z2920 57),(R Z4242 u87 87)⟩,⟨⟨(R Z966 u87 87),Z6000,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z7723 u110 110),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3105,Z4506⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5312 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),Z6364,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2374 u14 14) u48 48),Z3548⟩,⟨⟨Z436,Z5586,Z436,Z436⟩,⟨Z1476,(R Z6658 u110 110),Z1476,Z1476⟩,(R u117 Z2748 117),Z3808⟩,⟨⟨(R u15 Z707 15),(R Z5727 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1833 4),(R Z7133 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2939 121),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z6070,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,Z2140,(R (R Z3207 u110 110) u128 128),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5077 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z6146,Z1101,Z1101⟩,(R u107 Z2224 107),Z3337⟩,⟨⟨(R u78 Z274 78),Z5379,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1336,Z6464,Z1336,Z1336⟩,Z2507,Z3641⟩,⟨⟨(R u4 Z548 4),(R (R Z5613 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1543 78),Z6905,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2788 117),Z3881⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5823 u114 114),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1943,Z7431,Z1943,Z1943⟩,(R u121 Z2976 121),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5195 u32 32) u87 87) u96 96),Z88,Z88⟩,⟨Z1154,Z6266,Z1154,Z1154⟩,(R Z2268 u48 48),Z3412⟩,⟨⟨(R u4 Z346 4),(R (R Z5439 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1389,Z6542,Z1389,Z1389⟩,(R u116 Z2701 116),Z3710⟩,⟨⟨(R u68 Z590 68),(R (R Z5644 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6968,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2859,Z4150⟩,⟨⟨Z901,Z5923,Z901,Z901⟩,⟨Z2003,Z7579,Z2003,Z2003⟩,(R u121 (R u107 Z3037 107) 121),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5255 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),Z6326,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2320,Z3493⟩,⟨⟨Z387,(R (R Z5518 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1442 u96 96),(R Z6615 u110 110),(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u53 Z2735 53),Z3778⟩,⟨⟨(R u78 Z684 78),Z5670,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7012 u110 110),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2927 57),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z970,Z6010,Z970,Z970⟩,⟨(R u57 Z2100 57),(R Z7759 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5336,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z6374,Z1300,Z1300⟩,(R u15 Z2417 15),Z3568⟩,⟨⟨(R Z465 u14 14),(R (R (R Z5592 u32 32) u96 96) u114 114),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1487,Z6722,Z1487,Z1487⟩,(R u117 Z2752 117),Z3833⟩,⟨⟨(R u15 Z711 15),(R Z5748 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u53 Z1879 53),Z7185,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2943 121),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z1023,Z6084,Z1023,Z1023⟩,Z2154,(R u64 Z3220 64),(R Z4674 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4702,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),Z6110,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2177,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1311,Z6406,Z1311,Z1311⟩,(R u107 Z2439 107),Z3585⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1499,Z6755,Z1499,Z1499⟩,(R u53 Z2757 53),Z3861⟩,⟨⟨(R u15 Z717 15),Z5765,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1914 117),Z7199,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2948 57),Z4414⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5115 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,Z6178,Z1116,Z1116⟩,(R u107 Z2236 107),Z3353⟩,⟨⟨Z304,(R Z5407 u114 114),Z304,Z304⟩,⟨Z1341,(R Z6480 u110 110),Z1341,Z1341⟩,(R u121 (R u117 Z2551 117) 121),Z3680⟩,⟨⟨(R u4 Z561 4),(R (R Z5627 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,Z6917,Z1564,Z1564⟩,(R u53 Z2809 53),Z3886⟩,⟨⟨(R u65 Z845 65),Z5832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u110 110),(R Z7464 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3000 57),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5231 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1207 u32 32),Z6294,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u112 (R u107 Z2275 107) 112),Z3422⟩,⟨⟨(R u68 Z361 68),(R Z5462 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1415 u32 32),(R Z6556 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u116 (R Z2717 u100 100) 116),Z3733⟩,⟨⟨(R u78 Z631 78),(R (R Z5649 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),Z6986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2897 116),Z4182⟩,⟨⟨Z924,Z5970,Z924,Z924⟩,⟨(R Z2054 u48 48),(R Z7678 u110 110),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u64 Z3058 64),Z4474⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5274 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R Z6336 u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2345 u110 110),Z3531⟩,⟨⟨(R u65 Z415 65),(R Z5540 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1455,Z6634,Z1455,Z1455⟩,(R u117 Z2740 117),Z3787⟩,⟨⟨(R u78 Z695 78),Z5704,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1777,Z7099,Z1777,Z1777⟩,(R u121 Z2932 121),Z4298⟩,⟨⟨(R u4 Z987 4),Z6042,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2119 121),Z7805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3158,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6122,Z1076,Z1076⟩,Z2186,(R u64 Z3265 64)⟩,⟨⟨(R Z250 u14 14),(R (R Z5350 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1325,Z6426,Z1325,Z1325⟩,(R u112 Z2498 112),Z3593⟩,⟨⟨Z493,(R (R (R Z5604 u32 32) u96 96) u103 103),Z493,Z493⟩,⟨Z1509,(R Z6825 u110 110),Z1509,Z1509⟩,(R u53 Z2761 53),Z3873⟩,⟨⟨(R u15 Z721 15),(R Z5777 u114 114),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1929,Z7248,Z1929,Z1929⟩,(R u57 Z2952 57),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1126,Z6212,Z1126,Z1126⟩,(R u107 Z2240 107),Z3372⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z5429,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1364,Z6502,Z1364,Z1364⟩,Z2585,Z3686⟩,⟨⟨(R u68 Z574 68),(R (R Z5631 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,Z6935,Z1568,Z1568⟩,(R u53 Z2819 53),(R Z4122 u87 87)⟩,⟨⟨Z882,Z5837,Z882,Z882⟩,⟨(R Z1976 u110 110),Z7492,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3012 57),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5239 u32 32) u87 87) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6310,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2284,Z3465⟩,⟨⟨(R u68 Z371 68),(R (R Z5509 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1423,Z6580,Z1423,Z1423⟩,(R u53 Z2725 53),Z3739⟩,⟨⟨(R u78 Z635 78),(R Z5653 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R Z6997 u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2916 57),(R (R (R Z4204 u32 32) u87 87) u96 96)⟩,⟨⟨Z945,Z5982,Z945,Z945⟩,⟨(R u112 Z2071 112),(R Z7701 u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3093 116),Z4494⟩⟩,⟨⟨⟨Z175,(R Z5309 u87 87),Z175,Z175⟩,⟨(R u121 Z1276 121),Z6354,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2354,Z3540⟩,⟨⟨(R u65 Z428 65),Z5579,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,Z6642,Z1472,Z1472⟩,(R u117 Z2744 117),Z3803⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5709 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1825 4),(R Z7124 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2936 121),Z4311⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z6060,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,(R u121 Z2126 121),Z3183,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5060 u32 32) u87 87) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,Z6138,Z1090,Z1090⟩,(R u107 Z2219 107),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R u78 Z263 78),(R Z5371 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1330,Z6460,Z1330,Z1330⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3613⟩,⟨⟨(R u107 Z535 107),(R (R Z5609 u32 32) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1533,(R Z6897 u110 110),Z1533,Z1533⟩,(R u117 Z2782 117),Z3877⟩,⟨⟨(R u15 Z731 15),Z5786,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1937,(R Z7287 u110 110),Z1937,Z1937⟩,(R u57 Z2956 57),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5126 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,Z6238,Z1146,Z1146⟩,(R (R Z2264 u43 43) u48 48),Z3380⟩,⟨⟨(R u4 Z340 4),(R (R Z5435 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1373,Z6534,Z1373,Z1373⟩,Z2665,Z3691⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),Z6949,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u117 Z2833 117),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z891,Z5869,Z891,Z891⟩,⟨Z1995,(R Z7508 u110 110),Z1995,Z1995⟩,(R u121 (R u107 Z3028 107) 121),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5245 u32 32) u87 87) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6320,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2316,Z3472⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,Z6610,Z1435,Z1435⟩,(R u53 Z2729 53),Z3763⟩,⟨⟨(R u78 Z680 78),(R Z5666 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1729,Z7006,Z1729,Z1729⟩,(R u57 Z2921 57),(R Z4250 u87 87)⟩,⟨⟨Z967,Z6002,Z967,Z967⟩,⟨Z2083,Z7738,Z2083,Z2083⟩,(R u57 (R u53 Z3110 53) 57),Z4508⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5314 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,Z6368,Z1288,Z1288⟩,Z2401,Z3550⟩,⟨⟨Z440,(R (R (R Z5587 u32 32) u96 96) u103 103),Z440,Z440⟩,⟨Z1478,Z6662,Z1478,Z1478⟩,(R u117 Z2749 117),Z3809⟩,⟨⟨(R u15 Z708 15),(R Z5729 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1836 4),(R Z7148 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2940 121),(R Z4328 u103 103)⟩,⟨⟨(R u68 Z1013 68),Z6078,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2147,(R (R Z3208 u110 110) u128 128),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z6154 u110 110),Z1104,Z1104⟩,(R u107 Z2225 107),Z3339⟩,⟨⟨Z277,Z5380,Z277,Z277⟩,⟨Z1337,Z6470,Z1337,Z1337⟩,(R u57 (R u53 Z2512 53) 57),Z3671⟩,⟨⟨(R u4 Z551 4),(R (R Z5614 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1545 78),Z6906,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2789 117),Z3882⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5826 u114 114),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1945,(R Z7440 u110 110),Z1945,Z1945⟩,(R u121 Z2978 121),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5204 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,Z6270,Z1155,Z1155⟩,(R u112 (R u107 Z2269 107) 112),Z3413⟩,⟨⟨(R u4 Z347 4),(R (R Z5440 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1391,Z6546,Z1391,Z1391⟩,(R u116 Z2710 116),Z3712⟩,⟨⟨(R u68 Z592 68),(R (R Z5645 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6976,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u64 Z2868 64),Z4158⟩,⟨⟨(R Z913 u114 114),Z5954,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2030,(R Z7608 u110 110),Z2030,Z2030⟩,(R u121 Z3038 121),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5256 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z6328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2321,Z3500⟩,⟨⟨(R u1 Z389 1),(R (R Z5519 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1443 u96 96),(R Z6616 u110 110),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨(R u78 Z686 78),Z5684,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1763 u114 114),Z7013,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2928 57),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R Z6014 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2102 57),Z7773,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4542 u103 103)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5340 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z6378,Z1302,Z1302⟩,(R u15 Z2421 15),Z3574⟩,⟨⟨(R Z466 u14 14),(R (R Z5594 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1495,Z6724,Z1495,Z1495⟩,Z2753,Z3835⟩,⟨⟨(R u15 Z712 15),(R Z5750 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u53 Z1885 53),Z7190,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2944 121),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z6086 u110 110),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2157,(R u64 Z3221 64),(R Z4678 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4706,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),Z6112,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2183 u110 110),(R Z3260 u128 128)⟩,⟨⟨Z225,(R (R Z5347 u32 32) u96 96),Z225,Z225⟩,⟨Z1312,Z6414,Z1312,Z1312⟩,(R u112 Z2485 112),Z3586⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1500,Z6810,Z1500,Z1500⟩,(R u53 Z2758 53),Z3862⟩,⟨⟨(R u15 Z718 15),Z5766,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 Z1917 117),Z7235,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2949 57),(R (R Z4421 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,Z6202,Z1123,Z1123⟩,(R u107 Z2237 107),Z3355⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5408,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1346,Z6494,Z1346,Z1346⟩,(R Z2581 u52 52),Z3682⟩,⟨⟨(R u4 Z563 4),(R (R Z5628 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1565 15),Z6923,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2810 53),Z3890⟩,⟨⟨Z859,Z5833,Z859,Z859⟩,⟨Z1973,(R Z7479 u110 110),Z1973,Z1973⟩,(R u57 Z3001 57),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5235 u32 32) u87 87) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1208 u32 32),Z6298,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u107 Z2278 107),Z3424⟩,⟨⟨(R u68 Z365 68),Z5486,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),Z6558,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u116 (R (R Z2718 u100 100) u114 114) 116),Z3735⟩,⟨⟨(R u78 Z632 78),(R (R Z5650 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),(R Z6988 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2901,Z4186⟩,⟨⟨Z926,Z5972,Z926,Z926⟩,⟨(R Z2055 u48 48),Z7688,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u64 Z3071 64),Z4475⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5288 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z6338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2346 u110 110),Z3534⟩,⟨⟨(R u65 Z418 65),Z5548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z6636,Z1469,Z1469⟩,(R u117 Z2741 117),Z3789⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5705,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u107 Z1805 107),(R Z7114 u110 110),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2933 121),Z4302⟩,⟨⟨(R u68 Z999 68),Z6044,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7808 u110 110),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u64 Z3171 64),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z6124,Z1082,Z1082⟩,(R Z2187 u110 110),(R u64 Z3266 64)⟩,⟨⟨(R Z254 u14 14),(R (R Z5351 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1327,Z6430,Z1327,Z1327⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3594⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5605 u32 32) u96 96) u103 103),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1518,Z6848,Z1518,Z1518⟩,(R u53 Z2762 53),Z3874⟩,⟨⟨(R u15 Z722 15),Z5783,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1931,Z7257,Z1931,Z1931⟩,(R u57 Z2953 57),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5123 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1127,Z6214,Z1127,Z1127⟩,(R u107 Z2241 107),Z3373⟩,⟨⟨Z334,(R (R Z5431 u32 32) u96 96),Z334,Z334⟩,⟨Z1369,Z6514,Z1369,Z1369⟩,(R Z2634 u52 52),Z3688⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1569 15),Z6937,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2820 53),Z4126⟩,⟨⟨Z885,(R Z5855 u114 114),Z885,Z885⟩,⟨Z1982,Z7493,Z1982,Z1982⟩,(R u57 Z3014 57),(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R (R Z5241 u32 32) u87 87) u96 96) u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6312,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u112 Z2287 112),Z3467⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1424,Z6584,Z1424,Z1424⟩,(R u53 Z2726 53),Z3741⟩,⟨⟨Z645,(R Z5659 u103 103),Z645,Z645⟩,⟨Z1712,Z6998,Z1712,Z1712⟩,(R u57 Z2917 57),(R (R Z4230 u87 87) u114 114)⟩,⟨⟨Z958,Z5996,Z958,Z958⟩,⟨Z2072,Z7707,Z2072,Z2072⟩,(R u116 Z3098 116),Z4502⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5310 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1277 121),Z6358,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2356,Z3543⟩,⟨⟨(R u65 Z430 65),Z5583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z6654,Z1473,Z1473⟩,(R u117 Z2745 117),Z3805⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5714 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1827 4),Z7129,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2937 121),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6065,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 Z2128 121),(R (R Z3205 u110 110) u128 128),(R Z4626 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5075 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z6140,Z1093,Z1093⟩,(R u107 Z2221 107),Z3323⟩,⟨⟨(R u78 Z268 78),(R Z5372 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1331,Z6462,Z1331,Z1331⟩,(R (R u112 Z2505 112) u128 128),Z3620⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5611 u32 32) u96 96) u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1534 78),Z6901,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2783 117),Z3878⟩,⟨⟨Z758,Z5787,Z758,Z758⟩,⟨Z1939,Z7298,Z1939,Z1939⟩,(R u121 Z2973 121),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5128,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,Z6254,Z1151,Z1151⟩,(R Z2266 u43 43),Z3382⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1376,Z6536,Z1376,Z1376⟩,(R u116 Z2697 116),Z3692⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),Z6953,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 Z2834 117),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z892,Z5871,Z892,Z892⟩,⟨Z1998,(R Z7542 u110 110),Z1998,Z1998⟩,(R u121 Z3029 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z5246 u32 32) u87 87) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1234 u96 96),Z6322,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2318,Z3473⟩,⟨⟨(R u68 Z379 68),(R (R Z5516 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,Z6612,Z1436,Z1436⟩,(R u53 Z2731 53),Z3775⟩,⟨⟨(R u78 Z681 78),Z5667,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1734,Z7009,Z1734,Z1734⟩,(R u57 Z2922 57),(R Z4252 u87 87)⟩,⟨⟨(R Z968 u87 87),Z6004,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u57 Z2089 57),Z7743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3116 53) 57),Z4510⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5327 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1294,Z6370,Z1294,Z1294⟩,Z2415,Z3563⟩,⟨⟨(R Z461 u14 14),(R (R Z5588 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1479,Z6664,Z1479,Z1479⟩,(R u117 Z2750 117),Z3823⟩,⟨⟨(R u15 Z709 15),(R Z5730 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1871,Z7173,Z1871,Z1871⟩,(R u121 Z2941 121),Z4368⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z6080,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,Z2149,(R Z3209 u110 110),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z6172,Z1110,Z1110⟩,(R u107 Z2228 107),Z3341⟩,⟨⟨Z281,Z5381,Z281,Z281⟩,⟨Z1338,Z6476,Z1338,Z1338⟩,(R u57 (R u53 Z2518 53) 57),Z3674⟩,⟨⟨(R u4 Z555 4),(R (R Z5615 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1546 78),Z6908,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2806,Z3883⟩,⟨⟨(R u1 Z814 1),(R Z5827 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1949,Z7441,Z1949,Z1949⟩,(R u121 Z2979 121),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5207 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z6272,Z1182,Z1182⟩,(R u107 Z2271 107),Z3415⟩,⟨⟨(R u4 Z351 4),(R (R Z5441 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1393,Z6548,Z1393,Z1393⟩,(R u116 (R (R Z2713 u100 100) u114 114) 116),Z3713⟩,⟨⟨Z599,(R (R Z5646 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6978 u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u64 Z2879 64),(R Z4166 u114 114)⟩,⟨⟨(R Z914 u114 114),Z5956,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2033,Z7661,Z2033,Z2033⟩,(R u121 (R u107 Z3039 107) 121),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5264 u87 87) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z6330,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2336,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R Z5520 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1445 u96 96),Z6618,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u117 Z2737 117),Z3782⟩,⟨⟨(R u78 Z689 78),Z5685,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7031 u110 110),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2929 57),Z4266⟩,⟨⟨(R u4 Z976 4),Z6034,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7797,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z6382,Z1305,Z1305⟩,(R u112 (R u107 Z2428 107) 112),Z3575⟩,⟨⟨(R u78 Z467 78),(R (R Z5595 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1496,Z6725,Z1496,Z1496⟩,(R u53 Z2754 53),Z3837⟩,⟨⟨(R u15 Z713 15),(R Z5752 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1903 117),Z7191,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2945 121),Z4374⟩,⟨⟨(R u53 Z1032 53),(R Z6088 u110 110),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2159,Z3228,(R Z4690 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20633 ok20633)

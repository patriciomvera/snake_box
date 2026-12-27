import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1130524466037358662) (lf 90117)) (node (lf 88255274414894044227608580) (lf 98964972798004) (lf 8191291208715307974694) (lf 88255274414894044227608580)) (node (lf 69823216672815) (lf 9371765740242601426990) (lf 69823216672815) (lf 69823216672815)) (node (lf 123160135155916) (lf 131948912345172) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1384581) (lf 3260721) (lf 792711602964267022) (lf 1384581)) (node (lf 1417261) (lf 112159112151116) (lf 8560226107782356140102) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1116991671688134708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1022401787203895308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3422724115) (lf 3514795) (lf 936831191234117654) (lf 3422724115)) (node (lf 62125695672337) (lf 117656670470230) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 1022425977131155478) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 810742499852582956) (lf 882802288551657504) (lf 12550627467)) (node (lf 34638441930791) (lf 1008901985585709100) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1035940071327039564) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1022424878693253158) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1138823) (lf 3211535) (lf 1044959922884509788) (lf 1138823)) (node (lf 127004935774371) (lf 100064618463286) (lf 7674728336952530599984) (lf 127004935774371)) (node (lf 140200551866551) (lf 1080959575597367342) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587351) (lf 1117015867252473942) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3211583) (lf 7674701296663068655630) (lf 9597722763)) (node (lf 97318390292621) (lf 1117004866834595916) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 9371981916323250487348) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 1022398488803180558) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182836929063844724740) (lf 3359083) (lf 8560081966206000955414) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 1035947770123173978) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 119859250413646) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 1022420479841370138) (lf 1974385) (lf 1974385))) (node (node (lf 14832607373) (lf 94564711235591) (lf 972881979022753824) (lf 14832607373)) (node (lf 9076653869361651826838) (lf 918836590108311596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1117015866581385292) (lf 1777753) (lf 1777753)) (node (lf 1693419987324829752) (lf 1022439173015715888) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1220741) (lf 3326231) (lf 7305604284502109274124) (lf 1220741)) (node (lf 3825541159) (lf 1116992772206690358) (lf 8117423177522647384120) (lf 3825541159)) (node (lf 104466222612656) (lf 1117015864568119342) (lf 104466222612656) (lf 104466222612656)) (node (lf 811043) (lf 1144037465285181530) (lf 811043) (lf 811043))) (node (node (lf 11611021453) (lf 3457357) (lf 990873288056242196) (lf 11611021453)) (node (lf 26941189349415) (lf 131950455947342) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 8486421108292781178934) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1022401787740766228) (lf 614443) (lf 614443))) (node (node (lf 12282159251) (lf 3424633) (lf 8117504223624242528278) (lf 12282159251)) (node (lf 31339638579221) (lf 131956428824688) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107603027) (lf 1035945574522470486) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 103360737280032) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966841487) (lf 819750798753185838) (lf 1044953867785797664) (lf 14966841487)) (node (lf 136901614297269) (lf 123156845723692) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008925627905540248) (lf 123159932780622) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 882808887701962812) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598023) (lf 3326245) (lf 8117396131735627300876) (lf 598023)) (node (lf 15637815465) (lf 119859250782298) (lf 8560289152679581302844) (lf 15637815465)) (node (lf 55531042054213) (lf 963872586918969396) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 1144040764222718054) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3473751) (lf 7969822183543728963604) (lf 2214731789)) (node (lf 131403519221927) (lf 9060515924) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 9150548930943806783542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023323630321834) (lf 1022438071625023508) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 3441023) (lf 8560226083593100328986) (lf 10268893333)) (node (lf 103916265447573) (lf 1080990363332509798) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 139650460008548) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1022418281489170468) (lf 1728691) (lf 1728691))) (node (node (lf 3422855203) (lf 1116988374160179246) (lf 7674701308757696561188) (lf 3422855203)) (node (lf 9224227824150619963546) (lf 1116987273641754668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 1144046255204073550) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114800369) (lf 936853182742134846) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 1022435876628267088) (lf 548871)) (node (lf 774711505958748292) (lf 1035926877187244039) (lf 8191183127821809025072) (lf 774711505958748292)) (node (lf 12819325111) (lf 963872586516316206) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 1117019159478976596) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1646737) (lf 3424565) (lf 990869989521358862) (lf 1646737)) (node (lf 24741897609229) (lf 963882479369502796) (lf 8191345275000580702288) (lf 24741897609229)) (node (lf 127008023044291) (lf 9150566944242804670516) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1022413881831981068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3422773267) (lf 3457381) (lf 1044917583901622294) (lf 3422773267)) (node (lf 11216124826914795094032) (lf 1080981567239487574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784583) (lf 112162668920908) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 1022438071759241238) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111123) (lf 102266125197356) (lf 999895880608120864) (lf 14698111123)) (node (lf 34638307581975) (lf 7527082324569524437036) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 8043744298613848326220) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1022438072832983078) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 3326223) (lf 639588115048153100) (lf 1335435)) (node (lf 100617059360931) (lf 981884783251111990) (lf 8191246178216592326704) (lf 100617059360931)) (node (lf 12819292335) (lf 123156979941422) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1117010363385938006) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403045515) (lf 3178821) (lf 8117504219226196017166) (lf 10403045515)) (node (lf 103915728511117) (lf 117656670355534) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 918836590779400246) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 1022408384407977998) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10268876947) (lf 3375473) (lf 8117396137233185439766) (lf 10268876947)) (node (lf 11289650596080848748562) (lf 1117012563281772634) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 132506252353741) (lf 131953878499406) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 1022431474957811738) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120958896783500) (lf 1035922479140667399) (lf 936856480001851424) (lf 120958896783500)) (node (lf 31339772813337) (lf 981886984891613228) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865737) (lf 1117004865827799116) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 1022421581366280248) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3277083) (lf 936825693675978764) (lf 122887)) (node (lf 7046766629) (lf 1144014369970962486) (lf 8117540271112959230008) (lf 7046766629)) (node (lf 13624713411) (lf 9371981913024715604014) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8855473103149164445786) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3539279) (lf 8117306064141126238228) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 139646433083399) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980291) (lf 123157516763190) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022408384810631188) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 8560280124589605617686) (lf 7896026202252887867526)) (node (lf 31339638464533) (lf 139653010219134) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 123159933567066) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 124807723647008) (lf 679987) (lf 679987))) (node (node (lf 122058542629006) (lf 95666437734446) (lf 6789194542823244169252) (lf 122058542629006)) (node (lf 136901614297241) (lf 9150548925446248644652) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454455960) (lf 1144034160575987790) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 208914457788476) (lf 936852083230507068) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 335889) (lf 3260711) (lf 8117423153333391573004) (lf 335889)) (node (lf 3154485291) (lf 15033909383) (lf 8117504245614475083838) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 1116994974249844788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1080990361923141732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3227993) (lf 8191201126827155750932) (lf 5436088337)) (node (lf 131403384938639) (lf 126452897726548) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9150566945342316298294) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1022401787874983958) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877013) (lf 95666437472263) (lf 792723697592205344) (lf 14563877013)) (node (lf 103915996881045) (lf 1117019160485757030) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 1117024661466447984) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 1022424878559035428) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 1144009971924451374) (lf 8560280132286187012132) (lf 11476983971)) (node (lf 4094074925) (lf 9371981911925203976236) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029609626) (lf 1080981565829988436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089201) (lf 1130524465500487742) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 1044959922079203408) (lf 286739)) (node (lf 1368103) (lf 1116991672695062580) (lf 8117414165925346115632) (lf 1368103)) (node (lf 12819292335) (lf 1080966176828162094) (lf 12819292335) (lf 12819292335)) (node (lf 1576329145188270158) (lf 1144050653250650196) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 7379454317793767374980) (lf 3227961) (lf 8117315068041846112270) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 123158993141767) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789254) (lf 1117015864970772532) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 1022421578413490188) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3424615) (lf 6936723451720333836310) (lf 14161191059)) (node (lf 11879702697) (lf 1144031962022789206) (lf 11879702697) (lf 11879702697)) (node (lf 52232104501263) (lf 123158994042956) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684845205) (lf 94566926106668) (lf 990893079265738784) (lf 12684845205)) (node (lf 105015777091735) (lf 819749695416352812) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1008926176989364300) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 846773493613166640) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597603) (lf 3277077) (lf 666609712812425228) (lf 1597603)) (node (lf 6715398561535624495238) (lf 100064484425782) (lf 8117540266714912718896) (lf 6715398561535624495238)) (node (lf 1564861) (lf 9150548926545760272430) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 9371981935014948159574) (lf 15101305049) (lf 15101305049))) (node (node (lf 1155085) (lf 3342661) (lf 6493929535256949604372) (lf 1155085)) (node (lf 130304812884109) (lf 15033475150) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012103) (lf 981886985562701878) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 1022420479036063758) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 3482023) (lf 8191201127926667378710) (lf 1237015)) (node (lf 12148170899) (lf 1144034161180262490) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 15033909332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 1044959918455324698) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12819062935) (lf 1116987273641295879) (lf 990900775847247904) (lf 12819062935)) (node (lf 11511025036863824265240) (lf 1116994973712973868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 9372026965513663807564) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 1022431476971077688) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1171591) (lf 3277089) (lf 7674584201973245181964) (lf 1171591)) (node (lf 11342766245) (lf 12482887687) (lf 7674701321951836094524) (lf 11342766245)) (node (lf 14161633475) (lf 837769598329077812) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 9372026973210245202010) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3260753) (lf 7674638249566820237332) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 119855693643860) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14698504331) (lf 981884780365381686) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 846758100450377748) (lf 2056431) (lf 2056431))) (node (node (lf 3825410071) (lf 3416479) (lf 936833390257373210) (lf 3825410071)) (node (lf 11363446580124630417428) (lf 131948912345095) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 1117012566838542426) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 138002668584992) (lf 2007251) (lf 2007251))) (node (node (lf 158331889188880) (lf 981880385204600878) (lf 6936804524210208047140) (lf 158331889188880)) (node (lf 136901614280873) (lf 9150566939844758159404) (lf 136901614280873) (lf 136901614280873)) (node (lf 50033349713947) (lf 139653010145358) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563640382) (lf 990895278759051324) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 598057) (lf 3457325) (lf 8560226075896518934540) (lf 598057)) (node (lf 11611234467) (lf 131953878499335) (lf 8191345265104976052286) (lf 11611234467)) (node (lf 112163408068740) (lf 1008918478797242420) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 1144050653250650212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940559) (lf 3359067) (lf 8560181044298291658772) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 131950455947348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 1080987068085960758) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1022408384944848918) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270064574753816586) (lf 8926117895) (lf 1044925280483049504) (lf 1270064574753816586)) (node (lf 9002857885867424759956) (lf 1144040758250029158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317923927) (lf 963882476215320652) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147447) (lf 1022435873675477028) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078338083) (lf 102266661404679) (lf 6936804525309719674918) (lf 29140078338083)) (node (lf 1548475) (lf 837768498414780462) (lf 1548475) (lf 1548475)) (node (lf 51133398294605) (lf 1117012562409111636) (lf 51133398294605) (lf 51133398294605)) (node (lf 2040033) (lf 1022435875822960708) (lf 2040033) (lf 2040033))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1022439175700070488) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1144013270459334708) (lf 7674701315354766327856) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 1008918478394589230) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 9371927891819419615318) (lf 17114603743) (lf 17114603743))) (node (node (lf 2885787659) (lf 3195197) (lf 8117360104038119899150) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 1035940073541779532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 1116991671688265780) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 1022435872064864268) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 6789194535126662774806) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 119855693725786) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1117004870257147980) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1022408385213284378) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607387) (lf 981879285692973100) (lf 999902477677985824) (lf 14832607387)) (node (lf 7010591510958326464662) (lf 1008906383632285740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 9371927886321861476428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264484952) (lf 1022425978875985968) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 172037) (lf 3211543) (lf 7305586270103599759372) (lf 172037)) (node (lf 8486322024707295297670) (lf 1080963975053443126) (lf 7231970454783723536440) (lf 8486322024707295297670)) (node (lf 12685090993) (lf 9150566940944269787182) (lf 12685090993) (lf 12685090993)) (node (lf 1859683) (lf 123159932862554) (lf 1859683) (lf 1859683))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 792714901499150356) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 126452763508814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 1116994974384062518) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1022435872199081998) (lf 909411) (lf 909411))) (node (node (lf 10256777044238889312262) (lf 3473779) (lf 8191237156723686408214) (lf 10256777044238889312262)) (node (lf 12550824099) (lf 126458870415367) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898621072) (lf 136351925076052) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175145169) (lf 124806381305888) (lf 16175145169) (lf 16175145169))) (node (node (lf 14966841499) (lf 1144008871808172039) (lf 990906273405468704) (lf 14966841499)) (node (lf 11511308765289616048152) (lf 8855355984270085161004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 139646433132622) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 1130524465097834552) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 57349) (lf 3195173) (lf 7231916387398939181068) (lf 57349)) (node (lf 11879653541) (lf 12483354708) (lf 8191291220809935880252) (lf 11879653541)) (node (lf 55530505150531) (lf 9371765743541136310324) (lf 55530505150531) (lf 55530505150531)) (node (lf 108202919607636519910162470) (lf 136354475212900) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1140973581) (lf 3473749) (lf 8560081965106489327636) (lf 1140973581)) (node (lf 97318524510375) (lf 15033491540) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132727140421) (lf 1008923976489680950) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 1022425976996937748) (lf 1859755) (lf 1859755))) (node (node (lf 5972893717) (lf 3539325) (lf 7010609509406131847194) (lf 5972893717)) (node (lf 101716973740181) (lf 136348502524004) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 131956429242480) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 127558583386144) (lf 2023603) (lf 2023603))) (node (node (lf 158331889188880) (lf 1035923578652311557) (lf 7010609514903689986084) (lf 158331889188880)) (node (lf 103916399648923) (lf 1117015864433901612) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765561280206010400794) (lf 139646433263694) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17114783983) (lf 1044938474623098940) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1384583) (lf 3457327) (lf 6493920524759159963662) (lf 1384583)) (node (lf 11745452171) (lf 139650460008453) (lf 8560226106682844512324) (lf 11745452171)) (node (lf 56630151028807) (lf 1144013269854961716) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 138001326563388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 936845489248256140) (lf 3490139) (lf 738672804677025814) (lf 936845489248256140)) (node (lf 26941189365801) (lf 139647037456468) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132676) (lf 1080963973644058678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 846759199962005526) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269899) (lf 126452897726469) (lf 990883183660941344) (lf 1269899)) (node (lf 1499191) (lf 1144046255808168048) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1117004865827618892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 1022418281623388198) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 963869285229969460) (lf 7674701309857208188966) (lf 55528894341157)) (node (lf 1548469) (lf 8043600166933097791534) (lf 1548469) (lf 1548469)) (node (lf 123709890977997) (lf 131956428636244) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195139) (lf 1044959921273897028) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 1022439174492110918) (lf 90119)) (node (lf 99517413499043) (lf 98962757812231) (lf 8191345251910836518950) (lf 99517413499043)) (node (lf 174826577117230) (lf 918836590242529326) (lf 174826577117230) (lf 174826577117230)) (node (lf 1826911) (lf 136347495727188) (lf 1826911) (lf 1826911))) (node (node (lf 1646725) (lf 3309873) (lf 828740400520101902) (lf 1646725)) (node (lf 26941055131685) (lf 112159246368844) (lf 8191345269503022563398) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 1144013269855010868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 124803965255692) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570207763) (lf 3375461) (lf 972859988789952534) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 117656804687958) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898083468) (lf 9150666024534118629430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 1022431474689376278) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 810742494416699399) (lf 891809487940616224) (lf 14698111115)) (node (lf 34638441930775) (lf 783720899873718316) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1080976068271833164) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 1022425978204897318) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 3244303) (lf 1130531064583618652) (lf 1204359)) (node (lf 100617059377319) (lf 100064484294710) (lf 8117450194722365145136) (lf 100617059377319)) (node (lf 12819325103) (lf 1116988373153202222) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621479638) (lf 1144037465016746070) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 10403029131) (lf 3244351) (lf 8117423154432903200782) (lf 10403029131)) (node (lf 103915728511141) (lf 1144026464464650316) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 9150666023434607001652) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 1022399588314824718) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981044251920580612) (lf 3391851) (lf 6936804516513626652694) (lf 10182981044251920580612)) (node (lf 3557187619) (lf 1080983766262743130) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226405969936) (lf 15033909326) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 1022421579353014298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103364428988556) (lf 94567060504620) (lf 990896377800671264) (lf 103364428988556)) (node (lf 9076653868811560468630) (lf 102266124746796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1144037464345657420) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130777) (lf 1044959919931719728) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1351813) (lf 3162395) (lf 792710503452639244) (lf 1351813)) (node (lf 7046766631) (lf 1144014369366392837) (lf 7969876246530466807864) (lf 7046766631)) (node (lf 1597507) (lf 1144037462332391470) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1035947767908565082) (lf 1892579) (lf 1892579))) (node (node (lf 13758505101) (lf 3490125) (lf 1044916484389994516) (lf 13758505101)) (node (lf 34637904994347) (lf 136348368306254) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 9150503894947532996662) (lf 5302231115) (lf 5302231115)) (node (lf 13355938164704931299370) (lf 124804502126612) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14429642899) (lf 3449251) (lf 8191291199919214952470) (lf 14429642899)) (node (lf 33538661834773) (lf 136354475319416) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704933395) (lf 1080981570796257366) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 124807186710560) (lf 974947) (lf 974947))) (node (node (lf 104463940632718) (lf 102266259415086) (lf 999920069864292384) (lf 104463940632718)) (node (lf 12416639129) (lf 94564711563308) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 1035947767908483150) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25502253148) (lf 1022424880169648188) (lf 25502253148) (lf 25502253148)))) (node (node (node (lf 335877) (lf 3162407) (lf 7674692288364302270476) (lf 335877)) (node (lf 15637881001) (lf 15033909253) (lf 7674728344649111994430) (lf 15637881001)) (node (lf 55531042086981) (lf 981886985428484148) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1117024664016584816) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3490135) (lf 8117396136133673811988) (lf 3288473613)) (node (lf 105015240155279) (lf 126450682986501) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 1008926175512969270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1022439171136667668) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3473791) (lf 8117540254620284813338) (lf 12416393367)) (node (lf 101716973625493) (lf 1080990361923141639) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 1080990366889279590) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 846766896543399972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11208532131) (lf 1144009971319816197) (lf 8117423166527531106340) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 1144008871808630828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1144050653250650190) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114800353) (lf 1022431477373730878) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 1022438075651555408) (lf 155659)) (node (lf 810740302977712260) (lf 1080962875541815348) (lf 8560118009296671146032) (lf 810740302977712260)) (node (lf 12819325103) (lf 981886985025830958) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 1144040757645852756) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1384601) (lf 3473717) (lf 999877188910317582) (lf 1384601)) (node (lf 33538393350181) (lf 963882479503720524) (lf 8560280156475442823248) (lf 33538393350181)) (node (lf 963880284776317062) (lf 123157382725684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 1022418279878557708) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3506533) (lf 6789140491931134230550) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 1080981567373705302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523106831) (lf 112162668970060) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1130524462816133142) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698111115) (lf 102266124468231) (lf 1044931877552914464) (lf 14698111115)) (node (lf 93696104703966975552176150) (lf 9371756731943835041836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1008923977966075980) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 1022439172344627238) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3178773) (lf 6493893502061884063756) (lf 1597579)) (node (lf 127005338427555) (lf 981884783385329718) (lf 8560181059691454447664) (lf 127005338427555)) (node (lf 140200551833775) (lf 1144009971320127534) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 1144031961552814166) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476787339) (lf 3195205) (lf 8191291195521168441358) (lf 11476787339)) (node (lf 130304812916909) (lf 117656804573262) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 102266795835446) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129196200) (lf 1022413881966198798) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12147925139) (lf 3408241) (lf 8191183113528157863958) (lf 12147925139)) (node (lf 12282405043) (lf 1117012562409111559) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 136351925076046) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 972862188551864346) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 990895282450497676) (lf 1080958477495304236) (lf 990899676335603744) (lf 990895282450497676)) (node (lf 66524279136309) (lf 123157785968684) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865689) (lf 8855473095452583051340) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114393) (lf 882806688678707256) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 188423) (lf 3178785) (lf 990868890009731084) (lf 188423)) (node (lf 3825606697) (lf 112162669371468) (lf 8560262128882793775160) (lf 3825606697)) (node (lf 14161584323) (lf 9150666020136072118318) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206660) (lf 9150621008329054142554) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 9961593089371192508422) (lf 3178833) (lf 6789194534027151147028) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 139647037456462) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698520779) (lf 100062269653046) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 1022413882368851988) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3219847) (lf 8560289131788860375062) (lf 1253401)) (node (lf 33538661720085) (lf 126452763508836) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 119859250495578) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 124807857881120) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 122058542596238) (lf 95666571952174) (lf 6936768495413189017636) (lf 122058542596238)) (node (lf 12416622761) (lf 9371909854331165917228) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 126458870415438) (lf 1794139) (lf 1794139)) (node (lf 208914457788476) (lf 1022431477239513148) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 598033) (lf 3309863) (lf 7674728317161321299980) (lf 598033)) (node (lf 3020251171) (lf 12483338340) (lf 8560226103384309628990) (lf 3020251171)) (node (lf 97926681115943860034904068) (lf 1144016572014116916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 1117019159478976612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3277145) (lf 7674701299961603538964) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 131948912214021) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 9371927874227233570870) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 124804636344342) (lf 7584194605) (lf 7584194605))) (node (node (lf 14564139161) (lf 100064484048903) (lf 855774093314916384) (lf 14564139161)) (node (lf 134702322458773) (lf 1144040757645852677) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200349672429617172) (lf 1144046259230720112) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523817079) (lf 1022425978070679588) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013854883) (lf 819754097153851444) (lf 6789194543922755797030) (lf 12013854883)) (node (lf 173726931255340) (lf 9150666019036560490540) (lf 173726931255340) (lf 173726931255340)) (node (lf 9224362949183415074970) (lf 123159932780628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089185) (lf 1044959920871243838) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 1130531063778312272) (lf 548883)) (node (lf 30239724216359) (lf 1144013269854748677) (lf 8191201142220318539824) (lf 30239724216359)) (node (lf 1564855) (lf 1116994973847191598) (lf 1564855) (lf 1564855)) (node (lf 123710025195735) (lf 1008926177660452950) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1138699) (lf 3277113) (lf 8191102044336818536462) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 123158993625164) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 1144037462735044660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 1022424876948422668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403111059) (lf 3457383) (lf 7305658333195195957270) (lf 10403111059)) (node (lf 11879702673) (lf 1144031962157006934) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465414) (lf 112162669101132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 1130531059885998102) (lf 7449731119) (lf 7449731119))) (node (node (lf 14832328853) (lf 94566926155820) (lf 1044936275599491104) (lf 14832328853)) (node (lf 101717107859607) (lf 819749695819005996) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 981896875664425036) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1022420481317765168) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1035927976698888197) (lf 8191345257408394657840) (lf 8486285992611741450374)) (node (lf 12819308721) (lf 9371909855430677545006) (lf 12819308721) (lf 12819308721)) (node (lf 15101305041) (lf 9150666042126304673878) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887652990688889487364) (lf 3162439) (lf 6789077440436839301140) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 15033491534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 123157786050614) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 1022424877082640398) (lf 893027) (lf 893027))) (node (node (lf 10256632912558071889926) (lf 3359091) (lf 7674701301061115166742) (lf 10256632912558071889926)) (node (lf 12550856883) (lf 15033204743) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 12483067988) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057856689) (lf 124805575901216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14966546583) (lf 1116987274648551468) (lf 999907975236206624) (lf 14966546583)) (node (lf 11511308765289750364184) (lf 1144016571477245996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12691900403601361141784) (lf 117653516222542) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712016089) (lf 1130517868027969592) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1237127) (lf 3293473) (lf 8191093036038052151308) (lf 1237127)) (node (lf 11879653543) (lf 12483354702) (lf 8191237177614407335996) (lf 11879653543)) (node (lf 8338874188302428700867) (lf 1008906384169156660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 9372063002007264231514) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745222795) (lf 3342673) (lf 7969786154746709934100) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 15033073669) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 123157516812342) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 1022420479438716948) (lf 1958091) (lf 1958091))) (node (node (lf 5972893719) (lf 3441021) (lf 1044919782924877850) (lf 5972893719)) (node (lf 11363464594523139899412) (lf 131950455947364) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 981902380672499858) (lf 1144034164602814554) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 124809065988128) (lf 2007219) (lf 2007219))) (node (node (lf 19327623192) (lf 981880385338818606) (lf 7674674287159932289060) (lf 19327623192)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955625001034) (lf 126450683117646) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1720444884563509310) (lf 1022438074309378108) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 79791760605869320014184452) (lf 3522861) (lf 8560262104693537964044) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 131953878687856) (lf 8560280146579838173246) (lf 12550774955)) (node (lf 112163609419908) (lf 9371864822732938641460) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076870067985174806694) (lf 9372026979807314968678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3391835) (lf 8560280123490093989908) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 136348368306260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1117015865104990262) (lf 130306155323533) (lf 130306155323533)) (node (lf 893005) (lf 1022413882503069718) (lf 893005) (lf 893005))) (node (node (lf 155037179535378) (lf 9060384773) (lf 855775192826560544) (lf 155037179535378)) (node (lf 9002839869819446395028) (lf 1144046255204073477) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 981896874993238092) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 1022438072698765348) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078370853) (lf 918833288956182580) (lf 7674674288259443916838) (lf 29140078370853)) (node (lf 12685107381) (lf 1008905284254859310) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1144034160575987796) (lf 6241869909) (lf 6241869909)) (node (lf 1974497) (lf 1022438074846249028) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1044959922616074328) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 102266796286006) (lf 7969849220534656024624) (lf 88859811120682653817520134)) (node (lf 2089151) (lf 95663149400110) (lf 2089151) (lf 2089151)) (node (lf 140202699612375) (lf 123159664427094) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5033271307) (lf 3277117) (lf 8560081961807954444302) (lf 5033271307)) (node (lf 90673421238057828838834188) (lf 1080976069681348684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286983) (lf 1144013269855141940) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 1022438071088152588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3260777) (lf 7674638250666331865110) (lf 1220629)) (node (lf 16174686381) (lf 119855827943514) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 1144026468021420108) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1022413882771505178) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684796045) (lf 981879285827190828) (lf 882809985133166624) (lf 12684796045)) (node (lf 9076653869361651925158) (lf 819749696892747820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 123158993338444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264484920) (lf 1022431476434206768) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 303109) (lf 3227927) (lf 7674521151578461880332) (lf 303109)) (node (lf 1384489) (lf 1080963973643681799) (lf 8191201146618365050936) (lf 1384489)) (node (lf 1548473) (lf 123156980072494) (lf 1548473) (lf 1548473)) (node (lf 827491) (lf 1035951074228093018) (lf 827491) (lf 827491))) (node (node (lf 9887797121270329483268) (lf 3293511) (lf 828743699054985236) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 126452897726542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 1144016572148334646) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1022438071222370318) (lf 909387) (lf 909387))) (node (node (lf 12282175639) (lf 3252619) (lf 7674737329858134196246) (lf 12282175639)) (node (lf 12550824083) (lf 126458870685798) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 139650460008532) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 138000520839200) (lf 16175145137) (lf 16175145137))) (node (node (lf 12819030159) (lf 1144008872412823596) (lf 999913472794427424) (lf 12819030159)) (node (lf 12416639157) (lf 9371864818334892130348) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 123159664312398) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 1044959920468590648) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 139271) (lf 3227941) (lf 7674638245168773726220) (lf 139271)) (node (lf 12416524453) (lf 117660227510358) (lf 8191327249606954909756) (lf 12416524453)) (node (lf 55531042021443) (lf 918836590645182516) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 139653010145380) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731791) (lf 3490133) (lf 6936804515414115024916) (lf 2214731791)) (node (lf 97318524510351) (lf 6711574533) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 963870382527004726) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022431474555158548) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3359103) (lf 8117414153830718210074) (lf 3825475609)) (node (lf 103915996995749) (lf 139646903238756) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995625029) (lf 136354475753592) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 138004279394336) (lf 2056419) (lf 2056419))) (node (node (lf 1335331) (lf 1035923580867362862) (lf 7674692301558441803812) (lf 1335331)) (node (lf 102816351084699) (lf 1144037462198173740) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 1117019159478976590) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17114718399) (lf 1044959920737026108) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1646727) (lf 3178801) (lf 7305586271203111387150) (lf 1646727)) (node (lf 12550758563) (lf 139650460065918) (lf 8560262135479863541828) (lf 12550758563)) (node (lf 56630687899719) (lf 981883680853753908) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1022395190134030348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3162463) (lf 792716001010778134) (lf 1204243)) (node (lf 62125695688749) (lf 981902375437156438) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 1116992771199893558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1022420479572934678) (lf 16175177901) (lf 16175177901))) (node (node (lf 1532059) (lf 131950321729543) (lf 828759092217905184) (lf 1532059)) (node (lf 34638441930803) (lf 1144050653720461432) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038939215151126) (lf 963882476215369804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 846767996055027750) (lf 7986798647) (lf 7986798647))) (node (node (lf 88253503491431971867082756) (lf 981883683739484212) (lf 8117423167627042734118) (lf 88253503491431971867082756)) (node (lf 1548461) (lf 1008906383766503470) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 136354475212884) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 1022431477910601798) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 1044959921408114758) (lf 155655)) (node (lf 99517413531813) (lf 1035926877187244037) (lf 7674674293757002055728) (lf 99517413531813)) (node (lf 174830805049398) (lf 102266258964526) (lf 174830805049398) (lf 174830805049398)) (node (lf 52232909938767) (lf 139646433263700) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1253521) (lf 3162419) (lf 855761998686978062) (lf 1253521)) (node (lf 33538393350187) (lf 112159112200268) (lf 8560280150977884684358) (lf 33538393350187)) (node (lf 98531217821735768159698950) (lf 1008923976355463220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1022407284762116108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3391845) (lf 990874387567869974) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1035945570965700694) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784587) (lf 9372026953419035902006) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584211023) (lf 1130517865746268182) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698373275) (lf 819749699107340332) (lf 936845484885409824) (lf 14698373275)) (node (lf 65425170178103) (lf 9371729710346070769708) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804653084887) (lf 1117004865827668044) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130743) (lf 1022431475763118118) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1044959923018727518) (lf 1335431)) (node (lf 127005338443943) (lf 100064618512438) (lf 7674737344151785357360) (lf 127005338443943)) (node (lf 140200551866543) (lf 1144009971320078382) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 1035945568885309526) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11476770955) (lf 3350935) (lf 8117459183229922230286) (lf 11476770955)) (node (lf 97318390243469) (lf 8926167118) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 9372026952319524274228) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621465800) (lf 124804099473422) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 83418980840614172431630340) (lf 3457387) (lf 7305739397988488773654) (lf 83418980840614172431630340)) (node (lf 3557187603) (lf 1080983764853276679) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 12483067982) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 1022424877887946778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120956615032972) (lf 1035922479140667397) (lf 999903577189629984) (lf 120956615032972)) (node (lf 1515577) (lf 102266124795948) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1035940071327170636) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130745) (lf 846777891659677752) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1613957) (lf 3195163) (lf 828739301008474124) (lf 1613957)) (node (lf 3288670245) (lf 1144014369836744758) (lf 8117450199120411656248) (lf 3288670245)) (node (lf 4765294659) (lf 1116988373153382446) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1117012562409193562) (lf 1859779) (lf 1859779))) (node (node (lf 13758734477) (lf 3440975) (lf 6493992585651732906004) (lf 13758734477)) (node (lf 34637904994343) (lf 136348502523982) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 9371864823832450269238) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 137998641659924) (lf 1958125) (lf 1958125))) (node (node (lf 118209782145171) (lf 3473785) (lf 8191327228716233981974) (lf 118209782145171)) (node (lf 33538930286629) (lf 136354475335800) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1117010367815286870) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 124807320944672) (lf 974931) (lf 974931))) (node (node (lf 122056126677134) (lf 102266258702343) (lf 1044956066809085984) (lf 122056126677134)) (node (lf 16711622839) (lf 1035922479140995116) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962432152) (lf 1080983764853276750) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 25502253116) (lf 891816086956720188) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 598021) (lf 3211559) (lf 8191201122429109239820) (lf 598021)) (node (lf 8560118009301034123428) (lf 15033909381) (lf 7969876249829001691198) (lf 8560118009301034123428)) (node (lf 97926090784102505085681668) (lf 123157786034228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 1144046261780856944) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3178841) (lf 8560117993903508357140) (lf 5435957261)) (node (lf 96218744414351) (lf 126452763508820) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 981884781036519478) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 1044959918052671508) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877015) (lf 3506559) (lf 8191345245313766752282) (lf 14563877015)) (node (lf 134702591025317) (lf 1080990363466727526) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429731908) (lf 1117019163908309094) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712114357) (lf 1022420480512458788) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 1144009971790233646) (lf 8560226089090658467876) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 8855473077860397006892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 981902372551442516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089209) (lf 972881979761164350) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 1130524466708447312) (lf 286731)) (node (lf 810742502000967812) (lf 1080962874132037639) (lf 7674692308155511570480) (lf 810742502000967812)) (node (lf 1564859) (lf 123157785985070) (lf 1564859) (lf 1564859)) (node (lf 1576312102422495310) (lf 1117024657037197396) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1646745) (lf 3522871) (lf 1044913185855111182) (lf 1646745)) (node (lf 26941055082509) (lf 981896877879017548) (lf 8191345279398627213400) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 1035951071677956148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 846753702403866636) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 3359079) (lf 7674584207470803320854) (lf 10403094675)) (node (lf 11879702701) (lf 1117010364258517078) (lf 11879702701) (lf 11879702701)) (node (lf 61029271347279) (lf 963882482926272588) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927727) (lf 1022439171270885398) (lf 7449927727) (lf 7449927727))) (node (node (lf 14698373275) (lf 918828890909671468) (lf 855785088431357984) (lf 14698373275)) (node (lf 101717107957911) (lf 837769597792206892) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8486466156383682871372) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1044959919260631078) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3195157) (lf 6936615359831718608908) (lf 1335443)) (node (lf 127005875298467) (lf 123157517213750) (lf 8117504237917893689392) (lf 127005875298467)) (node (lf 17114325175) (lf 1008923975952810030) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 8855473100950141190230) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3260741) (lf 8191345238716696985614) (lf 13624270987)) (node (lf 130304007577741) (lf 119855693643854) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 102266795884598) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 1022418280012775438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12147957909) (lf 3441009) (lf 8560117995003019984918) (lf 12147957909)) (node (lf 12550840499) (lf 1117012563415990362) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 139650460008526) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 1022435873004388378) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120958896734348) (lf 1080958476085460999) (lf 1044942872669356064) (lf 120958896734348)) (node (lf 66524279136281) (lf 102266124927020) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691760790363645214744) (lf 9150621000632472748108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712114361) (lf 1022424879901212728) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 319495) (lf 3211553) (lf 1044912086343483404) (lf 319495)) (node (lf 7046832169) (lf 112162669387852) (lf 8191345261806441168952) (lf 7046832169)) (node (lf 13624729795) (lf 9372026949020989390894) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206628) (lf 9371981937213971415130) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 81605370723237347941498886) (lf 3211601) (lf 7010555462912068419604) (lf 81605370723237347941498886)) (node (lf 61027123601455) (lf 117656670355540) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980235) (lf 1116992771199713334) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1130500273425743892) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3375485) (lf 792718200034033690) (lf 1677910037)) (node (lf 11363464596172608782372) (lf 126452897726564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14430134419) (lf 1035947773545726042) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 138001997414432) (lf 2023669) (lf 2023669))) (node (node (lf 999903581216882830) (lf 95666437783598) (lf 8191147092427720228900) (lf 999903581216882830)) (node (lf 12416622745) (lf 1008926174841880620) (lf 12416622745) (lf 12416622745)) (node (lf 52233044189211) (lf 131956428636238) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 972880880249536572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3326247) (lf 8560172032700990390284) (lf 335897)) (node (lf 10994466657705893576714) (lf 12483067911) (lf 8117540274411494113342) (lf 10994466657705893576714)) (node (lf 918844288368394372) (lf 918833285667848244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1144040757645852772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731956877) (lf 3293529) (lf 7969849205141493235732) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 131950321729620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 123157516943414) (lf 130306155323589) (lf 130306155323589)) (node (lf 893029) (lf 137998775877654) (lf 893029) (lf 893029))) (node (node (lf 1269787) (lf 112159246352389) (lf 936838887815544864) (lf 1269787)) (node (lf 6936804533563976614036) (lf 1144040758115811430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1144050657277231224) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1022431475628900388) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 102266661404677) (lf 8117360117232259432486) (lf 8338730055520019054755)) (node (lf 12685107381) (lf 9372026947921477763116) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 119853479051348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712081633) (lf 1022425980218163268) (lf 16712081633) (lf 16712081633))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 990910671921840216) (lf 548899)) (node (lf 56628540203047) (lf 1144013270325116980) (lf 8560136023695180660784) (lf 56628540203047)) (node (lf 17114325175) (lf 1144016571611463726) (lf 17114325175) (lf 17114325175)) (node (lf 15101321435) (lf 8855419057754612645974) (lf 15101321435) (lf 15101321435))) (node (node (lf 1006739467) (lf 3309881) (lf 7010555459613533536270) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 112156897542151) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1035926877187637300) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022425976460066828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013723795) (lf 3178857) (lf 7674593214670058078230) (lf 12013723795)) (node (lf 16174686383) (lf 123159933132890) (lf 16174686383) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 1035940076964331596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 124804904779802) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684845197) (lf 94567060373548) (lf 855787287454646304) (lf 12684845197)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 1022421580829409328) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1089541) (lf 3326229) (lf 6493920523659648335884) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1035927978779656246) (lf 8560289146082511536176) (lf 8486322021408760414342)) (node (lf 1564857) (lf 1008926174976098350) (lf 1564857) (lf 1564857)) (node (lf 15101272273) (lf 9372026971011221946454) (lf 15101272273) (lf 15101272273))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 8191029990041315360788) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 8926298190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 102266796015670) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 10256777027746147745798) (lf 3391859) (lf 7305793441184017317910) (lf 10256777027746147745798)) (node (lf 12282388643) (lf 15033491556) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823225868432) (lf 126456320278612) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177905) (lf 124805710135328) (lf 16175177905) (lf 16175177905))) (node (node (lf 12819062927) (lf 1144008871808172037) (lf 1044943972181000224) (lf 12819062927)) (node (lf 94300641405253634983526424) (lf 918828887621337132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930391) (lf 15033073742) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712016057) (lf 1022435875017654328) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1368199) (lf 3326241) (lf 7305658327697637818380) (lf 1368199)) (node (lf 12416524455) (lf 12482936837) (lf 8191246184813662093372) (lf 12416524455)) (node (lf 1613893) (lf 819754094939258932) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 126458870415460) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 783705509597364358) (lf 3375445) (lf 8117360107336654782484) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 15033475156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140427) (lf 1035927976699134006) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958059) (lf 1022421578950361108) (lf 1958059) (lf 1958059))) (node (node (lf 2214797333) (lf 3473789) (lf 6936768489915630878746) (lf 2214797333)) (node (lf 11363464596172608667668) (lf 136348368306276) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 51133264076883) (lf 15033909348) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023651) (lf 124809334456352) (lf 2023651) (lf 2023651))) (node (node (lf 19327623184) (lf 123156980342830) (lf 8117396144929766834212) (lf 19327623184)) (node (lf 16711622809) (lf 123156845854764) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955625000986) (lf 131948912345166) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1720444884026638398) (lf 999902478013808700) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1187975) (lf 3359023) (lf 8191345237617185357836) (lf 1187975)) (node (lf 11745452195) (lf 136351925182584) (lf 7674737355146901635140) (lf 11745452195)) (node (lf 1630279) (lf 123157382545460) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9372063008604333998182) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3440987) (lf 7674539171474529533974) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 136348502523988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 1144037462869262390) (lf 121509793800333) (lf 121509793800333)) (node (lf 892973) (lf 1130500273559961622) (lf 892973) (lf 892973))) (node (node (lf 155037179535370) (lf 117656804573189) (lf 891803990382395424) (lf 155037179535370)) (node (lf 9002857884217955877012) (lf 1144046255673950320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 123158993158220) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 1044959919126413348) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528357437477) (lf 98964972617780) (lf 8560118003799113007142) (lf 55528357437477)) (node (lf 12685107373) (lf 9371756733043346669614) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 15033204820) (lf 6241869901) (lf 6241869901)) (node (lf 139654621692128) (lf 1130524465903140932) (lf 139654621692128) (lf 139654621692128))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1022439175968505948) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 918834388467810358) (lf 8117423173124600873008) (lf 88859811120685952352403462)) (node (lf 105015911309487) (lf 981880382318821422) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070935) (lf 1035951073959657558) (lf 14967070935) (lf 14967070935))) (node (node (lf 1812062219) (lf 3309885) (lf 7674674275065304383502) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 1080976068271767559) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028807) (lf 8855473082258443518004) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1022439170599796748) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801122323) (lf 3309929) (lf 8117360108436166410262) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 1035947767908483077) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396576851988690042896) (lf 12482936910) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718383) (lf 1022418280818081818) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832279693) (lf 123156845395975) (lf 891817184522125344) (lf 14832279693)) (node (lf 9076653869361651925142) (lf 8855256905078282829868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1035951073288568908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264353848) (lf 1022435874480783408) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 565253) (lf 3277079) (lf 8117243009348296425484) (lf 565253)) (node (lf 2751782949) (lf 1116992772072472630) (lf 7674701319752812838968) (lf 2751782949)) (node (lf 1548465) (lf 1035951071275302958) (lf 1548465) (lf 1548465)) (node (lf 843875) (lf 1080987070501879898) (lf 843875) (lf 843875))) (node (node (lf 11610988683) (lf 3342663) (lf 855765297221861396) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 131950321729614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 918834385179476022) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1022439170734014478) (lf 909355) (lf 909355))) (node (node (lf 14429659287) (lf 3375481) (lf 8117459187627968741398) (lf 14429659287)) (node (lf 6863008549520194945170) (lf 131956428808304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 981902378993926230) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 124806918242336) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966513807) (lf 810743599364210734) (lf 1044949469739221024) (lf 14966513807)) (node (lf 101717107974313) (lf 1144008871808450604) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930329) (lf 117654455763022) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 855787289937690684) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204807) (lf 3260709) (lf 8117360102938608271372) (lf 204807)) (node (lf 15637749925) (lf 117660227526742) (lf 8191345264005464424508) (lf 15637749925)) (node (lf 46734412161093) (lf 102266661617716) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1080990369439416422) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3359063) (lf 7231952420594004721684) (lf 3288473615)) (node (lf 105015240155303) (lf 8926298196) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140365) (lf 8486466144289054965814) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 1130517865612050452) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 3383707) (lf 7969849208440028119066) (lf 5972959257)) (node (lf 99517816152213) (lf 139647037456484) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076869) (lf 139653010636926) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 1022408385884373028) (lf 1859795) (lf 1859795))) (node (node (lf 2617548835) (lf 1080959577006932014) (lf 7969840206738331500580) (lf 2617548835)) (node (lf 9224227824150620029098) (lf 1035922479141126188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350227) (lf 1144040757645852750) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114587327) (lf 1022424880303865918) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1187973) (lf 3211569) (lf 7674521152677973508110) (lf 1187973)) (node (lf 12550758539) (lf 139650460008455) (lf 8191345268403510935620) (lf 12550758539)) (node (lf 56630687948871) (lf 123157382594612) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1022398488668962828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 3244383) (lf 828744798566613014) (lf 1543675923)) (node (lf 62125695688745) (lf 123159664697430) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 1144014369366769718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1022421579084578838) (lf 15906480301) (lf 15906480301))) (node (node (lf 1794203) (lf 139646903238663) (lf 846773490995822624) (lf 1794203)) (node (lf 31339772796967) (lf 1144050653854679160) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110882003) (lf 123158993207372) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 1022420480646676518) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274378863047984037892) (lf 123157382332423) (lf 8191246172719034187814) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 819750796404375598) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 139653010145364) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1022435875957178438) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 1130531063107223622) (lf 286727)) (node (lf 6641602578041397330052) (lf 1035926879268028468) (lf 8117396151526836600880) (lf 6641602578041397330052)) (node (lf 174830805049390) (lf 102266259013678) (lf 174830805049390) (lf 174830805049390)) (node (lf 69825364451415) (lf 1080990361923141716) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1384593) (lf 3375413) (lf 936826793187606542) (lf 1384593)) (node (lf 33538124898341) (lf 112155823800327) (lf 8117540284307098763344) (lf 33538124898341)) (node (lf 127008023060679) (lf 1008926175378751540) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 1022408384273760268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422740499) (lf 3424613) (lf 999881586956828694) (lf 3422740499)) (node (lf 11216124826914795126800) (lf 1035945571099918422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523139599) (lf 9372062982216054931510) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 1022435872735952918) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550627475) (lf 102266124468229) (lf 990888681219162144) (lf 12550627475)) (node (lf 31339772698647) (lf 837768498280562732) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1144026463994544204) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 1022435873809694758) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3293455) (lf 1130531064717836382) (lf 1597575)) (node (lf 127005875314855) (lf 963870384875814966) (lf 8117459201921619902512) (lf 127005875314855)) (node (lf 17114325179) (lf 981880382318870574) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 1080981565830103126) (lf 15101321437) (lf 15101321437))) (node (node (lf 13624254603) (lf 3547567) (lf 8191246159524894654478) (lf 13624254603)) (node (lf 130304007577765) (lf 9060384846) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094345) (lf 9372062981116543303732) (lf 7047094345) (lf 7047094345)) (node (lf 1117024664621465768) (lf 1022407284896333838) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10182981059645284720644) (lf 3285391) (lf 7674674279463350894614) (lf 10182981059645284720644)) (node (lf 3691405331) (lf 1080983766396960858) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 126456320278606) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 1022425977399590938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120958896783508) (lf 1035922481221517356) (lf 1044939574134423584) (lf 120958896783508)) (node (lf 31339772813353) (lf 963872586382098476) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 1080976068271964236) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 1022420481854636088) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1105927) (lf 3244315) (lf 855760899175350284) (lf 1105927)) (node (lf 3825541157) (lf 1144014369366392839) (lf 8117504242315940200504) (lf 3825541157)) (node (lf 13356277955) (lf 1144009971320258606) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1144034160576069722) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 7231862348601457147924) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 139646903238734) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 981884780365332534) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 1022407285298987028) (lf 1941731) (lf 1941731))) (node (node (lf 14429905047) (lf 3506553) (lf 8191345243114743496726) (lf 14429905047)) (node (lf 33538930286613) (lf 139653010202750) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 1144031965579558998) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 138001460477984) (lf 811091) (lf 811091))) (node (node (lf 122058542629014) (lf 918829990421299246) (lf 8560036937906308562980) (lf 122058542629014)) (node (lf 136901614297257) (lf 1144008871808499756) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187843141784) (lf 1117012562409111630) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 25502122044) (lf 1022425979681292348) (lf 25502122044) (lf 25502122044)))) (node (node (node (lf 204817) (lf 3227943) (lf 7674701295563557027852) (lf 204817)) (node (lf 1400875) (lf 15033909255) (lf 8117459209618201296958) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 102266661797940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1144050659827368056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3211609) (lf 7231970434992514236436) (lf 3288604689)) (node (lf 105015105872015) (lf 126450682986503) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 8855419040162426601526) (lf 114912724082885) (lf 114912724082885)) (node (lf 925805) (lf 1130531059751780372) (lf 925805) (lf 925805))) (node (node (lf 12416393365) (lf 94567060045829) (lf 8560280126788628873242) (lf 12416393365)) (node (lf 134702591025301) (lf 1117019160351539302) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200349672429731860) (lf 1144040761672581222) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16645005492) (lf 1022421580024102948) (lf 16645005492) (lf 16645005492))) (node (node (lf 12013838499) (lf 1144009971319816199) (lf 8191345250811324891172) (lf 12013838499)) (node (lf 1548349) (lf 9150620983040286703660) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 123159664312404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114734817) (lf 1022435875420307518) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 1022439175163199568) (lf 548875)) (node (lf 810742502202318980) (lf 1116991672560844852) (lf 7969840213335401267248) (lf 810742502202318980)) (node (lf 17114325179) (lf 102266259144750) (lf 17114325179) (lf 17114325179)) (node (lf 1576329145188302926) (lf 1144046255204073556) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 1646761) (lf 3178809) (lf 7305658328797149446158) (lf 1646761)) (node (lf 33538393350157) (lf 123158993608780) (lf 8560289170271767347292) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 1080987067951743028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1022420478901846028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3408231) (lf 8191093041535610290198) (lf 12013707411)) (node (lf 132503030849709) (lf 1117010364392734806) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232238784527) (lf 981896881435787340) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 1130525562327777302) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094669) (lf 918828887084204039) (lf 936849882931986464) (lf 10403094669)) (node (lf 105015777091751) (lf 7527091331768779194412) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1022418282294476848) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3227925) (lf 7674485122781442850828) (lf 1597587)) (node (lf 127005875364007) (lf 123157517230134) (lf 8560226095687728234544) (lf 127005875364007)) (node (lf 12819341497) (lf 8855401021365870575662) (lf 12819341497) (lf 12819341497)) (node (lf 123709890961617) (lf 9150621006130030886998) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 675621310113693716) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 119855827861582) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 963872587053187126) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621220008) (lf 846754801915494414) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 810731505810817156) (lf 3457393) (lf 7010609507207108591638) (lf 810731505810817156)) (node (lf 12148170915) (lf 1144034161046044762) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 119859250413652) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 1022438072027676698) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111055) (lf 1116987274514333740) (lf 936857579513495584) (lf 10403111055)) (node (lf 66524279119897) (lf 1080966176693944364) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048106303450790821912) (lf 9150666036628746534988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238745) (lf 1022425979412856888) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 581639) (lf 3244321) (lf 6493992581253686394892) (lf 581639)) (node (lf 7046897705) (lf 12483338318) (lf 8560280143281303289912) (lf 7046897705)) (node (lf 14161600707) (lf 9372062977818008420398) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 9150666044325327929434) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 9961593105863934074886) (lf 3244369) (lf 7305703368091958116372) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 117656804573268) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504387) (lf 1144014369366589494) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022418280415428628) (lf 1958115) (lf 1958115))) (node (node (lf 2214797335) (lf 3391869) (lf 855768595756744730) (lf 2214797335)) (node (lf 11363464596172608782356) (lf 131950321729636) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14698569923) (lf 1080983769819512922) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 124808529051680) (lf 2007267) (lf 2007267))) (node (node (lf 158331889188880) (lf 95666572001326) (lf 8560081973902582349860) (lf 158331889188880)) (node (lf 16711622837) (lf 981879283478380588) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 136354475212878) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640414) (lf 1022435875286089788) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 598041) (lf 3244331) (lf 8117504218126684389388) (lf 598041)) (node (lf 11745468587) (lf 131953878671472) (lf 8560262132181328658494) (lf 11745468587)) (node (lf 109964384813188) (lf 8043699249423435006004) (lf 109964384813188) (lf 109964384813188)) (node (lf 8781695141208057757862) (lf 1144046255204073572) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456911) (lf 3342681) (lf 8117423157731438084116) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 131948912214023) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1035951071812173878) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1022407285433204758) (lf 7315693645) (lf 7315693645))) (node (node (lf 155032951603210) (lf 9060335621) (lf 990882084149297184) (lf 155032951603210)) (node (lf 9002857885867424759972) (lf 1144040757645852679) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 112155823816780) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1130517866685792292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 102266662068276) (lf 8560081975002093977638) (lf 1351717)) (node (lf 12685107373) (lf 9372062976718496792620) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1080983764853276756) (lf 1810525) (lf 1810525)) (node (lf 2040049) (lf 1022431477776384068) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1022438076188426328) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1144013269854748679) (lf 7305766433879904206896) (lf 88858040197222780681601030)) (node (lf 1564847) (lf 918829987132964910) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 9150566962934502342742) (lf 15101321431) (lf 15101321431))) (node (node (lf 1812045835) (lf 3326265) (lf 7674638246268285353998) (lf 1812045835)) (node (lf 90673421184014633310388236) (lf 1035940071326973957) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528773) (lf 1080962874132430900) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 1022431474018287628) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161207443) (lf 3211625) (lf 8191102048734865047574) (lf 14161207443)) (node (lf 11879686313) (lf 123159933149274) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 1080976073238118476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 1022407285701640218) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832328845) (lf 963864887183458348) (lf 990895278289027104) (lf 14832328845)) (node (lf 135801968320663) (lf 8043600165833586163756) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 9150566957436944203852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 1022424879364341808) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 106501) (lf 3162391) (lf 675616912067182604) (lf 106501)) (node (lf 8486322024707362447494) (lf 1035927978913873974) (lf 7010609525898806263864) (lf 8486322024707362447494)) (node (lf 1564849) (lf 981880382990008366) (lf 1564849) (lf 1564849)) (node (lf 1013431976714764496) (lf 9372062999808240975958) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 738671705165398036) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 126450682937349) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 1080966177365033014) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 8117450180428713984022) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 126458870415365) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653840) (lf 131953878499412) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 96763667415072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14966546575) (lf 1144008872278605868) (lf 972891874627551264) (lf 14966546575)) (node (lf 11511308765289750265880) (lf 1008918478260371500) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 131948912214094) (lf 123709622509721) (lf 123709622509721)) (node (lf 16711884985) (lf 1022438074040942648) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1630343) (lf 3178789) (lf 7010555458514021908492) (lf 1630343)) (node (lf 15637749927) (lf 12483338324) (lf 8117504244514963456060) (lf 15637749927)) (node (lf 55530236715075) (lf 8486322028001467220020) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798886) (lf 131956428636260) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3424597) (lf 8191147083631627206676) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 15033073671) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 1144014369366638646) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 1022424877485293588) (lf 1859787) (lf 1859787))) (node (node (lf 3825410069) (lf 3506557) (lf 8117360110635189665818) (lf 3825410069)) (node (lf 101716973740197) (lf 136347495727111) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 126458871103590) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 124809468690464) (lf 2023635) (lf 2023635))) (node (node (lf 158331889188880) (lf 95666437914670) (lf 8560118002699601379364) (lf 158331889188880)) (node (lf 9150418326558640242840) (lf 1035951071141085228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765570287955624935450) (lf 136347495727182) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 14093884494345342271550) (lf 1022439173821022268) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1253511) (lf 3440943) (lf 8560280119092047478796) (lf 1253511)) (node (lf 12550791339) (lf 136351925198968) (lf 8560181070686570725444) (lf 12550791339)) (node (lf 47834058006599) (lf 1116991671688085556) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 9372063014101892137072) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3473755) (lf 8191048005539336503318) (lf 14027202705)) (node (lf 1450033) (lf 139646903238740) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1035927976699265078) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 1022418280549646358) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 119855827861509) (lf 936839987327189024) (lf 1269907)) (node (lf 9002857885867424645268) (lf 1144046255204073479) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 1080976068271784012) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 1022413883576811558) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894308389) (lf 98964972666932) (lf 7010609516003201613862) (lf 55528894308389)) (node (lf 12685058221) (lf 837769597926424622) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 126458870415444) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1022439174357893188) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1130525567025397852) (lf 1597573)) (node (lf 96218610196643) (lf 100064484245558) (lf 8560145030894435418160) (lf 96218610196643)) (node (lf 12819325111) (lf 123156979892270) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 1080987070233444438) (lf 17114587355) (lf 17114587355))) (node (node (lf 2885902347) (lf 3162431) (lf 8117396132835138928654) (lf 2885902347)) (node (lf 97318390292645) (lf 1117004866700378188) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 9150620987438333214772) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 1044959917515800588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3342697) (lf 8191147084731138834454) (lf 46732801155093)) (node (lf 1466419) (lf 1035947769988956250) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 117660227125326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341934) (lf 846761398985261082) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14832607381) (lf 94566926286892) (lf 936853181466918944) (lf 14832607381)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1080987069562355788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543862660726840) (lf 1022438073504071728) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1155205) (lf 3293463) (lf 8191029985643268849676) (lf 1155205)) (node (lf 3288670247) (lf 1116992771199516679) (lf 7969849224932702535736) (lf 3288670247)) (node (lf 1515697) (lf 1080987067549089838) (lf 1515697) (lf 1515697)) (node (lf 811075) (lf 1117015867520909402) (lf 811075) (lf 811075))) (node (node (lf 13758472331) (lf 3440973) (lf 936830091722489876) (lf 13758472331)) (node (lf 1433647) (lf 131948912164871) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 1008918478931460150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 1044959917650018318) (lf 811083) (lf 811083))) (node (node (lf 118209782161559) (lf 3408249) (lf 8191246163922941165590) (lf 118209782161559)) (node (lf 1482805) (lf 131956428636167) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 123159665131606) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 138001057775648) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966841495) (lf 819750798618968110) (lf 990910671452045344) (lf 14966841495)) (node (lf 101717107974297) (lf 981879282807242796) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117015867454570696) (lf 1117010363385823310) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056411) (lf 1022421581634715708) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335879) (lf 3309861) (lf 8191147079233580695564) (lf 335879)) (node (lf 12416589993) (lf 119859250765914) (lf 8560280145480326545468) (lf 12416589993)) (node (lf 55530505183301) (lf 102266661666868) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 1117019166458445926) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957263) (lf 3424599) (lf 7674674278363839266836) (lf 5435957263)) (node (lf 97318524477583) (lf 6711574535) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 8855401025763917086774) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 1022435872601735188) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 3408255) (lf 8117504225823265783834) (lf 5973155865)) (node (lf 103916265447589) (lf 1080990361923141637) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076821) (lf 136351925076068) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 1022413883442593828) (lf 1859763) (lf 1859763))) (node (node (lf 2885984291) (lf 1116988374025961518) (lf 8117414159328276348964) (lf 2885984291)) (node (lf 9224227824150620029082) (lf 1080958476085919788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350219) (lf 1117024657037197390) (lf 122610379350219) (lf 122610379350219)) (node (lf 9408965512754617893054) (lf 1022425979815510078) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1253509) (lf 3244337) (lf 8191029986742780477454) (lf 1253509)) (node (lf 6862972516324592599178) (lf 139650460082302) (lf 8117504250012521594950) (lf 6862972516324592599178)) (node (lf 98530627489893313900199942) (lf 98962758074420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1022399588180606988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 3318163) (lf 855766396733489174) (lf 1812111379)) (node (lf 62125695688721) (lf 123159664713814) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132620) (lf 9150620988537844842550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1022424877619511318) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 783720902088310828) (lf 855780690384781344) (lf 12550627475)) (node (lf 31339772796951) (lf 837765199745630252) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 112156897607756) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800375) (lf 1022421580158320678) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274414891845003001860) (lf 123157383012404) (lf 8117504232420335550502) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9150404811357684154414) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 126450683117652) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1022438074980466758) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fce0208043065a0fcc1ba53f1807e010c187826f056d4fbe1e793ed87f20db29edc04100860cac9ed53eb83f23d929f4c23d1f194f0e9e18072a7cf0b6c17183e4a7cb01cc9e180baa7c70f14204839aa7c3047c98453df878a104c1cd49118e2a19b2462c911128623129eed2a9132124264988908a7b70f141b953d990a2075a9ebc7090ca9202e49d880b00e54f5646981d1114a21529cdc521273601ca9d0c073274207ea9e9c6ed0c760dcc1b881ef07ce19343e293d1920e250c4a953cf82c6024216ec2dd04654f362c1858b039520de4a48836926b254449a874aa797142c2ba8aaa901b203403953c983a24ebe9d7883aa5a34f1c09188e7105b252c4164815902a4b4418553c7894216ca9e2c07301664f0e9d58808a783213c0ec53bf9bd617dc6c853bd8bea17cc6be53bb81fa04d29dcd3b91ba2181471153b98c0e18246dd4dc19c8237043058e12a76f073c97fd2ff10294ed624b9308926f250c49b874a91d324ec47453b39096207e4a4881ea763074447493af9276213a470c7790af2238432a53ad919a4eae4a58814a7530e1c98453a7902a252c41c53a596362c640484dbd8c0e18246de53a39106076447f8852a7432164404480d901a048c4938830a73f16cc982c073260a23aa9cdd39b10154e76474939b9276233a9ccc05105e9216e49d885a96bb2d6c5ae8090a72f03c4048539582d602429c9c15102be15ea9c8d36525394e3e2a4844f09154e3612281faa56f05ec95b53358332468a490c33b06724d2a46fc94311bd1b0e3618727266a24829c5c0f70121244e4988912a7131b24362842d0d4d4e1e1f8818526d94c7e31e931ea70b0fc49b653838ee61c243e753818dae1d742f5537f88fa19529a7c7c1066610241f25299896e024294bc7c1252e0f8c94c833906764d3a421c94910854df6428937ba60a01ca94bc7c10dbe09ec13e9296912324ec448537987e24da29bbc3f126eb05ec9b6489591fe22529b9c6650d554dc638187ce924b2494361534d8f821d8419c833b269a17b24a7c7c10bf606142f485e70dbe1d841f248019002253a9b7c51b0e554cc63799330a6db1f0413b840b07c14dae13b86e08baf23cc40285d6a6d305ec2e144258f8209dc212871d07ba1d643ef48f18dfa031415c480591e220144a687c2a68b257447845d78bae175435d9344a6cf1c3c3ea495b8eee1f4a479c95b12be2014400894d11e64d9a983c073260e0ee29b3c5d726cb1ad43e153418f824d029b1c3a505ee11022e1c7c10666107c1ef45bf8b7e02342e153618f82109c3ef535f8f82063499f459d8f22051c1d145978b3a1d5c2cb535d8e221ddc20087d0a6b71f0c98893598ee61c243e8465d8c7a19723e5c6f30f954d5e321864704654a7e94f87cea6ab201449086c291f31b0c4a6895d1241200e40188f8a6a71bcc2fa92a8a6534ca4954c6090f86253440288f112b64aa29a8c95111e54d3e268934d899e00ca9a5c4cd099200ca9a4c51b09c514de29b88f2a68f4c944b053458e8a1f3a9a1c6450c8e00ca9a0c3f107c14cfe2a4861d0bd94cf63ba860b0f9d4cee4aa88c19262230299cc729266f253c4a8892a92534a6c49448758dd64c8c3948875266b257449453338a8217c42e9533192b620144a685f50f854cbe38187d0a65b146417d872aa6571e440a3839ca6234c444ad53298be63202993c7610b3d21de43b932592862442991c26905f60b4a990c9610f9d248e49186c2a63f11f432e48e1922624c4470531d87f60ad298dc0c505754c6629f8578a62f18c42e453158a921e4430e81470b3d4c4e478931192ba253243cc93110f14c3e118871b04694c36085812ea6171e141e287baa6130edc039930791264c16493880c8cc3111c24642e180aa1984170823286ef010c12881e304150db61b6875306ed4c0e0aa80ff0242074c980c82d25ff252c42641758a92179a0b9c175001605ca97ec0e1039d4bee088810f0ec54be6001800502dd4bde19683dca5eb0cac1ce52938f1e4a4a979c4ad0a694bc62be85850ec54bbe977917b049e462a977c24b049a464a976c04102ce0242967c66509624b3a975c6430cce1b82974c1e304114b8602b92e0a5cf0154137827104654b968ce849d234d4b8e129825105694b7e96f91ad093e46f2970c44d09154b7e25384a323514b76948849125b712ac25684f8a5b31f0413986e0a59f015496752d780aa095404852d584960ec2969c4cb0dc14b464a5887ca59f08d4018848ea59b1ce429d52cb80ae12c404852c989761ed439c86ac90b3252c42c52c784a201540f18234a58b0b7402a8253046d4b0e0078003000201cc23f88071167252445952c18a4a024295fc4bb01214af60c6818b881a4ae20c4c189031600ca95dc5490f7e17b4267848c8a6f20044af45318a62022429b5295a52a17b295cc7c1256f09cc1f783e0a56b0fdc22052a58c761bc495252b3828e1662958c32d06e94abe41d893b10454ab63df84cb0bd54aae0a381c6a5531c3c26387cf0e8a174a953c6f507d21f12952c1f90c9d4a8e3e083f107b94a8647888f3100a20044a6895f0f861ac43e7529f8d86257c491c95112454a762a085f30ba54a6e4ae895aa53317ac3b083e2a52f17ac94ac54f0aa200ca949c6430e3608bc3395291889a124a353c78b0fbd1a96352808f0d4d) (ReplayFast.packedGroup 6 0x73aa3fc08f01161722a3ec32d06e150be1fa942ea8f710dc3ef441988321f7aa3cc82d100d51de04285c8a8eb061494b547389961aeaa38c18528d551be29f8564a8db09cc1ee546b899617f42f5434191ae23ec49b856706821e72a34c76b0d69519e4af946590021f0aa31c6ed0f855186139945ca8bf1504a2c53bb89964eeaa2ec3ed25ed4a8620594248d771bf406284fe8d6b4a842e986b50d761f0c98887cea8b317cc9c892a10ba6257ca2c545b914e233aa2cc6bb0f9d2376484864a91b3118c377853f0aca236446a890911ba192c2bc94578cea11d43355455a6221f12a29c71b0cd551460f38206a89f06141f89296a89b236c4ab544b81e20bc2a1bc44709154a763b794290b4a4a7423a88f5286e19aaa24c4bd0cd5511e38c87870ce619ac12b86aea88b17cc37692a8a887095c1185441a6a2174aa1fc465114a01caa1ec94328771e64a1cc90d127950de47d86750f3150d6400893ea867098c35454318cf21e6aa17c27307c550b61f983e2a8570bc41798275046950a62a285a5253a15e446f88f4a84f220c404542584ee0f72a11c0e7284320244418308a82719e496ec6ef25b9500e98987c8a7fb093c1208938a7234d444009390a7cf1fe441053e5826e20dc3fe431386260c4404853e38c96159446d890aa7af1bcc3e148058de617d440285450bea13142e953bb8bf217929c6c2610d514dfe2a09333898e174a18bc319062e0242991c80911060c2a98dc6130a92179296ec4630c954aee1348906a52b056c984495d8b4a1e624a8c4c52665252e01b93e491c318f4470487585f621d24a4c7bf2529250e3bc937e9283015c96e493b80ae4aea49cc63d28250f263c883c892671f049f3493180964eea497c63d27ad249e37d9402924b1bec9fe42dd80aa0b7248fc33327c5247601d938c92371c1c99149198dfa4c6a32dc63d0cb5196631e86588c9718ec32541218072048232ac63d0ca907f601d81fc83ff00ec0ff41fb807607ea233c03d08cd119601e846488d300f423440b7806e02da05cc037017102ce01b80b2816b00dc05a40bb806e02ea09bc04b026d04d602581348273012c09c4133809604ca092c0390249032602480c8819b012406640cb8092032a067c049019d086602682188437013410d4217809a085a10ec04d0439049e01c812688d700f4235420180760802091c0390245120602784808907013c241447f809e11fa242c04f0909195e31e8656920b2544482480f92ba203a486c95d121923764ae88dc802f249c00b48ad924e22b2434c92710d12176493885c9033249c40c4901924e246a440c92711012096493882491a3249c46848b9924e22e23fdc93b0ff522de49d891890cf24ec433483b927620ea417c93b105d229e49d88b6911b229c4464873914e21ca471c90111c5236e48088da9187240446149079262249247fc931125d23ee4a189409113250c44448d79286235a458c943120d229645288b091df229448f48d3914a23ba45ec8a511a522ae45288bc913f23fc48e489d91fe2272441c8ff110521ae47f886a90bf23fc42f47f992961fe244cc94b115522164a58898908b252c422432992920ca23fbc9490fed21be4a488fa90c7252444f48119292218a3a5c9390e95203e499874a86532214194426d90de09b2039c81100e520264078072900f202403947fd900e01ca00bc7fd002d1ffe3ff80168ff71fec00b47f98ff2005aa0fc4630dde139405882bb03de193a326c63b0c99193e31d864ea823015ca08540d8c8a50329fdc6f927f54e3e02b938ea56f1f0495b42e184a60b82987c055261d4c36020930c8cc3015c330533d8e1e4cf299fc7bf267d05d63df8174a5ef1f0497b52e984a24ba2967c257259d4b2613192c884630154118423380aa08ca11ac055046908e602a8238891f015c247449380ae124a246c0570919122e02b848a8923015c248529180ae4a423efc7bd0fbd1a9e3de86a6846f015411b4209808608222f4c7bf0bd1179e3df85e687cb1f041f245ed8f7e17b22f2c7bf0bc917ae3df85ea83db191c0f644538c8a114a06ac05101a919ce32186728293014c0a440c7807e031a097c041025d19c632186708cdf190c337466d8c8619b2335c6430cd5081e0218206841f010c107420b8086082a106c043041911b6022846c88e30114238446f808a11ba239c04508e50f763e083dc87bf1f041ef43e18f820f821f1c7c107c5502e021940aa7e31bec9f853818f7e4e029abc05526ad1fde3fb8016a83b02b4370541b80e604844168808889f123c322844f0ec5506636c827d04f61d8c2a6c54b0a9a00caa0bc6d9282d4b460ac803d25a1505e36b80af268550560d681a70146031aa09c7090cad5046226848ca81f014402a82ee9223190c1178910a5671bc40fc8294a357015c2cb43c98c2e4aca1e3c3c9078d45be8d5864922dd503625784b508a50f1e1e38090a81701e4012820aa813014c02a83a2a80f18f4386877b280d4f7e3c293dea80f085432b5405807e010c1f3940313de0fa44c4540386360af2a00c157261121de52585f714ad0b4e43b82d2a7ff1bb43e253fd863609cc15b4871926221c29fdc03f008a14a428153f9898e4a72488c69b0f022442463c931118d4fde30387cea5a3158496853f5867a1d8a9edc76527b54fbe020804327dd)) (q (ReplayFast.packedGroup 6 0x543c18582bf00ca0ee41db833f06f24c3409790ff005a0e1c8b982510461019639084950f26019222bc01522d60bdc2db810d025e06441b1844080cb1a3c8d3825d0d5d0056a8c919b08be42f4146806b234654648cd9507051a005422f90bd0d36095c8b981dd0b6e01940308071102e204c42d891d03fa0cfc22b812f01f604343fb8097229d468e05980bb012e137c8a7819323455466a83828d002a117c85e869b04ae45cc0ee826305ee16dc03580712a3200bc097833f03f6216c40b80b3012e453c0c884408d3701042db8495259602448ce84970d36466a22fd507002a0a34a8491a10b6e01bc035849508be003400881dd2a5a02cc8b9881700aa095c41792990242466c1a4953b231a1ee42e4445faa0e00541469509234216dc24a845f2a620d248c682630f721724a9d919b0d364a62a9dd5092342127c2b1919f0c5e468aa98c06f00d601c40fd885f1066206c842c121001602ca34dc495004e11ba22fc11b2a0e005414685b7092a54ec22f919d0932125c8cf919b2532014c028802721fe421423680fd0d3554b6037806b001a0044a98445f802a541c2db8057051a54ec94c919b092a024400f9509234201bc03580712a7e20c40918127001603f407f833f069202cc87f914f231a205c2c587b907ae216c247839303fa06bc328917308be54b4842553f80d601c440c885d0176117c0fe553b80de01c412b826322e646340ee8349024e54740fd5507a5ca469c25195072335545e31a85c8802b125400a852fa34e4b942519505233508062c59436802b005485e953f2336127c8cf80f1210a025424b919d010e0a34a8491a10b6e01ac24a820108be02dc40b881b1026216c4419541002203f448e90ff0692162c8c687b90b890806a9f919b093e467c0789085012a54ec00a90bd2a7e466c24f919f01e2421424b919d010e0a34a8491a10b6e01c424a81dd22e61994a8b8201069246343dc85c90a5e1ab2a8bc09500d654e200ad53f2336127c8cf80f1210a0254146806b2a72021ca9f919b093e467c0789085002a004407d828d0b6e247419f812e802b025424b919d051a01ac03880b3102e206c409885b110655040fe820103b600540ee833f22e619942db8495025e4c3401790ff091e15b4a8b5541892e4674035806500c201c424a84570fee076c0ee91730cca08cc35482bf0e420c12a9fd509234216dc24a846f08e6111ca99d19d0932467c2959532aa770a3403580712a7554f642f881aaa7707f4a9cc85b2a6f205c05955358c52072aa99c7b30b9154c605994cb024554be07f8122aa5b01ac03882c7012a086405b93ab10c954ae41c9529905a048a2dbc5b723425426250919b09365422a93c00b0169549687f952381fa048c4158837126154860ff951f8436204442b551d90be20caa8dc38703ba086aa8bc06f00ca018441b87f7026e07741bc823522e5540e04a9502a34b4eac410469ba17a01bc03584d309de411c04a8123299602d22dbc5b7092a545c8cf91a52336128c24b91a7233a1244a8d80850d3618d429c469b8a521a6c2df551b810a546a8d2c5b72a2e467c0428495234a546e31a8532a34b5464018816521fe05a485e80fd02d64634045806f234a205c4178121067e0d24105916aa34b05a42db9517233e13bc823951909a600c424a9437233a059487f90bd01fa05ac8c6808b00de01ac05a80bb012a025c1409085229e08240db916b234a0d242bb94cf8242533c09a5519892a11baa8bc4950932127c8ce94372335544e223846c8b6f544c8cd84950b6e467c24c9505233916dea89919b0b6e021424a85390e725456a8292e4aa2716dc04284950946127c8d3919f2a231ce429c550f80d601c41478302aa1b467c24f919aaa07032ca818820908f04140b881351076211aa85c4992a134674a83c4952a0b111c2375503a75602d2a80c097016605c44218812a9ff1d7c3aa839ea9fb09641055339a6721f0aa7dc25b041153e63c2839aa533011494c54f78142031aa7ac5ff0d7553ce6fb85f31c75251e47d879a91c7238c4a354f18c0e51a2358c6b10fa153be407893ca9db041409954eb81ba036c8c254e9813a032aa73c0e901be4202a72c039007a00ec86354e3894a4042a70cffd1f0e194c80d46999012227c34c54df8dea1f12a6ec54d0b31536e3b99359268e24baa6cc2710dc1535e47d8960a9ab07740fd54d3854a0822191cee506963dd20f8c32303e20d4aa64c3332991534609094cf905a20e2a66c24926f51086199842107bd52a637794a8a997206441854c9883a09dc1f254c7898a1392a62c22f0745530e0728523275a02daa60c3330ec552fe3b594a4a97b0ccc20483dca97707e432654b9864224daa5bc63b126d52d62a0876b28b151b61f7946ca9670e941ce54b18eda24daa57c26f057152b607080ba97731bcc5dc54ab8dda1bd45ef45d58a821752a54c4630c9d52461f99490a94f21fc44883b8a94b1f0c98887d2a9471e343b154a18d7e174aa49c6f52925527e0508032a93b1c7420c549b8dea1f0aa45c40b29155266190877aa92f16942bd4bb98dea2ee2a4ad347280d524e1f487c88ef718f43bd8936a9230cb41ef52bb8e264aeaa47c27d07c1523633a866ca91709dca2e548991f61e72a43c0c50dfa09bc18682b8a90b203c4a65483894e5206074937da6fa) (q (ReplayFast.packedGroup 6 0x2ce60268b391f1957a625795e8ac3705ac25785c8a8671cf4a19561981fe4b42717d00b0e4a3e7a716c6431c4a38bc3428e2c9b6714242b78db2ac2f190c70696159c0619dc70456139b0a360433c8d7eac2319dc651560f8cf23272b06c0e1012e582e9db80b2ac1313642ae8d7cabab191caea56079f6e1e5c80b5605ac0639543428e5cac0719e433e8e56ac033c7478b83491d8157fe3248f48abfb053c09a55fb915a20f2afcc04f00963c02afbc0e7264557d63aa875d0c861914246859aabe7191caf8c25d04154f8e377846327c557be7a485611ea557b6322846eabd7227c40455e98c8619142c1848eabcf0b1c8cd55e5a75602caaf1c4eb096611b2af0c3871dd5574e02095d2abbf1d543af86430c8e0e741cf84290465577633b95db9eea3b941a48fbaabb3190c03d80790d512cfe7b086491f592ce63218b33167219dc59f517381ea45caaebc0f50a65575612d820aa0333cf479983491d85400e80190190aea3c32ae9c10d01464d0aae8c4bb0e7a03dc29c55cf8e061dac3e855cd8c0e34fa9b9c4b126e54c1698285ac917322e447555cb83d60cf2ae4c1650b160522ae3c3ed0b8557160b2858b2b8712bc2e2537384ae4dca5abc7970c922d5aae0c8ad11d556fe2c785930ec556f60eb884d2b7720b409055b9876e56de44893c0ab6b095411a530d82c24c32ad9c1e3040d56c612982610ce156be105837704ba19b2ad6c33904f60f72a21c673288619aaad5c6fd057556a607980f709f9569e3d287ad0ec54a5e0c285fd252d073602980510399568e0c6934d2b45569626585f90bd1568e0c6894907c94d363b0934c92931b7c13d827d129155c62319570a8b315043049458ab431ddc3e8554faa9e24f2acfc4cb0bc95676016820aab3751543e749438c7a250aaccc7c326264ccaa1ac7c3286a1e623bec3210efa203aacbc61b0fbd50f6382863d0cfa50f2acad4350f39564e486894cab23255447f8726a69b17b4268934cab1f15242ca53f78eea4fda2f1c5e3252d56369af818d0dbe0f92ac5c6850f3156261a2864cab0f06341ef55858be64aa2a60c7c12981560e1fb836eab03184c0ba557d8c264eea182c0b32afa0c12abfc0e3060602ccabed3ab10f95566aac8798aaf7222447d8937069e15643ce55798f3623ec49655778f1a19aaabac7970ac955ce48488f6aae3192c27088c39186242aab7c25d041d55b625b8472aad70c84407451388fa4cf43058963118e144aab4c32b0ec5559e33a82f70e5155960f18230aac71d641b755618c261652aafc9051255251e4a38960aabb1a1432695590f35556e342864aaab3241449f48dd91ba2512aabd29b0fa15556198812b06e1554e3ab87baaaa304c497a554fa5361f3aaa6c9290f9d552e2a4946a8f4f2f042f98bcc822b045408b87af0f4e1d8aaa4c0db039d551e0a49545822e04543b14829915620a2aa1c2750456550638d82ecaa7f54343fe45038d8a1b4c27e44fb8a061b2c27d53d581d24f5428e553b867209ec1f1553582420ec4a99c8951065549624b84450246411c23255198ca60862a8ac0e92781543e070803702aa049c418881926f6000c05a550d906e04caa85c03701ca1ff2a84c4ed08d9197e32f848caa0f1b3436f84fea9ef4ec42d6533986c604ba993c7b9097a1aaa972c8ab1081468e027804b227d467638c87dea33720244418304a32b1194452881ca31b03dc29d517389e214ea8b5c0f50a71453e0998011042d43fe2fe9472a17b1b1436984fea08f229441a491d8cee38ba40dc08f010e14e234fc6e7267116de24e880a8b130caca7c452f8f22051c993859c89e71e3c38d822f0cd913a636586df05690e8627484f30dc10e661d087590731117e13184bd0f721aba013c15901fa15d409b4015802a45fc01380f7233e127ca85919a804f00548bf8495004e466c251849f234e467c39e8539004e466c24f919f2a1218d48d0406f954a18245684027802a45fc2db8045004e467c24c84a7233a469c13092ca804f011400a917f0b6e12540138261012201548b984952a12468402990ff0b6e01bc2e085c90f061ee48c6805500a60e941c383a1145d01be02880532a69009e24a9514802b009c8ce8499233e00548238497233613bc24a8472804f01bc24a8027233e127c330919a804f16dca8491a1092a545c00a9047004e54243d991a080df00548238027007e54248d085b7092a01bc2e295050d3e466c965849f01ea467a037c015208e01bc24a950923421224237919b093e18d48cf406f804e00fca8491a10b6e12542e485c10d3e1224965846f01ea5432032c0ed29ed009e24a91a725ca129c251919f233613bca894015892a14bc00a916b008654248d085b7092a0974032919b08e611bc01384472a660242032c0652a1246843d98497233a42f4a8491a10b6e12542e285c92a7601ba22bc0fd024501bea8491a100de15b42c5952486d7079c105406588ae00548b580b12a1246842db84951e8a3d1c032919b0946125c24f91a7233a467c22f8589025e0dac1ae83690ec606a42bf869b8c5e17022c4c25d005a4bec1b5820a88bf1e9c2c485c480cb00548b585b7092a01948ca836908bd019600a916b0b6e1254032918d06c6117e097802f08dd019622b914f012e01ac14780b31036220c40b8891002a45ac2db806f00e2) (ReplayFast.packedGroup 6 0x3bcb37575982aa048aa81c0d92a0554661219518aa0b12dca8253918be64e42a18c76d28615d1e3c39746ae7f0594b9f550989765422b4dc25b2d355a4e3149692adb3098cb6c5757896e11b2b6bc2572dad535611e94d4aab71b94aad56538d8e594a99cc1672671197e258865e8b130f042c449438e16250aa69c25929a553ae06f94eaa9cf03aca7353fd8ee64ff25dcc6e7177152ae37394aaa90f0feca4349398ee624e2498c14d126124be3b9892e85bb094c16e491f8f0a247aab2c2512ac90b6e07782daaeab12aca82561f81da587aba9c4b52bd946763c3919cae3b12b4a08466189561982974c04325d1519ea3395a086630cc4b8e417fa69624840bf83e2aea35154ad0574f84220e6aa57c30f295d5d3626585fd0bd15d2e3768df4ae931e3c33957478c424672ba2c4bd0b914e5612f9394ae870964103574189761cf413086aeae7f16340a4573d894a03ac3fe573b89721712b9cc4ad092122e62b7847f117216b223fc56f0a1211fab9bc08f01120a94a698029018d5cd63c68670ae67012c0a9880aae6307740fe541d81de035416d941c819b003c066572f84f20ba4a0e572d8b6a165ab95c24f02be202ab94d2ff25f954c69db96f6aa5b54b4a9857278692049ab92c5632601214e42f8852ae471e0c2cf572181e20352b7dc0f52df54afe13092beae3f13bcb63571d865e00cab8dc4472bc55c660788532ae2f1bcc26285f509c15706ae08464a5b350bc96c9715830205fc9a1546f8bee51bab89c4c309c14cde99b872aab070cacac157118c8a190c3ae87550b2a5c3e256848c85e7036c9e042eb85e61b54175570d8e0e0b52b85c63d0e024d52b84c6192e0f18846dd570586661024a36542586665092b81c5490c36179297ac3bb25e950f63bc85a528795c0638a866a91c311f433b88e09b5703f46d54457829a115ab7fc8eb0b615bf69d596c0adf713bc06356b9876a5ae409955ebabd61a52b7cc4dd2def025406c80b4adeb1424b5f56f383ba085ab78c03d093e4deab77c023003605a425c8090addb4edc05a56eb895e0242b44c09d2d115ba601b80e92d43053cb5056e7809e4df2b72c8ab00e55b8e26980b4adbf00bcb6f56e1812e5b0a15ec34907710ace15986cd05795b7e2c5848aadbb025403593ab105a02d422e8122adb704dcafdd2e5090554a63c786aa91cf158422280272bf611a22d7c5af2a52239aae0d5c10b595b660b587b907ad5b5e3328234adab1994b69c4b109195b4627c93bcad9f12c424756cd895a122ab65c16b0f7212f42e256c98962122ab63c447095611b2b62c4b50b815b0e07284db01695b0604b80b4ad7f126423f53c9829e4f2409a56bd84c60242b5dc151049e04cc1db96b9912a20fa6d5c14d2a5636aab5bc0952d6b036406556b3905a5abab58c4af09155abe42681d8ad5b15dc23f56ab84ba4b2a2dbc04f0b6d5aa60f3833c86cb0064010809086af0d941ab8762ad4f1264284851ca10b4eac84256a582ae0d1c96a9533aa66049ab51c4df01695a86025937cad3f1124236569d809e1114a1f52cd897618cc966569b86ae082ab4cc2630d555a5e097835906ce1d8ab4ac4ef08e5029e0aa952e814b029405386e0ad2712e40b285870b815a4601c81d9109a213c416880b000a048ab47c50f01955a3625b846ead170b3c06455b384a256cab44c50b0195203601c880ca77f025426d80b6a77b4ef49df568781fe54962b19524aa7b15d409a40b9817254f4a6a568581fe0d24090429d851a02da149c2930d6e0a72b41c4b10cca5042a7bc55f29ed5a0644a83b0acff21ac10d567d829e04149e48132acf700ac06a5679847a07740ff5523829a548ab3bc0e726f959d629c85332ce71be428042db81560b6c06a530183a24c040915437895650dab38c7b70b7d4afe07b92beacdf0b7c119802901a959b601e84a126f559ae04e80c8acd315d478856678c9a5996482890eacc719246fa52e3a5c60b741ce8234acc3056c1d9565f81524d0ab2ec4631ff1594e36c9652acb70f04aea53a980a60154a7f4efd9fd63a447d48f7f1dfa093c01b80e102b64ea2b2cc0530226595e0bc9342ac7358e47b08fa706963b3ab2ac0db1d6d45ce24a91732c61594e15d9611057159463928f4eac9f3b0c0ac8f52ac9b22cc24056358cfa37fa05dc4db01ca02eab0bc1971e2936be1a38157024136b60a68dab81fa04ca64bc643192e585c2318daf193319dc6d64c978d0a19e46d584631c0d32563218c95193219f464b5631ac623fe424f9010a7d358d49f48f74ac970d2ca6a56498e761a92b23c15d02aa3b7ab22c6d92c821d743af86430c8e1d3c02a92e3046a0ddc9a1837107260462b21c39304695906021803f057558fe9bd879711260ee2b1ec0e12c77025c05956118c8e53f2719c1690b9124763218e33123a38a264fd611193d58e6b1c8ed3068a3b1ab1cc34706923d92b1bcf7d068e3b228b9c63322e558d612482431eb958ce01e803b1ed158c625384a31fdd4e860ee93a0ac5f136c4a55629ac52201ab16c0e101d23a5ab15c80b100e205c842c82d210958a64168126ac4f13d423856259c5a38a433e8e269b671d543ae85951d863d3c7a58f532bde36cc7ab562386c65752b10c04d00923aa2b0fc0a101a9579e39295e6ac3b58747d1823f1f19587612682431eed)))) (q (q (ReplayFast.packedGroup 6 0x17ec30a85e70eae1d84c2f8429039a607c1cd58778a7e525ac3ac95311ae1592c39c18504ee50b2c38c7990aba192ac37c63d0e16131c4835575a5ba118caba586d83924c3403281a2a96318f4a58586b816206a23cac8d70c764b7423189370f2a1592a0cc791283161a641788ceb0cf05eca4857f981ce09349be57f78bee17cc6cc452589fe1494280578d8dae1d8aad2c18d2ff116f60be85fb0c2a179c3b095a530be5e8c0e481c72fee5e1c98681a5034e587c157978d0b7961962ff83fd2f1d0cc61988762b0c74bec09755818a3218da2dec6152f0e17ec0be802d2b0256940e481c701a216f40a48637011a14d2ab3c22b2acd61863248466b0bf00fc02081a48bab17cc2ea45bd8b7a16d40a457a58be65e92aa9c7512aa550b6196942cb0bb129c405571388c65c4ac2dc18d07c161660c6934eb0af2f8c33b8be8b0ab1e043355853809a012416b582788c6609ac28c4c3120d1c4e3898906b09f21a4428584d8f32155caad584b80aa015c3395849842e21a441e57cf8e025f3a429c85303fd611e0478232b08b05b4c07584392a61f1abf2c5412fc960fe3b8983eaf930fd4be45841898a138ac1fc3212af560f610a891aa75b4eb428e583b83c608cac1cc7010cfa1db432b583792126022ac7c7892b1d5f262fd81852f914ece9d981d0addb025c07096eca9a35344099583581fe0482c19c0ff2b7b0554ade5831807200f42b4582f8cfa1db43cd582d8e0a1ca29fac02f00624fd2c15c27904ea00cac14c51b2e25609e2b494c70236609605881a28e47118c31d84c50be21ba448488c1120e4b7439184e0b047134426783310066080c1b758218f4a5a5ac0fc2292f0d607621494c4b0371bc4325581987fa541e062950711e1230e46194c6b02f05f430a85e6b02b4ba41b658138a921d8ac08c70b26a9531e2f894c6b01f185c9554337866e00cac06c78f0ce1602e38297feb013118caad580788de13eac02c22f07355e562799795252525763b7895cb00703a49e4580181d259f2bc0c6152b4a5e040c4472d8d0a1e644a2890911fe556c39684550a3213e2bffc51b0e4d5ff638286850dca118c28d955b2abf557c39357fb8c2a05f4ad257f98c2a5d32bfbc61502fa5fd60e381c9261a5fce03281a4a91b0844a4657f184220e941cd57e38bfe031492197e2afdf1c643c3866cafdb16942b357eb84ce241abf4c10d025d5f9e25a846caf8717c4be1524590165452921c3fd025a5f4a870d24321c24912bf2c4c70bb15f8e37e86d5217a56acb2082050a555f8636586df05755f7e021803f056510ae38e842b0d4d5f7626b872aa92f1dbca4b45258a4a11babedc0c309f54b4e37c92d2a9731dc4a5c57d98ede1694302857aafaf03cc06346f78dee241abeac2030575490e922855f0ac6490a870d0dd0aba4382be9c5ff018a06b29b7c70526dd5f462fd97c8af9f19f439457cd84ee0f82be5c949269a0f8abe4c5e70bd21d8436f83e2af8f171431b57c587ca1b5436f87df0eae17b2be1c5412f855576372955caf8713142ec57c18dca1a14bdf955aaf6f17c4bdb57bfaabe1ca2bdec80f12055eee36286d309f111262248470af7312d423757b78dca1a142a08463098a192cab985d8a84b1c1c3945415835a03cca0a441d883a5092bdac073117a1472bd9c76f0b4a1e72af5c4a72bd55ec60b4812eaf5f1a14bd357ad80ae122401954498b8a570ca2457ab8da617b2bd4d55f297548ae28c84faa137426c288922aaa8308bcaa054c58f1e5312bd3c67d1cd907b638d822b03da55bc3365245a492438c2b09244af4b15042ec57a380a601440e5445188a2154abd0ce531bc6181471b579f9c9a38c43028ddcaf3b05ec1ef579b89f613fc022934aaf3305ec9a7579784ee108c1f25441a7ee1514303944112bd5e5613184b10d5d558e3a69562af27242447f864d05161ca2bc8c22f0f1e13cc1cd8675074a1e6aab3c71b05da559c336578f818a06a2bc6c275045207b2bc5c4f3252612c49c792e10bd55e26376864caf0f1854bc2c5fb2f075e040c485e70bd215442688032af03153c26785e4aeff132c06286fd0a015df63218ae926854b060bd832d285d14ae29592c0aef71b94342890911fe556c26c8726aecb1bec13982b485a708541699764aef309a495957778cf2501abbac5b50a920f22bb9c26f0df61b82bb8d2932d9213cabb7c5fb28e95db63429762aafb1524abe54fd8dfa56aca7e82b8aed71c1c3888e0eaaf355e4394576982fa17b2b33c6e50cee599cbb2576788025d8ca6b95ce92b30fa413482fb254e4acc439c87312b15156a2a87d0aecb19dca0356358d0a58d2bb1c3ab0ee21e6ab48c1552d21519e3739466aea31b9cba8572582aa5c92ae0c4a12b815d8625c9694adbb0554b6e45af82b216bab4ec4972d395ae60a896b8817308f405c569782ce5a5ab22c6c72c894c060aa9300aa6b055ca9a54298ede50a2a0cc7c12831113e02b844eae5712a4b9553c9820a4f22473c49b11cd5d7e3b5959aab9b053c0e85327ab9a3522289c70f0a25178e13193268bbb17742f1575d8966544a43ac70710e94c0e01c9302ab431c0cad0447f893611fab93c1572e4d560e1dd9582ad0b055cb42568981be5a2214ec0e305395a3e06f968eaa7b054ca9e53bf81be4efab25c23d2c955d6e0a7960cacdf) (ReplayFast.packedGroup 6 0x303438887d112c2235c47d893712ba093c35385ef0ace0404a9a46a7a8ae1dac11492ab07f20eec3c98d3f0fea3874a528c0d0e221f444b086a70c0605f4abac1a92c3e0722353c8df0a7e0eec1fc86a7292e1e3cab1813102fa0e640e1844104a259baa52c315088149b63b5926d1fca52943e985fd0de625841a08c70875f16ac1d7879c8307060c26885eca96719e449c54579c3a08a43c58d5ca557387430e817d25554d9631e9810882b14fc46f88fb292e1054bd94e1d9c3a10249b254298cf252ea9b2d3651c394fe6384865ca6cb0ccc973c3f12f394a76c508d5c9c3b08a4c514dbba6a220049b297a49b3b1074ad682328f1706141f885c28843130c95d8954845308a41f8817b0841105609894b28633180c2bc4229882a08a418c878b07f636722bcc76f0b4a14fc46f88fb0af2515c4ae4d9d8c3e05f421581c9038e587c63ad30d03451e2e114831931ae1e2c38c98928f171e2c3f4988d0c3e624c0be97f51b3a10ac36981c9038e17b42f798dd2c3e4c3429e876112aa254c0d189091226235c47d843b073608446dd97b312ba55d4b018e548b3b355c33e869e897f19f4c1793630e510c66114878b06560fe41dd831907350cd62fe977e8633187c0be919d0392511c2204229882a0cd425f87e904520c648ce442daf660d1c7e643198f164fe2114c335097e1fa411483fb1a9215042f9929d0dce1f0c4aa8953129a23fc46f88fb268a16741d2844105ee0c3418c8c75085a62a437f81310e5219f470e97d91b9531d62f985410c0631d294ecdcd1c3e3974263860508fa50a225fc4bf0451238e137830d2a8112fec458621028e106436286d507f661e4c54961f01de0ae219ac78b097e1fa419a8719233a180c97a813111c617ccad486e72539246698985d491c738f47098e390a7e16943b786850af6238c4ae4335845212fc3f487930b7e1e2c195940907fa586c1dd92f507361a9409d844104a64b9c1198031003a080c2498317123214c419a561b86561e2c2158603318a521c6ce44bf8f16051c97a433588e212fa114c78b0fd208a420a83352c3646749fcc6030e324a743738d490a8217cc3e18953129a4d1463ad70927f2174c2d2876f18ea1afc1a0529d9c7a373470f84c72539586e3f498951ab11676bd9982f1c390cd63c58793066a167431081470ec214bcb0d8398af6f17cc3d38e39186a2564643433588321e2c3c9833507260f0c310974731520224c4e4335883262143109747028e0cd4c5480870465511e129966e84536384114538984a60c72114c3bb06560fe43c5841507364bd43f4844104a608a418e80f3288e1b8c9c481b3035217bcad4c6030f161f0c4a9894d268a623aa23c3f907761054195878b07364bd422082530fd208a418e80f301121e4cbdb919d288e06cca1b92e1035256a430057b787f20eec20a832b0f160e6c97a844104a61fa4114831d01e603bc07b8089046600c423798ad085a0724281816d2f6e3672c56c603036662b40d485ef05b352ac3e1422987f20eec20a832b0f160e6cc0a844131ca04ac02087e90f7a527438e822f04520b6430198e30dc21b8cc5687c30be63522c56c95512a6244c46f98acb1cb1d3c974836eb1c70cac3c59409269663146ce58e186560eecc4258d5b1aa31c2a17c185285d36766c58d9f1aea50f46ce58df8f2215240a3861d0b3163762fb93d6866f0cd419b58d7b1ae565ac6dc17d02e9635e0be98d6b1b31b7c26784d12c8200cac6bc6d331996356647851b18e9634e0c68174a97f1e243b141758c3a05d25dbcbb717b61bcca5f58d18bee32fac67c5e5033217b2c62c5f727ae25544a9891311be23ecc5683a52f66631470e58ad873a0e6c098821130ee36ee6dd8e1d315a386ac66c5490c3617b2c65c6df0bd56326021804106e9631e38e95978f12565ab0dd61b0b316316a188e1ab1871c44a2a58c192ae4f5abf5cc8719c64f5cc1f8952a83f2304484863b0dde5faca0f58bf88c6322ac47d88f2e1162f6304937eb177181ca2f58b98a7e1dac0be946b2e9a1d5c30186a71a46258499e58a1a64e6282c5bc7110fa162d62149790b167253494d95ceb14f1c44c5358b18d0a556c2ae8798aaaf555c4a658ad8eda1c2cc5658af8a6e4ccac56c6790cad50e633c9431287224e2c55c5f30f8562a60e581c701520352c53c70f183d629626392baa6d71c5c9b558a39a923574c5086091a45571e0bd95c6b1433524a5a8d5c816f025406c80b6aee71c5cbb9589f896a1722c4ec5c90a9716642cb854b0919626eb0f81c4b1332d1c58a8ab10ed65162c4bc1852921625669f8d23287a355ac49c61f08596246abd8952af8b187c213818d2f89623e29f876f0d4d4d863c4862126c15c263018e1327f25c22353c8fb11be1694353588d8c3e60ae0be974caaa3132c2fe946b2702153c2a8982b0dc11a9ebd983a52aa215ea0bfc3fd065a09cc96c8919040605fa216c42d0d4d366e3e194630de6366ac45c42d0c421a9ac3acd111aaa622c2319874b117518c6aa588983861f740e254d181fa0534a685887af5a510ac42c42d2655620ebf08500aad71dc4ab543bf865604b41df8370b1031c6433544198f121c7420c587f8c06467220cc621083161f62139866b0f7109c95b5879885a051c31081caaf6f35246ac97b71aa95fb629f97ecb03f)) (q (ReplayFast.packedGroup 6 0xfa4c1f48d9987630b446c8c189b3732146458c7111b3169446c455b880262da210c37d07e21e4c3fa92e70ab62d1c5a48e411cb6513c94b81850c761bb42f78da325724db46cd8bdb1ba21084621455b86fa0cb43b08771045238ec71c8c870ab618ec1d586f90df636449de8bcd07d25faa71dc3f1030a51c493283e126da17bc36f98a70bda180c3e7895f1002366a2adc37d065a0c7c3b88e39190e18ec1d58fe50dda38ec33c9431128a24fc4848801126a192c2ad87c29fcb38e431d837d065a321c3ac83f12b5a08a438a95af1fca36449de97eb07d22f3418d9764a4cb0614c6583e09fcb1d6438a984b06761d843af87c128e22c54490936b0dc2510c13e97ac9e571524a51457b8f2616fc6428c8d191615ec2d286792ada49ba70ec5410a7e384a35fc7930b7e18ec7f285a51c3515ee3c985bf190a31c464585a508c649922bcc13d3151155628d8d22882b0fe41b841d592a6253449b93452941074e0e9806703a90df620a87e9082a15546a4822919661dc41be86be8aab08a46598579318e565c79587e9181a1c642f78d591aae1b9c33e87c32b26501a20acd5d0aaa15ec94e8d3f045232cc2008c0d0f261fd45328a6902fa387420a53218bee49b69eb9311267915ee6ae857b3145395e1bd879a8af708a4659855508023034936857a8b3b09d4ab3457b8c3a15245328a6902fa1a9c0c181c70bda34440a18d230dbe1b4c26786f327ae00cc4aa890911fe15ec17682f7062a4dbc6ac457b8456355ca098d548aab15542ce857b0af31fa46ac85793129186ea32893e8af71e4c2ce85bf1a7e08a46598d5d1a46169429f87710c164cf44b088df11f64c84a2b857a8b3b15542a4859d1cae1fa4acb861b1e56356437f87191a461a9c2f786e71aae34443e1867d0a36564272bc22919661dc43c987f51aba395c6ab935912be2004c6e93331a21395e72b8d231a221c3c2fb955727ad16762aa8bab0b3a52c2aa8c3e928a952c66ae8bab0dea15541148cb30ee2348c38787d112be200493687c28b3b1fa4c6395971e56356460686ff0e3217bc17d859ca8e71c0ca334e578bfa395a999c5fd31b5395ea4383fb0e2a0314bbf9473124e5d5439c95650cdd33be36997688af3187c8ce43198fd233c43738e570f8625544a9891311f60c64677876d0af10c6611483189caf08a4c4698d08633467438c87870c360c6466c4579845219f4380895d0caa1e6466c84750b42186cac74555b14655443f4837d0af2155235fc5411ab217cc37387c312a6253449b94b1268a1afc6ab987f0ba515e63b885f30a82395c37387c312a6253449b94b1268a18ec2bc8e549caf150472b8953129a52c49a285791cb9395ea318e568aab0df43b88e3d0dce15543e1895512a6242447d9333126e38e43a5c68530991556999874b1c721554aacc55b0d0a5564aad474b8dce1d2c49a8909127e38e43429870a66718ec71c437d9a9235642f986e70f86254c47d837d2f6660bc69f97471aad0df66a485f31ab21b9c3e1894d268a2554489874906fa60e46ab919d0c064ccc6915551845232caa52d459199115e62a0919d0e321e1c301857926665c1aa2bc37f2f651bde26186f6a64314fc2d28fe5126d4aae0c6861d269a5632936c5ef31b51ac649a893712be254c358523fa54e55ac4a652318c3e568a90dc76b26e146fe38193f6a3430bec39448d191a2224a8b1c41326554576342863b0ed6258c4b0890911f6613449b50ed85f61c1c34297a90e51405619583bb07353caeacb86d32e0509e613c82f49c3b1c5c3df86f92aa11c4e26387129b970c5417548a187e24a8239ad3af02711cbe0ec801710a108a620982288d4f17f4acf42299c3a1e2c114427f8c061c44baf42298f264aac2df94571c3a1cd469f822904fe17f420acd1131ba253494d933d1a4509fe0be85a50a7e1dac80a9163237e09fcc6e895311ae0d04981856684ff629c397878f082908a670e94570ed61e4c95585bf0d4e09fc69f853f0e6a16940be85cb06f20afc11485fd0806319468888a131ba21144a981731e560d02114c2291c3a515c3b58793255616fc69f853f0e6a16940be901522c646fcbc587f50e5e0c54c6e923112a6039c46b83413066159a6bac761066e133c2f647358bde17dc69f817d0e5e1e3cbc598a7082b34443b5974d28d6180c3b0841526411cbe688974d28d6180c3b08757082a258499e93831b9509fe3c992ab0b7e515c70e82291a7e14fc2d2827f07f20eec22087f50e5e1cd418d8d750bfa61d26bac17d0b4a1efc80b81a9014a62e4beb427f8f2608a41958e1d0f7e17bc1fc83bb02fa4e040d4844101e61fd4397873506360c5405280c728d64b4c3a8827f03ca0dba353c793255616fca2b876b1c3a1a9c6ba8d3f0a7e16947f2926d0c0605f48ae91a1038e4c3487693030682254c4b086b18d621f0a6bad2ab28ae38742fb8d3f1aea52943c98229255616fc70e94570ed634fc2d287f51fce14fc3df87d3247e25840be921b11be1cbc39a941d292e04c40e154a58f2608a495585bf1c3a515c2fb8d3f0b4a1fd418a921b247e35d6301860b02fa5d346ba523f9c3a515c3b592ab1a7e169429f87930b7e0de43e9896102fa237c8ae91a1292e039cb3e46a784524aac3c985bf28ae1dac1bc833f07f20eec69f853f0b4a3f9491f87f5294a) (q (ReplayFast.packedGroup 6 0x223644688c89aaf093c9be4d4d89765af26a0c70f2881345668a8d569a6b093c0ad937c9a2b34543f58d669a4f18144024d159ac635043ba8d351a2a62ec6a64d159a6a5fec68a98dd129a4a6c6b18d41267a349a1e1c13b07860e726b2c6152775358e6ab97f51ace358c6b28d2730a235343048d350a826044a344d639aae1fb46b158618ed61f3ac28c9191aad613630e86a6b07f0c8449a58178faa4e444af4d639ac61b9cc0b98111a69605ebfa8d67302e24646a65817a552349ac08c5f70be63454abe8d4cafeb1fac6ab461b8dce17cc30d895c8eff1dfc3ef53a1847a4e828a7c83b10ce453abf6c09501915fae0e893af1b59237625a804500a203bc9ca47b18f6216043b148c3a86219e446e412582b203fc09248b9a5ba118c4614849893622e200bc017109205ba490c6f92f2e1d7c490936aafb3524c1f481f906830d044a957b790066302bd4d78927a2518abced3c32c795e3e07e880caf17131448354298de250a2bbfc75f31c94dae3e0936aa463109c918576d89466182969c7bf25a55da62fd9816a92f1dd4a4b495b8f7e256a471c41111c54fe63b993f8a5cf103497354bb8de252eab4dc1e72d3554fe026953eae8f62a407781ca9b2b17cc2fb8d94ae1337643028e2aae0f12e429957038f0e6202aacc08d2ab159be3f581d4ac371d44a35c17d28d551de0449476aab3021429a54efaab253ba423c09d108d580e20d97468fff227c3ff55af8e0a3722a77c63b29de562aad4c17d0389533e07e94cea6df1ba49b7559f9e565eb2ac7c7030e4d563638786f6ab03039c9d1830aaaef078caf855758de66142ab6c84f03a5559e3f981d48ba3258c4b089070ba224daaabc6d30a0121864698860a943528430498aea963014c02881c4a95720fc09a430f84de1c5c18782eca94b105c1764125a8f20492a51c67d1285528638786090fad525e387860b0fad521620b81c6a8cb1e3438d866ca8af021c04283d6853f0a7c15386e0a80f0d8c0d653638e521c9cb9e8798a6c30434bd84dc58e1e371294ec1c5038e105cb0f526f887e0ad2932c60b1a4148fe37387c312a623ec3cd93630d3d3f960bc80d303913cae0bb8143038d39563428d609c7762c46a54e23817e05e40d44e1b8f321c9c2d09580999302fc26684fe997f353ca2c8d28897f1c0425f4579810a15e25dcc67d125d2ede0be81a6945f05840a449198bf6636a13fc46126f908a62fd817d0c2a55d20eac22904fe075448c840f1965246613f822903aa246467a876b19660f9c1ff840b07de2fec5cc87110dea515248cc1d5083609fc1148cf50ed62464114827f19ea1dac0ea8a2f145a0ffc5db840b17f61c443e8895f1002637494b8cbe976f08a413f8cb28e9723ec31d874a885b1504216474b8e9624da14bc26905f60a5a4adc6431e551ae638d95768d674c44a31427f83aa103413f442180461082358c84b03a509fe0ea841b04fd10b62f9842c8ab704bc045820a885b1ac435986b92aae1f0a13fc27f31450dfe37387c31ba225544a9890911f61d2a1bec7032ea10d363429792868322241a6427f83aa106c20b827e863317f4bc7427f8ee2357413f8d1131ba253494d855b181909fe0ea83ff1aba05f4265946b2e9a4cfc29e860312b6258447d88df0ee234fcbd994971aaa0dfca5b41d5845207545db8c530632338c2f9854104fe0df43c983f1177216fc66c85a50ede33244a988d711f60d0421697ec9993526c95b8b98977317cc66487e9098e33c437387c3129a4d14bd2816d12930f8436a9360863309fc11481d5063109fe11481d519ea1dac13f8919a94a338a13fc22903aa0df4c4b8c53145e28b41f88185252e4ae49b683e1197e2e645fd89490de60fa413f41d586fa0fc41be92b703a91cb637387c2884301dc09742d98c061f7a0eac37d1c360f8436a842107be1d643ef8603063e395416c93bd1c761dc45dc87c30e5a15040ea472d86fa108472a82d9277a38ec5dc87c3129a4d144a988fb1c360f8436a83df0eb21f7c7118c8707564d84bd99708884b07e4b3342d9884a395471d8e2306fa10843b88e1b07c20f7c36686d50dbe0c7c3ac872d0fbe180c2a0891903aa0b6248cc5f32f6e38f2212ce551c76388c1be8421084a4db4301816d12323f9416c8953129a23ec9a285d5190e5db471c4fe58ee217cc3d38c871c720eac0fc955c9cab0df4210818507c20f7c36a87590c3e1f7a71dc7e90841388e1be987d0841387612f92ec8e5b38f461a8707179a38e4a5582fb0d0a5f0434f855d0bde1cb248cce3d0be6246416c4e1b82f60df22bdc08506391086210857b0be615043b8837d30ce324c1908e5b1ba318eca4294629b37637498997c28af710842e598991b361dc41be822907e256b42a0945f0be6181c973831f0eb20cec0bd83e10daa09f42bd863b0c7a386cc438e548af71ac449b840112a615ea6cdd37706f930ee381870f1b992edec33837c91b3014c02881c28d7f011401f85008af7518c61d442188420df42bd8e391c26387431d9867190e0eacab5893d2f6515ee1be83f1312e061495c83e107be4db436a86df0eb21d842f6947124ca180c2f7857b1cb6324c5ed8bb71c4515ee3b888d90af60eac35f8c3b185a2e045dbc63b0a7e48fa2bdc57b08022fca46cc7711b360eac46c86bf8802156c35f8bb712c2) (ReplayFast.packedGroup 6 0x1f52204c19709f104fe6bc813f0eca10243f98e6688131d946ef8dcf0eca330c6ef8da10e1e43646798d5b0eca37ec16c86ed29161e2c204945d188238fc13385d4a1b31ddc3eb84011882522c6ad4da18eca36846ef87510c0618243538e3e9b431d946ef92f51c7e1d946ef813f21b21bec16c8dfb1b4217dc1fc8dcf098a1c3cc5e941f11ed4bd686c87651bbe1d4ca178d5aa1b31d946ef8dfb1b4263746ef876517b237ec16c8da108c617dc376863b12aa2424a548dcf1c9f230426194412b19383636094409987257c40082d90eca518c2f78ddf168a2d0c6618e3f289e356a6efc7f3027d35e63f4813e998717cc6fd4b2b8a82118c2f88568881f18249b3422790ba224a09fc765044e04fc6f887512ed237ea113c13f0eca2cac11387650796373a113c2270c061d943a8840f0bca330c2fd8e6299871d4416c8d5f0d4e1d943a88cc2881f1d943a884cb081e330ebb48da0881f0b643b287511abe5da473142279c1a377c16c87650ea2089cc6e94631b4217bc95681851ab5089e2078d790e061d944a6929b0f9e1ddc3ba8cc3044e3382661c40f1af21c0c4a6929b0f9e1ddc70687651bbe0b647278cc31abe373a661c7650ea62c6c6614e4f8ea26132706cddf027e1d9471f4ddf8eca0f2c09f8b2a9b3b1d4c58d4d5f8dca17dc2318d5f31b935e66bc8765027e0f2c7274d798eca398a09fc40f05b21d94376813f1c1a17cc9548dde827f103c3b2813f1af218246e74d799af21d9409f8dfa9af3103c3b287032722257c3ea83ff05b21bb42f985d702da39343a990d91a5521863ba98ba844f1d94ae38d44827f1d943a9813f25ce34e209fc5f305b21bb42078765067e1d34ac28ddf158a2b0c695870329160fb4a318c23129a4a6c9fb935d1b7e21846668d7908123674b8294bd07764bd480a85c3044e17fc36686df302a04fc295818f09fd518638187d4a67709a417d970c9c9b15042f995989b7719dc93c4d5fa67660a2430c95311ae255446089090be6150437684630e4652a496e94c70ad215940ef86890d0e0a240ac81fb10c216c2677c5f725ba4f443e44c458eca10a4bca94f48bab18ec2f9871312aa518a207c765081e17543f58dfb0eca1fac71f8e630fd6106c3b28dcf0be60b64a3189550dda18ec3b284c70e0a241c133945d1ab52f862a098268bab1d949258d6c881f1d9420783cb1ccd103e3a8874d0836187c67787de85b31d9472682d91ce21fac72c42d99c9a1d942078e450eca393416c8cfb0f16357a207ce4d0eca0b6467d83bb1c061d4c2ea8775081d1756a2f8607081f104c9958e2885b31d947268d5f1c9a1d9416c8e450baa103c73845d59c9a1d94a458c4505b23914701875126ba257c40098dd28e236a216cce4d0eca522c62283ed1c061d4c3a685f3081a5184a2e83df17c21b540b6949b1b7625344af934526ba175416c8e709c9b39343a992e71a6553be4a988fb12aa244c3b687530e9a195cbf8879a9c9b39340ea536b87da4daa726d4ef2b621d4c3a892e71c9956c63b5875328b24b9c69255af88264bd20bfc6fd02fd564e0b68d9aab0f0eec20894f4a9df59bc6b0840d29dd4c4e98998dca9eb1d4c3a69804a9df619c6b0417fafc605fa9d2c04f009a4fe26cec3ed0e9a0eec20490151b3a094c220536b881a561a925c75325cd4706adb83b0881f103cc4b50d987da0f7a869c6f926d541ce2fc92ac9c9b5da46a54d978eda50ec49c4d418b0e16fa61bc76d0dce19f4a1a4bd18dce60e4ac987c296370eec8b149478e1e18243e7489b898e350222fc96312c2242447d93ba879b1b943428e4c844308841e5c7512ed10d9e3b58947243508862f985f70e4217bc3a6845f0cea2f4433e86851b262c6458d8e4307960d9c095812d28d208840c794911a950f2e1fc874d035a5f4c06183cb28d20db4c0a825911350f2e3a9874d07760f2c1e693a51a964a84a2e95ad0d9a1b5436f92db28852f462f9876516571d4c9738d50913719b438d831c8443226cbaa84fb044214ac36282530cd9226e33595b10a5642f2110c50109f61b4c9a5852b044219b222fc6e70be617dc3f587650e4217bc44d8b2b1c8a394c5968d9716520fe43818bd10e5224b449588b11002192cbc487c508aa1574230856303de117c21f836d025a30dc27d86352e8214ac9259073238208ec070829102b6252a61bc18f2922354222fd46906ce436422f90d297a30fe43b2875305ee51a41b397d317a20bec61c92a11aa1226e37385f30bee1fac2f7833f1c321dac38183f929ea251449f893d121223fc400929b0e521c9c3e287cf05ee146461b86030c6e1684ad7978929de09140f081fb07d6217444d55af9b2660645e754f59c321c0c3b585f30ea61e6c3cc83a50aba51a417b97c125ce352a726c7292f8224b42ae88fb2b1530de373875305f60d346a592a1186d38662f995af2fee17cc72386e70bde38644a2893f11fe200439487270f8a0bdc28c979330322f4a70cce470bde1d344ae8e191c9a1e6c3cc83a50aba51a417b97c09c9b2cc459787210eda1dc47268ceb202a0eec97a822d044e08bca34813f028a0bdc295934b2f8253d422a97db06395d3e7008e0d0cf2381ab0ad6352c295af6ba79838a8d30fe42205441851213929ddc76b3161359e4a895732951358e257848e91935084125824d0f35))))) (q (q (q (ReplayFast.packedGroup 6 0x346c53e8d651a5a354c38284c72fca4d8c483809f0fed04266ca82d9027e1acc22486ed0512041c19f8751148e33146b28ceb199e1e642d588ff0e0a5f949b1810906510a0e4a6934512aa23fc3a28771198a35946678ceb0e0a131c2f98729120e1764141816d30ca2e7a224c2d90dda11241448107027e367471a845f12aa254c48488ff11f6556c3ca855d0f4230cc2148c451c621c04a7747a18dda1c1c497872917960bdc20983bb25691e560838e35051204fc3d08799074a1db47188c4518661c1c39482f705f6104c95a8bca88bf0b6409f86b3020e1d4449d813f08be0752224c75105b204fc08384490512257449f880112761d4c1bd81d50def35949738d5288bf1d446b28289020e04fc16c946308263862224c28905b24b7448588db08c604fc2d2946e851304fc16c8685020e175419f845f1b62383c1448e511bc211240ea468d8fe637f2144c5f50dda1a34345863b0a82118cc6e8d9b12aa254c4a689091182235c9a294a90f2a5c5ca638b2b0aca60c44a8810901ca025c0ac8bf9024220c440c8ac90166143414486f697f3118c2a085f10dda63746cd895512a6242446088d70f2a5c5ca638b2b0aca04240728159283517563f985d48e9b1b7c27c445f88be1756083813f0ad707546fe445f8fe6117a2a1c267269d117e09f82d90d0a041c5ba8b7908be2fb41fb817f1ad5117e083813f05b21a1422f8c4d04d2041c09f82d90d0a383c22f8c4d2c36394437685d51bc1117ea458d6a889317dc26182d908c6134c376813f067e518cbfe845f12aa254c48488c111ae4b74a54941309ca5c4c33a81ef01ca11243a685a10c6215942b5916f0a8656f23a6c1070e9a184c16c97130a3217ec31b474d8fe638d2224c1070ea25d54224847108e650343a691c11c6a5c04718493b86f6518c6e28d98925f1a1438382fb0d3d2346a09966511a10f2ec6f9315095e24ea136c8c112121bb431d8463098655d496e94a909ca077c706868d013207ec42d826c820f04fc3a883cb1836041a110c2211981234633c892e88bf1694110437b8be6518a110c46331ba5134a3741078796041c09f876b05b20cfc92582210a8218242f981d51ba2518c4aa8953129a242447f88fb25360dec3f98d288443492c22f83cb027e0b643a98c0b11a23454ac38bf9044222c447d8cb7198e559c6a74cc7a8c6253494d876b0d0a573c72b837e996f4eeca6b81d48443492c22f8c0b082e04fc16c822107952346925845f1816105c09f82d907962344110c95328c60754110931091a30b6409f86792496117c60586ed07961dac458932511f632dca59943130e22fe41c0935a86f71bb43b587030d0a1accaad87290e4e562cae797890f36118412280eb0b560dec28e88d1076132de214813f0ed623ec86c94411a291acec0493d131b9117e38883cb027e0b649258ddf196e0ffc209845f0ed617cc35987d0996f377c9258711079604fc16c8cb7077651a43f982f7198e353c34282210d3d331e0838607198d32de6ef924b079604fc16c845f0fe632da22fccb126ba257c400946308be4c426efcd950795331e38883cb027e1dac16c8753196e2c6c6a185f30d0a1a7c91f82fb07ee2e9a65bc711079604fc3b582d9196e1a1466382fb0442377c1fb923e9bbf2e346e1c40128e532de65b85f30d664d72663c7110ed61a141e6869e8797331c9bc8d310796370a663ccc71b87041c3a992e71bbd331e6e18753198e4dac6034cc7820e180c16c87530ea238549ae8cc69c2b257c40094630bde179c0c6942e9b87370c083948b1bbf34bc3048d1c9b87522c1e58d3099cf1a14bff410799ce041c09f82d90dda1d4c1fc92e70fe634dc90d87030d0a377c4b1975f2f262e92673c1070ea64b9c6984cc7a6d632b260ec29b01c60a523b2c68d048e5e22083c13f03aa04fc3b581070f9e1c3c8ae945f0eca1d446b28cc70eca04fc3b581070f9e1c44387945f05b24d9c3a88d65183a561c6e14107a2ba04fc3b582d90dda18ec19f896312c2257c48488df11f62004a3198710d1a3854673853f30ee4e4c49b810702664fdeb40883e99cf1d9409f82d912be20040ea946327ee45743b5945f0ea235946734e158ea21d9409f82d912be20040ea8d6528c64fdc4b088fb22ba1daca2f97b319cf1d4c3f98ce7163638528aec13f05b253d490d87030d0a45749fb946706f60d9aa7ac7510eca36546b2813f0ed6517c3a994d7a5ce4c42a20c753316914de29b89469b8b05f46e2542faed234c26e2c5ef0bce18540ea4c1baed207523b2c7650fe604fc3b582d91b2a50bc9de9463129a4a6c3e7870f0e22306ca458dc4a85f36543a9936b1a61371609f876b0f9e1c3c68e4d9583aa04fa3b2c7cd0eca1fd41e58d95027e0b64381921b12c6257c400875328c64fdcbbd92e71a1536566ca8d831bde4d4c6db4d95827e0b643b5945f1b2a518c4a6929b1b8a1f3aa0fc6f125754fde22f921aa6cf1bb43b586792706258c4b0895f121223ec400987128c54c463f98d4e97f332c4a458bf8a5eb17ec0c298cb285947063a8874d2ac1436647d9325027e0b643a9874d29665fc4a184dfb82b647026efc6ed24361c0c342896312be242447f88012ab65e24393872928c6115426c81ef0a320bdc2f78d0b09d21bf427c4da18ed6486ca6b958a9af3105c2204cc3a622) (ReplayFast.packedGroup 6 0x3a4c79280e102aa5e722d3c00b2eb1050636c8141297a35aa189d555017a4d0a0a0c64302821a943f88e64828339bc3218e7302820f141dd8beb2baa329433c8f7503f20fec5f641418b4e0c4c04784af096a39bc5bc8b750c8639cc3aa86cf0db21d7c20991632bbe0e6c71a814126ae4d0c06982f1061a3784974847d0cb33dac80286491fd9169e7378b7316ee190c73987550ebe1d3c3dd8beb0cf23eec7ac901b087a056c7d1824b22c638d42d39676880b044cb2f431396f22dd43aa86cf0db21d7c202865926ae10441ce816501220c4c06882f08cb31d543af8431073510161f38413047616847378b7316ee190c73983790eaa1d7c1cd8211044609441298c4d0e1a37a437693ff12aa242443c89130cb219ec20282d1111f57b459f44059cde3ccc32495ed1e910b460ad9309076e036c073888f05a2218c20246599f763d647d1864b0cb2056c07393b49bd31db433c943b0cad377ea3b8dd1897214e22b5c56b0671373e25d8c1a9b8b03846dbc155039d367625c93969b2b1b9c9544d77a7064d1c9fc4d7583aa0ce2681c031045a1232529c1d515a9293630b98a8803305ec00c441f9b362a0200cc41f0666051cbcb807d003203540e1489b8a8a53c2351c6f30cfa56449eb46a18d421a8c04847e394d216845268a530fc616d4abe8a7714b2298468185f328b229fc38c87e71a2a30dc53947e380ee01ec52e889b14c21f8c2e24d5ba51242b428592828fc729a43f18a5910c229fa526cd5b14fe294c526935314c2226e44d8d6980a2014cad44d5b8fd629a26a1c07700f61702289c4c30a25340e3b5876d14fe1c6468a4cdf8e1e618244dca6911361854530489b913617cc52c478780ee01ec2e247198e321e1cc25489b94a6186430b861514fe297444d8a60985f010cb554c21895e5b7cae44b3d80a6015c2cf494f9a86356c301894f081a340a4a7cd43031a180c61081cd2b46253c59e4c219a8606343018d752fa2350c6ba8423083e0ffc1f38d69129a4a6c6bb98d31842337c9ae8c2e98431dd430598b7184135de6a185fb1ae935a66bb860b1ad236526bbd5a51aee63746db4d95ab4a363cc6e8de89aeb108c20f818d0c0636544af8801167a2d04be583e71ae9365661f935d19e135d66e6860b1c3e35a6c6985ef0f8d032e9f380ca9a8735646ad8d6b1a52182c48c8d429ab7106c6ad4d6582fa4cfa6adc60305b21fac6ac42d9831a5f143ac876105b1340e6b58b7916ea568a679c3870435328e02b96ea8d7f1b7c36686be9897515c22046bd87e24a5a16bd8cd0da6565a066c073101622ac41180cd09010b4616b86bd05a12fae19c8d6926f24ddc5f587eb1ced2fae6258d030eee1c44200817b081a4ae4c338beb19461bd4aa84ceb8bea4f5a673c3e92b350f0e3ab876108260f0a663c5ff06710f2e1e5895b267e13446ba4939a6b24d1c49c4cc5895a123a3bdc7790ef50cc608387bf0dae134419845ed8f7e5e342f64cc18ee61f5a65bc22d2e91324617d936e988b02fc28048f98c761bb447c93fe988303d49664c1b8c861aaa5fcc6f30bea61025ecd8dd27a252a25a2c7210fe92c6e37387c4959319cc336844d2d910ce619c8d5a8e8f09741044339881a05ec1f883df065a1d1a13dc33904f60f9249dc333020e0eec1f6836e8e8f3964ad68747118a2f64648820d07d207e48ec492383f23d9a3bdc70b263d1d1e3a38c9107fe619a3a3c8c517b21bd41ff8b4516864b9c18f833319e6248c73392310fd238fc7318dcf098e1c143bd89550e8e099c483863b1cb11dee46292a717b11d1e5a28b43246238fc26388c517b21bd44aa8953129a1d1c3bd93451cbe467430185db02da4d02491d2e71b9e0ccc6798777118a2f641f486f5168a2d0c38789230e1e0ccc6798777118a2f641f486f51c7e1824acd4923831a4d34301959a8e8f1514710874708323104c528dce918b103495b482f814600ca40cc6ed26b51fee3df98128f434fe446285168f2b041c021804106e51bde1958b1a827f1c1c37387c312aa21e417d891b291a1a7a084c82f0ff601740904107821204fc08381d48d1b0914181887f10b6202c00381fa8d1701349d045d588c21a2c32542d9af561f7a144c6fd310505fea3181ef12aa2424bc44109820e042469841078fd6041a084d87d020f041c0848dfd0212041c14485d51b0e2be41fe8af702fe34ea144c10702122f1c083810905121a347074289820e042414482690f290a2616c81070512042439085d51b0e1bb431d87511a7651c4a458df318565dac37b892b1246131c6dc47959856522c69d46f7aed646822eac5d5020e042437b8dfc8ecb0a3418146f7820e042409f8e0f05b21bb43a88db90e0a339c495880127ae17d46f992f51a75117e38a9442889318eca0f43298df652ba141c28309f10c9e37c8529099617e427c4283834213f2084c13f021207520f0c95331b904263f981070ea604249738d6a8213041c09f82d90ea61d443598d95021224fc40081e08213365416c813f0d66041c3a987510212254c0f0c93b06f61bda084cd9505b204fc35984490dda0a2408387511162042449d837b28c63594c38877119d5042616c82890dda22c4326813f2ab6116c01e8d950d661124083863b0ea61d444aa894d11fe4d1414187990e961e6cc3885ab03c21d94084832725ce)) (q (ReplayFast.packedGroup 6 0x311c0fc8b849433190c323825704690bbe4918a1905de3efc71a8fa717d21d7c3a78c9b1df638c43ca8371021606ec9a18f431d62024c0ad80db258b4ecc0644e31a8e2105c5fa4dd98ebe191c3a7879506de0dc4a698e30993751c471a8fa702821d7c32186470e9e012c1c381511efa08d411c82e7258a4b1c11d82571d623e4c1b78fdb01ba284c64d8dd90cf65082a38c1410c86191ca388f7d082e08e2a38ce351f4e0ea41c38efb036206ec7908f431d62036c774d3b32cd52fa6029805517d10bbe177892302821b64363864326163ba418682b5258e39b2774c6d90ebe3ba460a530b8db21d7c98f92a11dd34c2c1f142ef924638d43af874f06de0bbc189c74f1c6a1d7c1b7831326c638d43af87951c1635e460a4e779de23c443298f009cdb1b3c36c94a486271d3c71a875f06de07bc36c86c713d20c4c15c4b719e323ba41c38f1c86271d7c3ca874f062527a632182f7061a0c6c6238c4d28e21bb473b8b7085df050432192c70d9e1b64323807900a227a4104830d05dd3286af08f3496e35efcbc44a198c86248c62486430ebe4a8468a49bb83f23d822e7c5cf11f1248e321864702820afc11c8923042a3dfc21b843113763584a5981ef2cce35ac3f98d5c93773df47bb86d90ebe0f8c50c8b711d0e0a3c4dd4b719efa38d47bc875f0c8e1d3c5b8818f06e208345c5828b1eb928663af86d907c638d47bc86c70502590415c8b710ebe1b641f18e350e9e28640c7947c96e3063cb1b49238c862dc45b68d1529ae248a5f4cefb070e3df2491c6431cda1b643af864728ba51b46508be9041a248aa71c6d90ebe10dc21e83dca9af10c470554b39c6a1b643af86c70e9e3df415a836f263d52beadb83b89c6b38d43af843b0db210d41ee86431ac2345433c86771ada1fbc6b5548d9a2a085460a4e358ebe10ec36c843507ba1b3c21f8141283e0bb471a8f8d1f463fac1628c14a8e3190c6248c4d0cee311aa37c6cf0db210e421782eca88351047fd5457a8763d2aa26d44d0952129c804544da9c6406aa21c6452bc5510680886531f0950ee79a86531eb150ce25184a91fe150be7b496791f01507e32186472b695036321864509194fae7f686491ed54f9e7498e990ac239f29ddd7152f2d4ed65248b71042a27a29d4d5ef1d854e864868f589cc7398c7ce4e358f6a38d2705c6d90ebe382a9cbc643097650ca71ac6431c6a1a929c9c4bd26d7098460d53638c8e38ba9adcf6d1d0a136c7b4534d9d2613747f753419e720a2c7a1532590024ffa98fcbb307d231aa96cc6cf0d8e1ed43a04a198d9e1b5c3af86c718d6286496c8b8aa6233a3c7e184db1f95385632295ed08e217fc70a4cef8dda33ba985c9e513d25c5297ace831e720a3479949bb937626dcb8a52cd84120d7c15c52b5858e3cd294bc2570465492e7998f3d068a3d0a91fc4bd183548c61299356a3b33e3c7b0828d1d154706123824b1ebd46867b38fa906923b528b7c4130881458e3aa874f0e721eea71fc24b01ce0c2a0a0c1410fde38fa739cf790ca63eba111c22304c939c6277846c9cdf190c322858b091d38fe0a08e358fe615aa715c3e927d5382eb8a83e296df1d543af86430c8e0e7416e94fe921b57fc79941458ebe1e5436c86c70c8e1d3c1fc836f2aaa1d1c9a180bd057105060a086d90d8e190c3738145074a0f141dd95d50d4a38d44868b6f297a3f6c1f48d151ada2ecc380876d056a0bdcabc4b6f88760512486ce350c861a94aea83a50dce1b643638c9b1942329c380982f087610fc4a28fdb056a0d345c5414582820de49d4890d082a382c73881451f763b945b795db1eea091ca9a80fb01fe4d0c0bc8f3096df1b6432386452c22082c1068fa3011e0fec7ed88f12d4a0d1c2368c732cba326a0a2c141121a10547058e7127521d5436c875f0d8e191c3228e351cde1fc46ec8b6f2c22082c1068377011e022c1fd82b9073e02f401981450b8137663218e2a96df050471a890d06f258e41f3843d07f62c6c80c8e3f12aa244c6ec8e350f26190c33b86870d1207e45b58b6f1ec23d7c0ad80e7261139c63218043142a2d6caee8b6c9c230d24a9a4e0b8c861a943f8890d082a57cc33a8141192658e41f383fb163625544848bdb2976396a20ac75f0e9e1052486c90d1c161fc472d4e0b921a05043218e6d0db238d47388e7307ce52f46b04dfb8076091c9be4c458dae1b1c622490d921a1d543af930d08260e72486c0412752050437383790dae1d7c36386430c8a1d3c19f83f92aaa0dbc9a181ef22c61a9471a87f52f123eec48188b11eb22434496895328c617bc7288dfb2fee02fc2924dfb9c22382c38098390e5209046fd51638db20fe4a5e915d8fe23572728c6470c8a394286cc3491ee139de3838701189138ae64d8677194137663218e6d0ebe458c9ef8e2b04221dec6ec4e7587ee08226fdc0e71bf539ce32187930d4a1d543af8b1b1fb6255421889132d7939be0a0874f0cea4c2c71a4e679ff63fb426d8e949cc73b2c2b08f969cbf022404386a89cb3190c32296d29c6b190c71a4e57a02240942878ebe9ca306249c04e3f8c86615a71ace350d0a19dc73a4e358c865e9c7384e318216505a151c647054638be12c82089c4338bc8104e1f9eb2594479c4e199ee619247f94e158dae1b1c32284b316e713fc2384b3f9e92) (q (ReplayFast.packedGroup 6 0x5a3cb5a8fef0a225c3c7f648c9806e23247d681912c463f0c7b482910165232641d87550ebe1d6c321874f04820e1c10d880b027212542b6847b111f113c7f6476581f63c9407f81051dae3bfc020867b80a6505a10bc241070e085a32dceb301b25fb441388830c86191c11a92c7273208ec203cf690eca3e5a1eec6cf0db20f7417a939905e10f767598fdd075203ec321864704723e041ee8eff020a0e2479289c1137e595a1eeceb31fba025406c83dd103e212c07d80b100a6101c792941701fe010476b440780a63d2420380411b8a3b5a203c0fb2cad0ea63218647057e0b3c1d443dd8c86191c064968b057e0ea611c8f8086274e8c18142ef9f763dd41a28fda85a3036c0738eaa85870f14a0f42158cf219dc5f541458ebe1ddc0a282151142190c68a8c670e121f44992895e842b190c3238379046a4e64a0f92e900aa105c11d8081011e0de436786d90c86191c3228fa905e23d9c7588f9523420ea401d80d3006612340858fdf2bf21274b3b8f44828b0de450c941f028a3e9c7dd82c307e2190c1bc941f14323eec3238235011e4ba410a888f1759085602a86450c8e190c1bc823501021b3c36c939907fe0bc40698033283e3e3c9748f6123b2066c79e8ecf02aa0852161c64307e234546338679058631a20a2c6d907fe1d7c95186431a2a0de49cc8647046a08ec0478a19283e191432d848d028a31744f889ed18ce0b0c63483ad0cf23e8c8028f5908f259da161c7f118c90516321864706f208d404786450d9e1b649cc83ff05e2123402a808101a600cc1c1823b283e4ba41d4814506920b349748379283e4e643218647046a08ec36786d907fe0bc402a86450102034c019808f091a051410a82c2859b3bcc0858eca858740640858eea842b00ec3218d150c8e0de411a823b283e039c0e7885111020c2418181f914da05dc9be867f07b905161bc82d11ebe3dac777804f093a042c7998ec701ce00e49be41418c86191c0a082ef028a0b34161820d042a0afc2038863109619ec4f18313046a4e640408e6d18d635845d988c9075207e47af8f3313cf039c0e749e3842a0afc16182cd07ce4c2a33dc21505860b340a282ef07fe38d436786d90ebe08441c4838105ea232477b81af07c9196e1ff844087bb190c323823504764e6450c95db1f46066c5214313842a0bbc1ff86cf0db219ec17642158626191c16682c3041a05141778e3507023d8432d864302824ed40a282ef07fe1b643af948d042a0f945b6971486270c4c3218647028208e416682c3041a3d741f88c6b1ac207e45d943138c86191c0a0823905860b340a282ef07fe1b643af83dd263e52347be42c3859a051417783ff1c6a05043af86430c8e51b4189823918d63054a468f7907063bc416189e91eba0d1433dc43d1ef90c4e17783ff059a050418986d90d8e0c3498e465b970a2fd22e7c6cf0db2014402a82f486271b3c36c8643258e584417642cd8c86191c0a0865b047238d40a282ef07fe1b64a2e8a471a020e0c1c08ef113d23ddc1618c4913c6311c4f382cd0cb6190c323814104721b6417783ff28ba0514680838107063bc4523805313d20b0c18942cd84961d7c3a783691d924f4c79a81570cf619dca1142c39eee0bbc1ff8e350eaa1d743af874f05860b341658d611d5206bc0de8f190bda3e2c2208d5307ce173a4f4c1ef028a190c9b1831b13d234546b096671ad5340632d86430db20bbc1ff945d028a191c0a082391c6a52347bc4a479c6a1d7c3a78a468cb70bbc1ff8e3502821b3c36c875f0c861d3c32d82ed258e291e1fc836e94870b447988e311d3d26ee146957e8cb70bbc1ff8e35061a10f432d492387123bda464cbb31ac238d4323820d137631aa32dc6cf0db21d7c3a7977f06de4d8c17646579f760e047c642d19ec23dd41c08a191eb905160a0814529c632ea0a2c1450282190c6808a43148e33f471a864705a234143f78d070cf21db47dd8fa30cae084411c92c7057e248c1f393ff1eb225544a9815b01ce244c47d88c90cb6126c3cc42d1828205143218d011486291c67e8e350eaa1d3c33b8fbb1f46092c32b82d10eda341c7ac87bb01ce4a54ba98cd708c23fe232bc1451f460bbc1ff81410d9e1b641768f8d058a3002168c1410c8634043808cfd0cee084496386571246243c1f39324828b0b440a2470d8c861fc43f986a485a3050467e86ed0d9e0bbc1ff86d914320bb4600867507ce4ffc4aa890910f223fcbc4864b1c5605043218d010e1a286433a8a43148e0bbc71a8d050d4a1ca43938793048a0b1424f8f7905a23cd262cc7010d3d0bbe0a082ef18b21fc467a4145828a248a62cc14105de190c6838c590d4a38ae3f98cf49247050467e8e350db21d7c363874f124505160a08a491c6a0514af94c598282190c1778d0119fa19e45228a491fd610c47058cba92470ad41b78b9f1c563162177c2ef087a248a9ccc6430c8e094c11a4e6d9cda01549cc4ca199423cf29ccc6cf0db2108c9cc8e6d8ebe4eea491c9231c6a050432186470c8a105c7368fa91f2a3ac411a92c72382023c7b3848d00763f7c7a2804f093a056cb3b4fbf8082191c32280a9021a00ca758c6cf0db20bb450c8fea9c630a3404b957e92470bbc1fd8e3112460bbc1fc8bf5170a10c47b34e3185de191c64dc3f904192fa60dd8118970b) (ReplayFast.packedGroup 6 0x4067a481011e4a03fc0138fad02060cfc08d875f0e9e0dcc0ab8121105a213453689348207040479280ff004e3eb40ab8103024220b44268f49111e24d64f38f96911f009c08d8a6d02023c9407f8fad02ae040c0908833112a20c442e85a90c8654d41dc837914864e647fc942f0e7e1a14b07480f812e038c059410382023c940138fad0b52055c08d80390c86191c3228349068e3da47e18a6d041657cc10682af1f2e023c7fc82811d26038cb1d8103102d04067a480271f5a055c08d810101ce038406d8f971d263acc536803f032a01440db84052c723fdc77f8d07299d04060138fad02ae04040e745a98c8608ec127824b1ff23e5c39e84bb0d5104060138fad0c72213c2ea8f690b520cfc08045a9804e3eb408d8a6d1f2e092c0ab80390c86191c32295f304163fe404781038b6e4682080c0271f5a046c31c85d51ed229b47cb824b109e2244426882d02ae00e4090812707720ec400280fd020604043b8880b1dfe24d42d48c47127e1e622eac84f1122213442c882d02ae00e412383492e4e04841dc83b1000a004408181010ee2202c0fd81ff101e1bc448185d48cb7191c3a383f72be5009e321865b004e3e5c7a4815513ce213c44792c91ff1223e0138f97049a3d240738155189200e4633880a9107025405940279106009c4168647111e3a4c01f80a329a606547b48fc306963d240aa812101f603f49a180531dfd223e01393ab263a223c759809501660a049b18be91ed1223e98e888f004e38ac7b48f4902aa42145f4c2912649223e19f95d51ed20d2c99248839e923c944418e93004e4eac0aa963d17d2341459f8fc291073c9407f8c490cb6009c4168f4902aa048419f95d51ed2223c441824504923e5c9cb8ff8911f196c4478dcf1ff2319e62392a2911f03d401f8ff12866223c24d8ff902c63fb413192ca98930134633941f1f012fa607f8027105a048419f834b2baa3da2441cf2501fe009c4168f4902aa048419f95d51ed20d2c7e18883167f10e47cb488380723d240aa96768cb7046c01c875d0ebe191c3228fef1892220c7c0804d2616196c7cb823f1e9205549e98fdd1ece0b1c759805128362cfc01f80a117d200ca59fd41b11063e0432d8f97047e013462480391d26341459f541b8cb63e5c4418f8100720134985823f1e9205547f78c4927a63f747b382c7036a3aca7b3cfef1ece3124a1053d3847e01341628f67284134163238281051a53ec7b4465b9e92341475993d31d26025401388831f024c2c0268c49275600e40aa865b1ed208f49be53d38872191ca698f6911063e040138859105a3f0c1a5964b0502506c05193d2a8371b5c36397d709f2065c9e9cf251e921d9607f87649a0b009c985882d00a238ac7b48f4902aa341401f80a1268603ec9da8fc327770d2c09053b58dae1b1c15481a109f20192682c8831f02009c42c930b1c563da47498d05264b10e47e14eb1a69a39660cc8ff29c57014412f80272756191c02195d50412534c19f82811d264214b1d814d1e4a101477f4d058522592a441cc491fde09549ab888301d6037c7cb82df1d65312624a8eb09107220ca0f83931dfe0534633837900724dec41e8dac910709549ab82bf0c8e312441f883d110620946828f9705be3accbf680cf1d26142ca698fed1ed239641248ff89a0b09549ab82bf283e190c3238245049a3da47fc965b04121a941408721060d009e41c802718933414a0f402780723e040268e2b1dfe053462492a3100e009c985ceab1fdd009e7158eff01fa4c2c013531d81c23d22985c839097212b47f8953d1fd93aae0748f48804f3e047158eff029a312401c804d10724a8c40387550ebe1d6c321874f26163fc4afa844f1fda3aac013530b9f0238ac77f814d189200e402688392546201c0b5930b0ada341c7fb86290b814c2e07e814d026e3aae1c48fdd08663aac7cb52a38c86191424a8eb1111e373c7fc849d234312347f64dcf84c61ee46e7488f892a1d543af875b0c861d3c7f8849b2bea223a758c6431d623fba71ac0d92fd938ae71a8fdd1c5610cc7cb4e2b9d563e0411f804d007246849518e2b100d4a8e62387b51ff146867c0804d0072190c7158807092a311cb4c8ff89d631294b188ff10f725a6271acf811c6a3e0443e843f1f2e08fc7588fef01d60c247b3c6430e421c947fc87b50d493ac67c0843f1f2e08fc02680390c864b247fc8c471c56201c755c0e71e9138d6162843f1f2d38c607481d09c5705547a44c49847e090c7cb8c491ff1341e2b686430c8a15cc2bb8ff11ac63fb2682c39306f236b477f4d01809a090c4034c67809a012c7c083931dfd312632187b52c91311e24a9433093a2e167378fec94db1d7c3a782a306e25842523c0fd2835290e3c989f18c8659224f4c49526d658c24f1c6531ff10f7675989e307ba3e024f1c0e10c86191c11c8407057e21ec40f97ec87bb3acc04a804907ba20ec0ad80e1006e190c3228241101612544f1884b103e5ad4b4589bf1fba3fdc24681bf1fda3bfc23b95fc93c7056c97e48c984c21cec354476582aa048232dd363050202ca203c6430c8e08d411c92c7273208ec15f840687bb3acc06c809501620124321864700220f743b281b103723bfc7fb8f4901fa053c76b89bf104620849d5886711923e0411c82bf0cb526fe04a86430c8a)))) (q (q (ReplayFast.packedGroup 6 0x3fcc0138ed71fde03a41ee8f2511f2063c7598e93269a54c21eecf491fde03a405182af0c6e3fc40ae86430c8a0744425881f0c2e124c7f696891d6606f477f83a98aea4f22160c56d0aea0f42157c0a31e920abc0ae86311fe10abe0138ed71e92067474981931e4a067c1578fc28147009c76b804101460f741d483c70582042c2e78193033a06f4a0b45cf804e3b5c160810b07ba0ea41e380411fe639445f442c187ba0ea41e387550dae1d743638eff0b360b042e78ff3277a4b6cafa43c78eaa1d7402980570b350ea61ee856d0146190caf485871fda57e477f83c700a201547598f811e92053c06d89e31ff21274329824312f21ff41d488371e4a041409a49e3878e01e403d86430b531ecc35543c787ba028c2c38eff0b9e0b047f980271dae15b45f480fb1e920f1c0a794aa878f009c76b83dd0146161c77f82c11fe6173c7a4816917d204ac59f83c72bd23fb436b86c70c862254a7993bd13c613e42808fad0972066c2e48fc30f2616a25f4c041268631149de4b3f878e0f7405185871dfe173c1608ff32bd23fb40138ed702d2010436b86c70c86191c3228b3f1f8653cc9de84f9188a140425c803301ea03142e480fb02560244106879317d2278ea0f96d913c63e021e3c6c707ba028c2c38eff05820de459f8fc30b9e3fcc0138ed702d2010436b86470c8a4ef427c8c450a0212e401980f5018a172407d812b012208343c983c717d308ec7b48fad068a5ae259fc0271dae06440cd8f491e4a3a4c070967c93832fa419c42c1804e3b5c0c982c08b9f009c76b80410c8e1914728818905833c941608f4887bb028c0138ed700821b5c3ae86d907ba014c08581b3037a4d0c05780bf033a3fcc2f593bc87bb009c76b86430c8e191477f83a91e4a0f74046808b02ce05a42478fad2bbe3fc47f682350aea3e041c38cd88753028c0138ed700821d543af810d11f205e40dc93431d663f7402a94090b9e3e041d4838913810f760b68cc5004e3b5c36b86d90ebe1b1c7a482c11fe60f740cd8fc307c62cfc62396d09a0b0144a4f4c47acfa0de40a780271dae190cb9c8fed03a24f24427857511223fc462387930b523eb4b11941f0f7258cc9f485b71ff116a61bc814f0c860e1c2d48f8107724b1c1a28f68967f009c76b80410c8603a407380db1fde3e5c759973900a23fb495f94471ff23e04203c6531a290f767a482c102da028c74981a901c2373cb3e80e106f22cfc7d6838707ba3e0443f8406967f341459f43dd86f20e0c1ee81c11fb9373ebad8e928583053c1604cc5804e3b5c2e5817d1e4a4e04082819f033a3f0c7a48e9301c2040ca804c678e7e4632624c4b91c65311e0b484b90b8d2fa6321960490d3042c9a1421782a20e1c10b83b710d2224a5c2c1bd0b35290e39c86a481471b5c36380a3148614047f9875d0bca4ef2521cff701463fcc5218f250b9a1b5c3ae85e5004e3b5c36c875f03360f8c6a44a43804e3b5c521818f1d25290e0138ed711f23acc7fb8f49137e207c35840a3804e3b5c0518ff10326067c0ce8f251f863d24749815d055d23e60288fbe911f15b42b783d19fda0b2632186451989028e05180271dae1d543ae84b902d2170459e8f49004e3b5c0ce8e9302d212e42e0856d03263c942e480410ebe1d3c07093c91dfe042c9869417033e36747e183d11f5a0dbc0ad82592c1a0a3c7cb40a39e923fbc0138ed701d2028c79282c902b63eb4b118f69033e06740e98fc31d26213414893ab2c750b260518f250583009c76b819f033a3f0c74982afac1a040e1408291051e3da49b18f96820316b40ea85b08147009c0c98ed6804f028c0138fad0236092c1238f9714da3da2051c101004e3eb40ab80a31dfe03f41608e93055e04849858102855f009c7d68647067e0d241a38f691f860abc10642c181463bfc07e804b02023fbc0138fad02ae046c01c86cf0d8e191c072810302420cfc1a483471ed229b41bb95f3041a3e5c7c094ff1ff258c43a08281070e1c944a58cf92336135c16482c111f1040e07e804b1fde009c7d681570072190c322882b106220dc9bd84952c6212647f6848f0ada04dc1bc838714323e02051c1011fde009c7d681570072014c081888f10623aac5218eb30092201c9d5885901463da41a4968502423c9407d801103f620bc74996f705224d3472c8fc2905f191c322803f105d028e0808fef1d5600e408180271f5a055c5218eb30092201c9d5888f1062014c08d875f0c8e19143a78043170a0cfc1b8812101f603fc0198f2501463a4c75896f6970b009c08d8a6d1f2e01247d681570072191c1bb95f3041a3e047fc82812bcd290e0808fef1d56223c418810300a6009c7d681570072191c5218f97170a3da402184051e4a03fc090833f068e0ddcaf9820d1f863e047fc8281055e340474993ab101d2e16447883114863e5c0808fef1d56040c02980271f5a055c01c83492d0a0484792800500221014403803f10b23a4c14681fa9487009c7d6811b14da3da4b4281af1e49223e080930b111d279e129893585be4d5a447c1011fde040c0138fad02ae00e43aa86cf0d8e1d3c9bd804f009a01247f68f811d66223c04784af09624d5c7f88ff90f760b7c3cb8f970e821c945f5488f807204047f78103004e3eb40ab937b009e50347f64103892a129424c8b851fe1) (q (ReplayFast.packedGroup 6 0x39443aa874f0f76028c36786d70d8e191447c847109fe1aec0cd8c951c164c341ce892311ba587c17187410c7218dc4e0463991f24c3449187550e9e1eec36786c705c61d0442d83ff0ebe0e7c3ae859b0c72180c3ee814116e232745f5891d28c214fc3ba886112be60fc6744c9da61a248c3aa874f0f761d7c1cf875d0b361dac3e98961193a34046574c9d90b618e464e853f29712dc632196151a6d237636386d709fe587c46e89239e6240447888e2d3005237636786d905da1d543af839f0e9e1eec32188dd193e2dc44918d151cee51047139802993f190c67f8cfb062a085246ec7550ebe0e7c3ae859b0c8623747388d01193e33743cb8e729ce3190c4918d150f2e53821cec7550ebe190c3238233046a0b9c1ce4e2da03659a480249239ef2248c7d44e27a9c239dc2ba83831fbd340646e8c9f0f2e3ebc2ba8ef6993f4024c008f06993b216c48e8e2d075639ca64ac75f0c8e1d3c1b78209126b023caf648dd9e5a3cc43cb8f1c919f2474716867d0cf2389a42dc643192a327c10a86851939028e05180270c8a3a94b46885a9193190c464485b9b9e3d6449a8f33049200ec02880450c86191c7a784a711ba5d4c7a98e711e72387c68080eb119e216cb998eeb02164d0c05092f51d260954b214e939e6a535459fc33f2619233e07588cf0c8a2cfc2914e7191ba5d4c7a98f4f1eb2014402287550c86191c322874f13ce3cd473880e51d060284019810b1dd610fc79e87bb16de1e5c1c38cff0cc2515a738c9351e66279c79a88dd2ea63d4c47c8f591e9e129c124803b00a2011432386451ce23a0c050803301f6042c77581532a7e0e241c38f45086a3cf2738cf35009a3c547ac8f4f094e3ccc124803b0c8a025c738880727565b8c2384e71aea63d4c0af843f1e7923767ac8f4f094e3b0c7498e8301ca39c4755815702b23cf446e8f529d5724d479989e71e6a01347ac824900760114322880727563aac78a8b3f2d813aae4f38f3500a2191c32280a9080a00cc77580fb2a7e0e240da8f449ce33d3c7498e8301ca3b0c7ac84a7126a3ccc124803b00a2011436786d90d8e387c3a092f5056e26b473884051dd605343228b3f129539c64d68e831d863c54b1d88171ce2202a749cec31d2639c60ac8e709d2701443228647008a028401980fb1d863d3c7ac89351e663aac0758f3913ce3cd40ee961f057e3ac4090882b102254647494eb1887e4062755c64508e23d6449a8f33049200ec7a784a71d564dec475880b119e134c27a97531eaa3b0c25386431ea6157c29196350b653aae0278e93aeaa3d2a738d7531ea5340679e8f590eaa1d3c2d087970f76340249acf59126a3cf41278dcf1e9e129c3aa86470c8a1d3cba98f530f76057c3cb8d0129a64d8c741828108e25d5407284d31e96013c4a54d018d9e1b1c70f874117d524d67ac8dcf1e9e191c322825b2baa588c104833f06be3b0cba98f5302b239c4b1380390502129c36c86c71d060ae407290851a0224d479a4e718dae1aec5f44e2b84c64bb264fc643193e3252051c0271c56028a737d0110a16401272cc14d299d38ae32186611e96142c6e78f4e8147009c32180a30cc23d2a2e7c1772cad028e01380a30b9d373e25995ec9a0f0534bc74cd990d6209a39ec6430e79173e3228f4f0966173c2368e8309a6540a39ec73d2719147e1c9941e8147009c24c80a31eaa331428c97531eb23d4c06f80490c8a11c426984f51d0600dc04a80b5102e2074b9588bd1e7a147c21f8e1e998b1914b4649e3a02e15d478440a388ea126401389e30145311e1a58c5c8b530114323864500f6023c25b84b5006608247988f2d01f63c5c0ac855f0492203222bc28b29a9028e78a80a301be3a0c04a84dd275a02d2051c04502063bac0c78ec30a32037c32386450146062462385f30bea115cc34851c8147190c03d807900aa028c55d85a928ad311e5578177105d2fa6322847093c719144f18b3f89a611c24f1c49901be1474465881f2d1126fe3218660911f0e0cb5d45cf8c8a0f462598e70855f400c157856f0ae63c02157cffd0aee3c1a081c053022620ba051cf4f1ea6014c02b83c71dd64f2c7a540279e920abc7fb80a31e4a0f4475980271dae036c0c8818f1f863a4c0818095137e0b068d280b2855f009c76b80a31e4a063c2e740a38582028c31582c1014618d41578ff307a23acc7fb85cd013a3fbcb478821108a05ca2e7ce9307a23acc16082af1fe6028c31495e91fde4d347f683dd8a16540a1e8c0a305820f443158ff687a30f447f78eab07ba3bfc6838051004e3b5c7df8f2527923d221eec3d11fde01440138ed705820abc7f98041021606f49a18ff701260284749934d01ca02d440e88bd2d4e3fb42578e6e87a30b0431a80a285833fc47a4815d07ba173c79283d11dfe041416081350cf720dc35843d1804e3b5c33d80a307ba0104029810b26860284759862d1e92036c2e78f251fe205740e8884b103e53a41ee8ff72e2214441e8467b8b9e3d240138ed700823a4c07089e31dfe042c33d83dd004e3b5c2e782af0eba3d2474980e113c63bfc98686d71e4a17ac7f986d9285a3fc40de8ff7111e1734b888d3c93c7173c79283dd1e923fc416093c88b9f3fc47a4815d004e3b5c47c8191031e3acc7e18e9301b6040c04a960a87bb3fc47a4815d055e) (ReplayFast.packedGroup 6 0x510c74b85230e4a10fc7444ddb83b2028a6eccd01014605741d280272886011432295ed08e201ec27a962d15ce201c03993ab117a14747fd8e972d823ca405a96f725863adc2ba84051e052b9e01c803b006e2b9c73e4d019186147cafc4cc9ac4e58b2663c0270c861984051802705de510c80880e902ba5134802804f192a3a7c01b937c992b009c1778bdd8c8a589a4dfc02705de19145ee89bf192a589c74f480d81fe203264ac02705de2f744df87550e9e1eec322847109ea3a647458797198d2f763aa86d90ebe1b1c321864704763254126824f0492090c7c78f611ef2082c10482a314da01544f38bdd25c5325611d86430c8e3eec1258241048e3e8c7c68f7500aa08d44f3820b054629b45b78bdd832637624dfc0a3192a009c1779443289a26fc05180e1006e009cbaa96e7200926fe01382ef28862f7405180e1006e3254a2689bf2dce3eba5eec0a301c200dc3aa874f0f76325401382ef0c8a33246808edf08e25d542698ffd0b6e205c5ee4dcf809e3b626abcedb03263ca2680c7970672009c32285ff08e1332605180b10eaa1d3c3dd8c95004e0bbca21944d137e33243cb8e15067133267fe824f0146038401b8027009e16dc40b8037100e20b432386452bda11c404784d3016a252c00582810242082486c4caf937e009a640c6431902306a64fc24d048a092c7ba96231f75327613192989903458c3544bdd816a5bdc04b8eb911f23cb21c7c6cf0db2190c3238255046608d496b838f01ee512a5e2c6430c8e588c9f48f6b046a15d41c98eee95cf3a14b118e8a95bf190c342867d169921a60298868926b129428e939d0b590bbe01386452d1a0bba46ec23d1eed0bbe0138dcf05dd16a607380e11d1111b60ae814f1e0d0e762ba930485df028c013944d126a16a41ce8c4715ce0bbc75c8ea708da2b7a177c0a3004e011436386470c8a0bbc0ae9647029e3c1c08580530066332423842ef95ce028c01389350b520e7462382ef289a327c46e8249049a10fc7af48dd804e24d42d488dd00922dce9be80a291bb00ec46e8caf031e3c5a573c0a3073a311c01389350b52513475f901b1eea01240ae803b03a2212c427881f1016320415f95ed019e12ac7374adf82ba00ec680439d85de009c0228051073a4d0c05080a915b710ec0d448c3809e01347c1439d873a230c19c82ef0d9e1b640bb843b058610fc21a81a905da587a4f1c9e31ffd230e31b88c30c3318640a048c3918618dc1ce87f10c06009c02280511ca2190c7358e4b1c121bb47268dda918718dc301839d004e01440228e512706258c4af890911861fc472293911c05230e376864b0fe21fcc10a439d85de009c4df8051008a39441d289350b521b5c32284710d760e7431b88c315b618640a087090eda180c7288adf26ce2f3c37a959b07ce382c6a54adf8eda180ca2f8ade95b718dc36b86bb0c862b6c7218bdd0dea180c3218e4d1ba52b6e31b8603074a2b9c3f98ada95cf180c342836715bf1fac0a04adb8c8639243f594b50281230e1d2839d0146190c4618ae715c62f146ff8adb2c6a1fcc7034adba89a406c8088f7502ba03a4a8a81f51015230e1d2944d0146190c4618adf15b61fcc7009635203640440ae80e92a2a23a440585ad27d2147c71648c38dda230a1cec7930c8635d4ba58df7118637d2177c027126a16a41ce82ee8b531b5c323864504121aec23842ef8146311c64a944d004e0bbc75f8ead1d4e093c01d937d08db013c4df8eb485df16a40518c47192a513401386d70d8e191464f846d193a0bbc78b83451e42066c5b942efa89a028c64a8c470b52327c64e846d009206440c782ef195e355a64ec0491f623edc7dd8f1d1ec209240c7803b100e3a2c9d596f8992b057448ec15b1f6911b602485a90146311ca268027008a1b5c36c86c70c8a327c48e8191031e0aec64a84ff08da01ec2559715195e327462e8e6f1a0309249be4c9d9eda32747b54caf807600dc7424c9f8092028c01386431dd2074415f884b10a2207c3308c8126f600ec7b696891ed5320611d935727d124760248f311e3a3c5c127803b26f916a60518c47289a009c36b86c70c8e2fa4b2384ff0d763324af6975500f6023c104891d057e32040248ee9193e32bc79785a91d8132be3af874f06e61b1c0138be9199201149a180fb0146311cb8a96af2b7632ba64fd639032a5802640c75f0e9e0dcc3aa87bb1d7e3ae475d8ead1d423a9c2af879706923202623c0e92ca9247632386d7004e2fa435d874f2bda023c10488dd0ebe0dcc363804500f65d5427f84d30146591c9ab9621123a5c540ca9639195e327c75f8fdb1eea39bc6234caf9d423b6476d8c9d8a16317248ec64704124d5c9f488dd193a247264fc64704124d5c9f4944d193d3276b109647289a327464fd4810eaa1d3c3dd8643201640247d894410abe1e5c7044c9d9d423b6476d850b27a9237601c803b1d8d0e760518027008a1b5c3238051137e57b4047839d17d21aec10488dd080a24743a787550f76190c64f8caf193a33ee6fb86791be932be64e8338993f1d543a787bb1aea32760de863696e30ce40ea8c7c923b513480d90211f763cc480290111dca3dd4aed804f01d200e42af8247024923760288027008a1b1c5f48cc926861d7c3ae86398b9e04621cec02700a257b404789bf008a))) (q (ReplayFast.packedGroup 6 0x12e49ca8a6d1d160dcc5b78e8506920e1c62b43e5804e0aa474a844511f206dc73e8e9d0aee0e3eafd893085bb038409881272c5a0b4474f80db1cf6279c74382a91d2a194c1778051080a0b72177c0270c86010c5a586491d090b760708131024e036c73d89e71d0e58b41688e9f05523a5432986d90ebe190c0dd83e51a2904c609380e901ae009c22a8647007e534c0988c47276a3db402880a113ce3f2c7c282dd071e3ca417788691db60d2c981438f8c8e534c7b6802708aa1b5c36395d31db6592c1408409018d0bbe07481311e0619ec0748131024e311c028803f01424d0c07d89e71f0a019c099838905dd0b760748131004e191c09394d31eda311c4f38f8500a200fc050934301f611549da806710ae2174418838f1e06543416e83871fc610cc7d8438f9f9600fc43493bb1db50b7603383892a1904c6323812729a6036c01387550c861d3c16881311d7e3a9c32482a91d6a0e3c75c846b00aa4e6416e83790b52147c3dd8ead080e1e5c6eb847d028e38a22d4ceb91d6a009c75188e71d42574c0e1446b81b604c41c782a91d6a009c09382d11d7e191ca698ea70c923aa4329843f080f3ae475f87550c861d3c3dd8ead0f2e39aa1c7c0db02620aa475a8027024e0b4475f864729a63a9c324803f01ae190c25c838f1d4605c47548653169a4e545b78ead070e33da1c7c4b9004e036c09882a91d6a111409382d11d7e191ca698ea70c9200fc03580d70c86014c0b2939501223ab41298ea90ca6374c0ee88af2eda134caeb85352d261f9c45d8ebd0282182c24141dd83ba01ac034886b10be227c10d967907561a520b8c05527324e545b741318262014401f80a102ee4d0a098c0a1024e279c168864729a6035c3af864302620354499838f055211ac0b88f5d080e3daa235c6431cee3452154c6430c8a5c3a0b8c027071e192405080d701aa049c028803f2686279c3aa875d0ebe190c3a78869037a050c2f6949d059205040b88ee31d9211ac76c417181421d5406b80d5293a05043af874f0eba17b40138649057e014401f934301f6279c321817106960aa47eb8f7d1f8e11ae6de86531c850aa6013864900a200fc050934301f6279c033806b01ae068415480c709a611ac45788a510d620d409185631f123ffc0ee951888d7009c23584670ac611147ff417180ce01a4090882b1062210c42e967903fe3c647c5800d1b7a05c21c7c1270142035c06a82e3057e04c4028803f268603ec4f382d10c8e534c03380691e223e347ba8feb10d23b941c7812110562044b79843f0cad0e3e772864729a63dd41a595db08723f6a168c4bb0e7904c605080d701aa049c0508051007e4d0c3ae875f02620464171867b01f6049c4f3805100ce035cafe81330ada0b241688389070e3f7c7d4953d04be059c6ce8fe685a303ec7bf8f83070654f47bc8f8704be5bba166d8490265049e07380e90eba1d7c16885a91f360144050803f2686049c09882cd1f3e065c0ce8118859b039c0748f9b004e0b342ae8f9d0972158c76581690b520b4402895d301ae049c01f80a1268603ec36786d90c86191406a848d15ce3e8431481c10a7217247ca82ed0d421e4c1c78fa3111e3e3a573cf990bde1d7436b85eb1e3604c43aa86030b9a15dc2cf86351c250b3607385a905a203a47cd80d7024e04c4028803f01424d0c07d86cf0eba1b643af82cd1f4206dc0e0811907ca035417686d90d8e066c09583771ebe0ad462f8d3303f22e92166c1d3109620dcafe856d0aee0b247cc412780a200fc0509343059a3bcc0818f1b15ce049c0534ae79de6040c3af874f0eaa1d740de85ed00a200fc0509343059a046c01384550ac6398c7cf84f10c5e18024e0c23b049a093c12489c11f1d290e3218a428b4f5abc9d5882d0b4e02d24dfc0e1014e532cb6049238932491245ec0ff2601148e24c937a88e312749bd42ef9fc60b8cb0f4127905a21340e940a3ad66049a013c0272ea6009c662802705de1914b1380a28653191cb0e94d327d1028e23888bd0486148c4df80a31246148c23888bd049226fc11d824d138201a428f832893831b6436386471ebe4b34aea43298c86191c11982bf283e0de401389e706523b1c7428eef1d4e5fb49578dac8653191c10482a32cb60ca470a89c0924701b4034823b0c8e3b2474393e92baa082419f8281124522f6291847100da01a411d89bf0146191c77288bd2baa082419f8281192a3a7c491d0852d5d22f6036806901464fa4a0f837907265fac788452388e226fc01382ef2886028cb11975527d2064ca0f83930a46248cb1193e9283e0e4c034823b04922f1477793c91e2d148e80d82491ee111c64df802705de510ca2680a30c8a2b9c804901b01d22f74b1384711d32064c2698f2d2d82207445e85230e4a10fc7ce4bdd95ce32bc7fe80a3004e0bbca21900901d2406cb238edf007216dc6ed4b73adfa201a573c02715ce134c5f44ae7804e0bbca2180a30c8a33241778027288651344df8cc7195e376468080a302ba0e945b98bdd15ce37dc4038073275622f4b608d571db2064c7934d57a88637fc6ab81930a461c9421f8f1a9bff3b6c760850b0a123a840db8ee297bb2f740134df79a02028c0ae83a515ce01cc45e8df696e70bbc0139443289a26fc6578d010146057401c8b729bb7213c6ed4df7804e) (q (ReplayFast.packedGroup 6 0x13488b82df223e0afc02c80050006016c02e806100be02b4963910f02120a04112913105660c0c346887b0696210c85a818f02de43da112c3fb0213013488b80ad258e443c024907f05be447c015800500b60424146828b207e44c403284f70342066c89c9147220e5c9485a4109821202b4024907f009a445c173802b0d8a468c4d489ad044a26e43ef877f0f1226c4967867d22950896026804f1aed04260269117015a4b1c887804920fe0b7c88f82bf00561b2c001805b00be3c3c78687212ee61be4032903f051a0c12056c04d222e012483f82df223e00ac36591a31e1e3c34332914b015a5dcc37c92e900ca443c81f828d13421924068d6c7227102b68d1804d222e19948a5804920fe0b9c8ce865105be447c15f802b0d9a1b14001805f1e1e3c340568725228603c4256853507421bf481f92e91376443a056c2bf00b6018402f8049008e01340278a3b16ee25ec3bb830914e221fca4595a3116e2afc5068b250d2e1c3c19084c70756145c446838a8057012483f802b01a2012483f802b01e2450c076903f01de447c043804d222e468c0568231046e55940f486670cca443c15b914b0e820a3405589ac815b012483f802b01e2450c07780870112013488b91a31a0608cc333866522961d04055937914e100ae024907f009a445c8d18f0f044a00aa003c0590012001c002800300b60d2c084953681570a8c392911e805703540158029015602b4975984709190896024907f009a445c8d18f0f1e1a0b9416f82e705d25cbc88f86e109825a0c226914b054e0aac3a08519095a5c742458669044a08ac279919d05ba25f4acf42dda3460b744b897ad07ca294216ec049008e013c28a870f118e258c3e78cdf0eee25ac51f80910b765372155d1a3089a1304023897b157e0aac16e9291045600cc53883e5830e0cecbcb42dd80920134027848708322d8c5bb870b0f410aae4bd844d2822122c11597ad038e061c53842a7809241fc02691172346002402e8f0f1e1a1c843929143095a14d429c84d30c6618d48a39145054e0b9417486e125c2139c2b691390aba5702153c2ab01aa199c26680ab0dc10a8e0269117009241fc7868f0f23460a8c390804d222e012483f82df04a603bc18e82a7087e44aa153c2ad207e012483f82810006016c02f9539054d0aae07884ad2cf61232153c04d222e468c0038f0f1e1a0a8c14082ab054e44c4887834503f50a8e16f94470cce5072110d51d2d0905c634287030dda1dac9b889632ebe0d9c484958880cf1bbcab84011824e3bac0088127004e115436b875d0d8e191c0b8818f033a066c7aa85eb00ce534c1108f4f09f2037c26c8ea5054604ac16e843f24950b7663785f318d90886093801102e2019c0c7875f0db2066c1f1864305a20aa41109399087e2dba110d4571a29019e0088171031e049c78a81050ebe1b640cd83e30eba1b5c0ce85eb1eaa019c03580270eaa190c3238f3901ba03ac7528f4f05460aa40958f4b088a0b742ae8f5307ca588c1bb820d2be60e7c65088f1287633dc11096da87cb1b1c7aa86d9056a3ccc9a086350f4d0b7636c86c705ba0ad4799934117490b763aa875f0c86588c1bb95f3073e3284a2b8cd482e3004401f8127004e05c40ca81971d863d542b182dd1e72037475280510b9d0b760938f431d86004401384550ebe191c3a794d305ba3ccc1ba83e51d4905c62048011007e049c03380d7004e11543ae875f0c8e04641518ec31d4a03f406f80dd1e9e3ce425c94d305a205c479993a11e6a11ac0d08f4306960484a8e967888d7035c008803f02e2049c76180271eaa158c5708dab272a3282204c2dd024e019c0138f531d863a942b080fd01be048c7a7882b05de0b2441b8407aa7a3d2a1f2c34b01be31fc7a782d127410b76008803f0eba1d7c0288639054700fc32386451a09004609383e501c63ce420482dd05de0b241f280d9024e009c22a864305a2101c008837927323bac7528f531eb23cd4a2b8f4b071215d47a28e25121a06d41519623034500461f280d9024e00444f38ea48023102416882dd05de0b24093806700d601a4013846b1ea63cd4a2b8f4b088a15d424196db11760044b3f446b824e3baa203c40905a20b7417782c9024e2dbc9cc84070eaa1d3c3dd8f3d0c863d4c7ac94570f2e33fa203cb6f27323282177c7550eba0bbc2cd42dd87ca101c25c82dd07ca038c09380d71e721cfc29c42dd87ca038c06c80e5024e009c22a86d70d8e190c16e846b080e0b2431786291dd63a9479c8f4b1eaa3d5c16889e70aee137ca2b85011b1911ae7a787550eba18a4154859e85bb0f9407281270eaa1d7416e859b05523d3a16ec3e5024e0b7420485a91ea611ac77545a9804e115436b86c70c661402235c0e301b2049c033806b004e190c7528f391e960b444f384450aea515c2418d8d1c4a22cc23188e50b5910261f2840781ca049c7a743e5824e3a0a177c4ad2be90b763218645092504c6257848c824f01ac01380e101b6049c098962d1cf60b444f38e9f1d0e0aa474a84450ca60b7473f83e51d020414177840709064b94afe440785523a542b685770aea3a7474c8629071f12e40b485c085df04c407082dd1cfe01acb1680db1cf6049c4f38e8705a23a7c1548e950ca60bbc013844500a2035c3af86430e9e39f41c785751d32) (ReplayFast.packedGroup 6 0x18ec9ff8953085611ac49b854112aa24243a580ab07ca1bd414082bf13de282c05682770e2e102c18a82ed028a4b4c4f985f708c62f6472789f488d7107c1d282c1054e1dac055863b07ca0c7c3ca88a113dd10ae20f82c1054e4ffc4a988fb0ed602ac31d83e528621e74bd9842b126e0c7c23587950ece281c4fc895b13f651644fa446b80fe02041eb8107074110ae02080450ab2155c86e843b21cd0f9695383e907560c84c4842c181560a9c20f876b00fe011404082c10856254c47d83e507ae2b745188a0107560fa41a7879c889b28a4a2c8a1e869f22241d583212af60d3c2b08faa885702ac9538a0107cb522c53542c1883e0a9c040807f00fa020c015826f129a4a6c66f8ab484df02ac37a87c507ce107402f83e4815702ac4c982c114ad02ae05583f104de02ac160948b13020a9c20f876b00fe01040228081083a4a844c283d7063e0eac86d8fa52472158cabd984284df02ac1f39374815709bc1f380ab131109be20f803f0086262413793f1061a29bc15b8b1b0dfa2554525983714d5107e20f89af058229d220fca75083e4e1c594441f810201fc03e8083083e00ac51e8af3054e1ddca2c8ac2883f1bd457982a7083e28f43bb945f165210ac1f48a0f30e629d2215c2a70eee566c3878ac2883f1bd41538411083e1f144aa894d12124a6c9c18b6709e608bc3c78675202a283ca5d8b54883f0f9c1f4805f141d106620884f3045e1e3c4718675202a264ca5d89f68813006458043e5a54e27ba1d0c3f931910e2e02593e486d3269c503831383f25ea2184c019143d0c1614791cc85830fbc05542a7854e1f9416042f58dce3932173c3fb01550b762b091dc854f0a9c160d37714f50a9e15387eb16850aae23e9318854f59bc3f58ad485471bb437a899e815b28a44fd83ab165101be04a80d905825fb2015c0ad00560244153806f0c0600ac048801f08520b9c0a382a3262a123416e82ab1ac90b9e15380ad00560244552860b15990a9e056802b0122180c2158af6815b00ac04880ad054e180c2148147003210ac0e3817d02da29ec52f8609083d0b964fa860913f50aae27986df2a820c5435742a78c0600ac04880ad054e0a8c2d08791028e10a400f842b055655f42da86af09e612342cf852f0ec2084499583a505ca0b9c5ad8b75158e2dec5b687051bd10b9e3048ab5157250e456142e596322cbc5918b1f165219dc6cb42ab8c060a8c0a38429003e172416e848d05550b76279822f0f720e62155c791028e10a4301859f0ec20f1499542a785461e440a38429003e0a9c2e48911091a167c3b087b726550a9e2ff93fa85471e440a385990a961d84c0e40ad805602440228603085602b415182a7055603441588b2f064e2d1a158c0450c162ab41938ab0854f00ac04880ad0546180c21582a705572a8c3058a80854f00ac04880ad0546007c301842b2ee2122c06886a9054e0aac158860b157219dc55e42b196ea19dc5b642ab808201141558ac716da2cbc23e8b4721e249dc2fc856325090aae301860b30562ab2153cb5d0c162ad2151c60308562a2430180d130562bea112c04501a22bec1938afc81a3089430380d0844b0a9c58840ad815a180c215802b012208941518afb054f182455440ad8056024405682a315522c0458284c308c61bbc15393f1132e0aac9b2890328264a9458693db13f10aae133985914b50a9e5828b011552134c02285350d522c2428d8dba8547180c215802b012202b4112801f091e134c01f80450c1614fc55c8ab508c60a8c55e85350d5219dc93c906d24ee13742b793e28547182c55a846315722ac402282a30ade1fb42e28ac30d5619e493d42a391a21fb45614225808200fc58880d1165e2d1c084c5fb02fa0692068c605158d02b600f977081570c34bef406186560eec3ca405f820e0cacc64405980aa014436f86d305e900ae02880530c0610a40e54005809a01248d1911720fe00ac002805f207e018405686f925d20164887914b01a2447c14689ad134202ac324914309da44e2068c0ef271102b68d180d10212450c026911700c200ac05692e9221e017c81f84db131e2a541468649223e1ccc8a54109809a445c030802b015a4ba4887805f207e468c25687370e62544c88f914b22720a3432489a0815b012483f91a3015a450c07892f2815b018402f903f009a445c8d192e900b2443c8a580ab16a22a7432482252a2644e2030c05f207e00ac026911723461bf437d8059229601842568225228602ac54e406180561bec37e804920fe468ca89913900c2450c078853480c3468c026911700561bec02c914b0dfa017c81f80ab09b62a7202fc0050092587c83f405984ae12c433286a8800b0014030903e800b042414080ad00b20de4024907f009a445c16f911f000a017c146910f2b660cfc1af8369225654d485a406182120a04056804920fe00ac02d806100be01940d0819b09ee451c88390b52272158cb484109815a00ac024907f054640fc07680a10562042406342a3809241fc026911705be447c15f800300be55fa112c4ad0956450c26d9138815b44c405691068213013488b8059045e10ac015804f0dfa26e46bb89a8815b013488b804920fe0b7c88f80ad009a445c140828b25d2443a056c04920fe013488b82df223e0afc02d805d00be0c4a02cc04920fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc3b595cf28aa257c4008ceb028a2b4209fc225027e03440d5809a844b04fc068801b153e573c112895e8357006cc6e894d2536573c997877500322c3209fc0d1003606ac09f8a1d147a62ccc6e413f8136006c3818041007e0df4a3383e70bde17dc2f9813f151906ae04d801b0e06010401f8a8514460ac41be9467054e0f9c2f7813f830a06aa068c09b04da08cc09f801b05620a9c06885f715aa288c0a2837c81a304fc11982b1054e026c00d872d28e625345168a232536518406886032f910ac600d85f526a651cc50f42a780361c0c5148ad10bee519a119c13f00361c0c5428a8f143a0df4a3385f3028a2a3209fc09b003604fc112895f265e1dd400c8a88844b2004119413f813604fc4af880131ba33ac3c58ad0827f1e140f8809b00361b9c381932f26b21d0c3ba8225159a2c142fb813f054e2bea09fd8590daa09cc09f8996854f63744aa84c51b36241c0b68542844b006404d41f183e200ac3f889d483e300ac00d89c7139a277c35989d6813700ac04d89c7003600ac4e689d71abe272204dc01b013621dc6e18a1a81370184525801b0e42295c532822507fe07c452d886114be16f404d8a5683e3295cc07816d1b36297cbba81f0844b006c52b98dd129a4a6cae787f114e902b61fd82b2803f1dac3ce401b8036007c0568993007e010c4928a56815b006c576401f8036007c1368a56803f006c00f802b13ee4a9c4a6929b26ba273200fc01b13ee4a9c4a6929b1446295c5528019267a2b3200dc0ad00361fbc00f414587ce0a8a068ca31130a0da44f5401f803e018411280d10ed6283c0a28a9f14ea5c144d7836916a905165618b55288a0514594422592be2004c6e8225046701844f992a714965c144c6422592be2004030803f008a1be411283e7280a52f436f84fd0a5235d2112c7c71aea17bc9fd40d1803e08cc15387110f9e1f341608a81149e0c2411280d105610b0620986030f9a00ac03e933d3152051c1128a88854f00ac02289c71392516417289d0846700ac04d98b70fa21c3c4e441f1805601fc03e8083028e637c52685c881370ffc9bc809b14be0f942fd8d74813763744a6934510c25f0c6ba984514b5007e01f804314362494136898513d6007c50e83691461007e51e876b008a287ca2c82e51451006e15389531112255443889090056277438880ad147225ec01a801d010201845058a6f2e0a26ac37a826907d22d3c31d81f929764a94959890705363074126846108b6026c00d8793123e08cc3288697122a23bc039811f06a607c419287f6803729bc01589dd0e22006c00f8beb042a1d9cbaf8b61129e190c3c7801905810a9e0568a3905ce4f6c50598dd254e2d3c54d89ab06f60a9c59142e7b1ba2a6c5f5876b015a28e417389ab054e2c8ca2c8abc85cf010c9538a6f1276282a151c041007e17ec0d640ad805602b44ee8041007e4d744af8801169e518c9ff85ef02130f9c0d640ad80561ddc05687ef138600ac4ef837900fe00fc0218045010224944bf826d07ae26f495383e90756254c1a79488815b1fbc08482a326ba257c40098dd008a02b44f982e5864e35d2056d8dd0082010c08380ad2936537c2f783e71aea4fec9588a4a854f011419a42a3a6ba257c40098dd0eee0de403f804501020cfc95387ef07ae0a8c54f8335135d0a8e4b088fb008201141d5879d0b4207542fd90e0821300ac01f804302120a8c15389d113f64d744af8a5f100224949538998854f1ddc015945913921ddca2f8401085a0c8417242a382121ddc01589dd1646282c2008321085909b608393f2821302b437a8777005604241f383ed13861004c614109820e1ddc015804100866324958831f1386297c200842c815b041c020803f008602b49588989124e29ba056c3f707da2622015c02b27de042413682a7015a0b9c151899928b22642151c2e7015a0a9c3bb8773130a269c13684190be60a9c47182a327b9106615387730eee04245148b1f11c62662056c10900561bd4226841904da17cca49894d268a09b42f982a7317a02b4558444d821209b415389fb0be64aa44fa442b864252da20fd31312a110663f88b1487cb05f4c2f437f8a22540a1b4c4630bee0c52084c369008200fc0844369a70e29921a0c7030e510c56a4993d125490b062a994c084df012c683426d95aa02b63f8802a8157265c99e89908057107c05582c1015a00ac5118a57291627dc95383e903f20eac1908340805702b416082a700fe01f40408083005609bc4aa894d12124a6c9c1841915c902b616082a7083e01fc03e8081010602b4015826f26ce253494d8cdf04da19d42798ab884db0a9c20f808100fe01f404180ad00561dac137894d25361f4c1ff895311f6255448482c126ce18ec055828130361e6c3cc83a50aae157449b831f2f221e541b440ad815a286c05682c101560a9c20f876b04ee522c4f592a703f225545ec8909143a50a4a5d8a350d0a190c38d8a3925a61132056c2c10c7602ac153841f0ed60f9405683e704da4dd44f7426d815a0f9c20f82a7058202ac3b580410086041ca45836d31920e9418f826d14de1c0c1bf955d05160f32136ca4f054e107c3b580ab058218ec1f282bf0e1e511452f8145149621dcc6e826d12a9051601f8045099617f4b3940ad8082010c21583a527da107c153876b0582) (ReplayFast.packedGroup 6 0x2c7495e8d148b9f25e401e802710ba2d7c3738b370fd62dac38f85f90b9e2c722fcc6fd0f7e132c2fc94d90e2921763f98b368b9f2adc95485f315c50a5e01b803b052d13b616584ec803300642e74857803221a23e3c0191b39101600c84048f8b006473647b180325c523d4c0191c151e8600c8e5086630064198479f8032328a35ec0190d790f2e00c83ca8f2b0064a3a478b803224823bfc019310d1d9e00c95a28e970064be5433780320cda39ec01925551cde00c94188e670064bc247318032608a38bc0192f591c5600c97808e170064a0a452b803214aa37dc0192f051be600c977c8d970064bc346bf80325dba35bc01927291aae00c944e831300640c446a980324afa350c0192cb1177600c85dc8a9b00642a646978032505a18bc019062d1a2e00c934a8cf700649a1466980324b2a019c0190065024600c8090873b054c1ce401b8cd2006c91684db2445006e26f801a8cd3417482d84d920b1199e26d903c8caf0a3c14590508c97304c2008cb88c735d8cab5893c8bb31ef4a5f45d582f6109c4a445bd99862c6a2d4c2a5077656ca2ccc01909724e2a2acc1510265155e0778c4a8aa71e0c3d8434d8de20d321f2c04f07c90a76122829c8a970384ae642178482085a2a1c03b0d1514fe35b8e0c8a5f0754698405f809e017a291c4bb1901145e3698ac88a2b1bbc45c4121829a048227bc0ff1b5d001e148800689db036cb3542d9884e0b621dfc107077d139e083958289af041caaa436f820e0dba1bac10706e90dc60838370899b041c3b3400580960012260c1072be112ae18d83ef2ec909d6372979283db09d40f642d38e020b4a247c1d51bd5122e36598d8890f05f4c0f446b807a5a72227cc97004d113622396cc885b1ba4c144419849659da090c0fd024110261f683f38cca113a1f6c10706ed0f960748522828b136c0a243a1861a35e21bec15d02b61e721b9c05700a61524b914357a27e142c8a1434f80ae01448dd908b0a1646ca193c9512ae64b72192c10706e50c269d8810085cf0a3c40742e58032353214ec28d053a00340fe405f893a017a100c4b504010b0601b8b728563055c07085d525f90a9e0ab834907610a8e222849708d109b612d83572be21abcb4c8715196d08ce12d83632b3a4ce2112c03701b21ff20f8c169096a17143d4846f08965a5a0d5c4b918cd02e614880b8828b0384b60413f893e129c93b411f807200dc81841098c163682055c2cb058e47ea04dd09921220b1485140818dd609a417d829480c3054c0a8924880bf00eca66404382a604d2020c2b305720794105403f8032014c9e7403581be142c067402b870636b200ec5f328065e9200cc035020e006418f83a08033017c00c801d27fe05141f38a570be6297c1518a64803b0064a31805e803300d40308145143600fc53a87710056270c00c8a7b00820e94040801d0462017c376863b12aa254c484891311f624dcbbb8d152fde19d4325879f0aae295a020c0350082010c9f6405f828a29aa01fd3ef006b00fc3f587e5006900fe00c803f168d011636f84fc807f006402f8b750dce00ac4f28707007e011404d895511fe2bdc05585ef0bee17cc5518b2f066a13ec99689b681a30becbbc40ab8032017c5ba80ab01a21fc45bd40d180321a145ad40ab803200ac4f287070d3e0bdc17d8225136d026e00c805f16ea1b9c020803f0e5a17bc08487c481071d64973407f869245a203ec5450bb1017e02f83f10fd201f202fc7ef0032017c3f48b7a80bf006402f87e91429017e3f4803f0086249c00c89b700be4de403ec01914f5017e00c83e900fe01f40218081010629141eb83ab23a207e45ae403594a62d0a00dc4dd24410066015807d0102006c39087030dce026c0d581f101a20c7400c89cd12fe09b44de92a707d225544a9890911fe22244eb802b12d20de40208035008607e4a5d86850d0e1a244ef83c500be0c040558355252a42da055c02b12d200d4021811f26120fc48e8405f808200fc01a80430e56413c86291c901ca4f8200cc1ab03e200641f9805e803307c40d5801b015600644ac8233027e2c644308408846702ac00d86e70e060bec04d81ab03e208cc2f7872d12aa23fc3958519007e0114153401980361b9c38180ab05f6026c0d581f1046617bc396895511fe1cac28c803f008a00644fd82a7899613f43669858803327dc0f881ab10c200644fc42338dce00fc02284fb0d7e1464395892b10022c6c1f394bc8157006c04d81f1035602ac4af88010e5a2c6c2f783e70d7e52f2055c09b03e2034405581f1003206aa0f8c1f11312006c04d870307f61bf4373803f0086011415997e105ee140427e85ef0a324cdc396422587f65f7a0f8c02b138606ac00d806113de256453541ab803605140f8822505f606ac50d4225828a00ac4e141f1828a00ac4e181451436006c381803f008610040d5975105ee0f9c15989888357026c00d86e70e0600fc022935d0802258ca3988ff0bde48ac395414587e2010401f817b034504fe4fb895915b9034601f804304e60fbcad5409b80361c0c04d81f101a20ffc200813f028a28740d58985257a4ae4ac98a28835763744aa88ff10e209b44f586e7008a09a417d83e90e560a6426b84db07e23f044834145a6f2026a09fd3791445034600d86e70e060344112813f15aa)) (q (ReplayFast.packedGroup 6 0x3a247c98fa313323d7a563d1a70e4a467a09fc499027d297e52f8247049e47a2561d0bf235246e48a891af029a5a1a55fcabf247a44cc1c391f8957f2afc893838122292afe1c1838923e51d36366874c957b053c0ad91268233046433d4ab98c8a4fd255bc0e90096053cb7893d8956b43ec39291089063461c39291c484df28fc96f92ef106209ba558c0e903a2213c428880b07ca04fa53dc03d01d229ea532c04b14c9292e525911a946b039c51a43db87e20f6c0d34a3f947e42fa556ca1f146928f60aa8a3c8e6b053c39a81ce95530e0c8654aa585ee1c9451f8a23221245c48a991a715470e0c48a4a1f81d6287a54fc3fb00c92a76126824504962a148eb4a9b812a4bf4962884d05f6579254bd06d0e4a41aa007c03d1016205c26f96a3001e50fa547ca8515012a364d2820d1513191c3b14a8586ee27aa540c247049e473a53dc49f26f929d614586be94e300f49be4a3fa1721c9486148318a3220c43928a3e94df432c39290e4944745ec3929192868f0d1c5114a6b893a27da137d2df04de4402532c04f009a444a52fd1d50492493a470c70111c1296e42c81fe94af0154129809094ab01249e14a538ada50da528c0392c51281e1278a0691430254b474691a13a4284450907c829b055c0aa814d21f91a2624f84688d031a4434486811cd526be02889ae949f293c07080e920b5293e82180e5230929365268a4f01ca037c8144a4fa09203648434a4d81c203a406d902e949736ac522d20507064862238d22f08e2489251fd185231643ec253826e947b056c0a790b294770144076809094735274b0f4a35a9d6539c84b436589660d92519c1d101c2036c8154a31a1ae40d483c837f219d28b61c194d086cb03d41b24a298d921b6c27f4a2382ae54cc1dc49a18e42268460c4a1f81ba421a50ec4ef2ead286e4268db6924f40ec886892721e928568b09071124e4792507c04920f5265e1468996873b012c1ce436586ca5bea506c025012111c60278470814705540514a0b82260522503c4a92c7d28169d580030165280616592c4915b21346e24831a18609bc884400982aa029c4068831001222b423249fb9346324a4fcc7b32e8927de02580390ffa20dc2e0856d1261171e0b285c693eb1b1c36b84fc93e7041c1ae876293df0a94beb49ed809e01348ba49eb93d627b4126823f23e927b64f591eb0486482a4f5c241049e092c8f749e5a08e0a8a468c15b1bf52276127985c857b091c15e423184a608c2419d835106622741f5402b829a0e0c9fb802a8e6f523c019401386661cda006c2c70019002e96885610016004c468453b896614ea050c05100ca028434584530065277ea4a935c93bb01443e349d989325ab24ebc0392c55275625d951093a35a6c4928762903b125c222850b277e1204455881c939b078c1708055096e4ba414f868b2d3d137607484dd0a96212c42688372756549cafe45af8aea03f42d74911aaca095c488457b811615ea4e4d1e324820d2487749c78bc2070a4e1d08722ee0b1c8c249bd985a181c61a49bb8eee1dcc3ba8cdc936f188c0e3498993122eca4d7c0ef012126ae02980550731269e02a8257012110660ad8418934b079c106498d8cae26324d1cc870c0e3212182c30505160a4482f4305860a414a4d0cc3f0a36307a4cfc24f02b652ba4ccc291132f192435f499381fa223a4c8c089011e0c724c7cd590aab1554688498da3b60a34831498996fe10045c649879aba30342008cb2862356cc107831105d9261650493a5142d2606317970692ff4ee46e0497d805e00c419e497b838a521406a4979811e022c2e043378e1e1f5ca4b83370eee337234cc64909461a624b5ccbb064231aa35fc6bf26f22eb235fcbc312d62f8c5cd89a3175a0fc45ea86bf0fe62f3c5ef85f328e610049ba8b8292e30cbc104496b8fd62f524b4c24b26f90cc6267833092b719dca5d41878676061c1ef494987561dc43ce49439896031a49dd37919ad24de37890ec9267612c5b44927851a58f2492c4b71243112c23741118bd60444097491581fe3842488c8c706de0cbc118490d806e038c9bd48e782a6126c2ba81008ab30e0c0eb93af0ab1238e37488ff2fba241a468d6c309b64652463c32b06dd0b3601c815501ce1ff2006c23f229e208c064800b001a0b3245cc1692d8922861c181388ae704142b98134911b143c067464f81b24ecc71a448984b20dba1a1c4ad2e310cde3848cc084f318ec1a583432f7a193a117c2513075029605280c681a710a40a39293045e1c6ca628489066e034c13c48878cc64b1a43fc2fb284921ee06297e10d7521de3d185f890d300dc01d803d0072432481984f5218d0fbe1f383f107f20fec4c389ed2926254c1f78a54852f1bac14b45cf8de6173a42ec4b30a691d26aac863687df00ec01c83ee8e3f250c9a3933c8e2b03cc18e45f9a5f65ec20f0c8d703c1173e01b803d098a17d4272435195c60d445028d15065b0cb4973435186a2269437a8037007600f401c83e9254e25544a9887111ae222414d835304d21d241908d1513b215a451985f32992061458e43ef91ae2224c18874906a50d4655b803b0072173c1868b371a2a5c141f7948b081628cc50283210fd611045b583a50eee0d4444392bd2536251c58e45cf966e173c3f58b6a8b9f173c54b8ab726a6) (q (ReplayFast.packedGroup 6 0x264e39a8afb2231047e1758aad2b660de405bc73500be44841278afa80df1eac1ec8583029a06e43d187b30f2615b400c83f907f6264c977811f17be4bc4a2887cd25de283c26982bf155a0de403780b7027240dc14690f8816f20fc44a83b7208a02dc84149938f261f341758aad2b660de4412c68700bf073c39a8851224a44b402f910a8cff1c846ef87a30f6614c46e880d7097245ac40d867e87b31f041ec87b125e119fe0a6879309a605ec4128993183a2a040e7824d0d0e213c1bc8aad130e41a401b85b686ff1c8425c916b0a6219fc40d8ddf1ba2035c0bd843106fd209682e911d21324354b7b93a712610dfe3d187b309a6072c9e68147155a0dfc5bb8c9686ff0dfc50088250fca261a412d0a317c61444933467f8e42377c29884b922d6206c33f843102f61e8c3d984d303964f340a38aad104a42048c491830a222d8233fc7211ba205ec6ef87a30f6614c426980d7097245ac40d843103964f340a38aad0cfe20961fd87cd8f4e0bec5ea8c068cff1ecc2b68a31007205544128a3310962134427886f275632644c387cd162a184411b94f315c62c3457b867f10152ab6175945328564c3c5568ca1806211ba64cd0572dee4252412d229241248d4027824f093a4df205bc839107a4eac41280b705f638d2500d24d20ea49c4856815b012a28021bfd05d246642641bf9226983b493c8a49273049630722dbd2730b6e499a4c9c1912182441499a91c513264642181d187240e417490e911d0606038460e4bd58be630d2540d09f15364182343c24b15f50c0e4f595b3150101be5ea806f06061a1ca134c97a112540c8254c95894e1a52326d55f0c992e6e7628eed1e7e3d1c4c98f5a938729bc4e1464b8c9635b251eca3d17353216bd08c850c12181c6df4c859b8e182c70b4c81990236f46a54c81ae12391a494d32f12520d02525ca4b21a131fe60c915e98df41bc3929076873756cca28839a9447288c8c74c679d9a3b743928ee698af435439290f2989703a406d90aa988f484c930872524b130fe0ad814f225130b606d80e1205930761c18afa9833455c3929166841f09641074be982aa438a5f3c7ab0fe92f8e851950320d12f3e51f940114452ad65078a3525de28fc55a918f2202467c1c18bce956b00e49778a0f146a2ad451180fd17c62b1c3928383236a1264a004be3a2fe223c8c54bdf9dda3d347628a6b1eb52f7678590231fd2223c7dc4bd99ea23cec3928f5a979f46bc8c78a3f237a127401c9400978b17d46a44bc3aa9a1caa5d6c6e50dd61afa506c3992d520cf41328a0c86db355433b8d14841f0db41074b9b993236a25c1cd6f0be635ca5bacb7524fd2dde5bb91c293b314244ec4b7f89d606b25bdc4c500392dde8d8851121112dd628890a896e712e427d436b86ba09741b54a7b804e4df453d84971ff52db61fd81ac965f158c9104af395624df45978af296d710649be824523a52d86821950321012d2e95a8ea495cf030c0d44aad8d8a555a51aca35155927261e7836e934342a491680dd16c1085e54985f5162d02ae8c39105211245e48c882c7042d026e4d08ae70156026c5a589c896cf462c8a69043113a205cb604b63851a45b25b0d141248e47fc854800d82a200325afc49d24fd01163668044954b5d4c5a74a478bc21802015cb4f033a27d200aca4f029a28fc977811f156a288c523802b002928b60a6948100ff4bbc5528a3f156a288c03f8a2d22fd2d76552807e96b75514a60814896ab012c89e4b4f8d8e1b5c27c49718d8e1b5c280436d86da0dc239bd5ad030e1cda1b6c97106d92d2e16791ec82331d7c3ae8118968f1f943f585be945f042c517476f8ede1dc43b68cdc801b0e1c0064a47947e2ad40258a4696873bf47a24b378c863d5c79e8f4b1dd63cd4a2b8577070e3372507c04b141d2cbe5588b0126f909be51f883104de158c8d691810e4a46a23edc4b52d3d1c7638e87db3151022604480850b892a5e01e8037152d2ca625a8920953b05945054a8f951e2a748e48249241520c641891b8964b009c76c8ecf02b611aa591c261135d02ae055809a963f2bb49459141248e2c041c193088577056c98342ad8d8e1b6415d42a185420ab43704b1d8d8e1b6415c4a3d8d0a19f46d2414d947a0532037d04d00de4232248c4af0921207601394571d4a3d3c7a5881d1d0526ae0f2820c84470e64ad989ab0446024258acb152e052c66392925e962b160c8ce4a45948a446a588d123246e0e248f84b018946127493a4a6f82aa29ba48aca3f22da454448a918e94df056c53749c382aa056c86f40cd95ee28fc8de89c3231e46bc8438b01155a45dc01c8157093a194c0664b0da13648d211cc39503d608e2584c3fb062e1102582c147157101fe85c807f22f52c068dd90870a2246ba57ec3e9174520360aa880c95f7056cadc4af7809e0134024908e95ab0fec5464a8984160dac5444a4f949e2b52579d281092e49e2507c04f141d2a8e85f919f231e45b4880915104962a8a0a6c14d215e054485d4abf86f2572c55f4aed809e012c89d4ae78e426352572c68517cd2b8e11d823713d52af65718abc951f2a745474ae3829e056c88c872522592a5e54b905895bb1c8432186a51c3d293e0738a4e95ab293c07580e320912b4601c803b006e40ca566d3a125ea1afa564c0270566) (ReplayFast.packedGroup 6 0x66416b40b7802a1c843fa84310f1202dc2c381650fbe1b14369989f050502de39080150fea188400a87210fea1e2421887df28ee1c7204dc33f041901fe425884d106e4eaca938134802b1f9400a4045820a57f200ac05f07e20fec21883f9033206840cf80cd0f561edc3c188d9002a17f42a487fb267e18741e581830dbe1b4c26787db038e3cac019806f0b165aa40f582ed0aaa01fa00ac05f0862066408f83f107f203340d08a4f033e1eac3db87830b7217bc2b68601002a1b2436886db18ce2f6427e8db7109622cc41b8931008a06f42c5866b08de0db42219013204e5bd480340459e263c143928ef4802b134c1f883fb149e1e0c2dc8793002a071c7958581028e162c18187632d522a5c022850300de0cf40f582ed00fe04fc04d8a23147e27b45e7815726f62d9c4498ac70e4a0af41c091c6813729bc0e7937d109a013c0268003275602d482a407f952e293c04d89890ae6270c0e7884d10a24eac2388a1505f60ba44e2937a802b047c1f88a4f0f0616e43c9856d037a15f42c192f1029a2b54434801506f22ae4237806f016e04fc03f8a2d039e013c0258003109a40e489a93ab2d8502de5278abf148a03ec0bc4015829a293c05b92ef122a2d7400a40cd80be0664066457985f62eca2b9d04916c64612297c7211bbd13ee3d093bc880b1c0c2de41f1aea607c21e5c61d07950af60ab82bc87df037c44643e582ba15ca1d0c6eb10fd0dfe1fd83a0844b012411242a7848e0a9a178c23d2a350ba62538b0085b3039c50f42c1847a5cc20d5c63503550ac6028840484df187c16c42398dde2f8211bc03b0d19049601c812484470384160421f8e021a8a0f2c78d0efd05d60838730816f209405b40a1906e24c202fc43b03ca066c0f28721044609bc02f82f10fea1f6451c405f83ca09bc54f82b103ca09bc07680510b7616e404887b30f56088c02f81750862071c0a385810b16050c21887830ada587c35c83f907f60fc411b80a10606319c5ec8155047102863a680a1043e0bb211cc23b0606319c01c81d3109611bc6aa88b3088608e41bf900d2d7e400211cd4f30a5e19dc80942378da20ba454682648447079402f81750e4215b4310857d0b0a160c2c387f517ce05343c985b90b761ecc218916b023e03b4b0f8a3b0d7208ec1fc83fb07e2019411184d307de5eec3a6831129ca08dc03f8ac2846f1c843fa87b30f2608dc63f839b0472073c62b813f10a227dc1f2913c846f08dc5338ab0846f2bb411b80e715e50fbe1f8823b029a0fbc36886dd18ce2f64176803904a213ec2978c1901fe2f72297c0e929e635540e8867710a20f9480344fb9e0a3ecc7b783491cb10fbe1f883f915725ee21cdc0e701d248b2181cab908dd0796181805f02ea4ef415881e502d227e4710872108620e6c1ecc3f926190e6e0b489f9038e18843fa8be70f260fe4bd8887701f62f721adc04f16a909be02f826e86070ac40f284fb145212d40b485c92bda1eac1fc887685e31fd43c4862108621f7a158c05f019b1c84066826f8862047a11cd14124d24a2c9238105111d08de8688b2f1495079e56c85f3162d079602f81a483734a249198725251d05e60a68aa3039e212c4268837275657f4493409b8136467a08fc1c30b0e072207cc52f067103360788dd080bf017c05481b7019a1e24a4e80d50fca51da066c7210fea017c0da87a30b761ecc2dc87930e422f9c0d78191015206dc028856d02ee06540be817b161200641fc80cd01f21d842bf854d2656047c527814d16522b4427d806f04de4ef40dc8303109e30742db8725163d047e5278793029a56cc0f289eb14ca047c418830307de30749be872516bd047e53289eb149e4ef485e82ed0f9a0e6c08f8993219a2aa485840f9949e0fe42cf80f90ec65d5427d826f277a0c0c60e8725157e1a1c92340f994522e6c07c93bd2d8e3c2c0378ab71fe90336390805f00a2206c3e3405f832205f402f409ba1d63f84833923d0562478202fc43100bd01be5428a8e80bf017c2c2858d0395017e9e6806f146a1c8402f875317ce1eac9958621293a46743ef86c50da615e42e49745011e125425a8ae3046e13e40ca8af7277a2a5c0bc883080bf017c9e6806f0e4205dc0ca817b07f21fd43de8621293a61e48ce97a303961f7c00c813d0b022c1485e85d90b925d14bf396a9047212545718a97019a4ef404d40cd95ee28d4066817993864df207cd3bd2019017e2dd87b30b7201bc0bb819502f603e402f80530366051c2c080190122079c17887bd293a2c542ec817904720d6c13242f1828e05ec1fc81790da21b749de82f1130e3fa20bcc17b160a05e21bfd01f201a142480041e782f60654514876302f20fe44be405f8b761ecc2dc8793279a15b40e5857d07f20fec02f814d0f2628d455a93bd039e0c0c60e884b0e4a31bc41b8a9b0d21017e1fc80f9154a13ec5148763141a0154048823b029a28d455a8ad508de25f41bc8afb00bd05e603c817702f20064019876303d6079c13241b99b6e073c0ad90e2823f00e40aa898726fa487c24e921680df12e4390856d103637448b585311bbe01d404280d70f561ecc3d1837f2d2618842c181b9029a0f6433f806f07360fe41fd811e87370534977918b21f642e45359182823f1e4c269811f0f26073c42693ab1932261c1bc839b016d)))) (q (q (ReplayFast.packedGroup 6 0x1eea0b9c0e304960a3c40a82e6825349ac8f0925120ce2664931410f86560dc2063c28f017503064f782a500525d0a055d821021e569a052c0f305420292030c12711f2574c75d88831d3500160308005004e11543d48019034e06a406080ab169e3114164867b10ae04ac008877f1f9e3d0c7e38efb07523c82060c027007a190c32380c10aaa02f47aa90171e5e19ec42b812702ba12840948f09061259f4b50857506f208ec7ff82350cd20ca2055c0650c46031a030c7a1000b001403080ab0b86030e0d38a2f08dd02ae0bd8005818605d44bf8005034e04ac03085e90156076a063c1c9038a104c51740c3800a01840d381a902e6031c92e925b233205740ba833f025a074c427889103b64ef406180f90f260f3c3f7923b2cc20ee41bc823b049628bc04892130a5e26420edc1a9034e0184ba6929d0c4228ba0bac061000a069c36981a8818f05cc00281a700c21dfc19f80f90f260f3c06391c3251a49340ae81d31096213c41b88912cc20ee41bc8241049e28bc901928f259e1a62063c061000a06a40b9877f01f20f3c3f787a30bd2179cba6833109a2554c06392e90b6e397a0b9c0050352069c03080bd018225ec5178413039203541bf841107260c3a055c71d02e900160be897f0156001419f817d00c203e43c983cf0f46470c946924d03a60574427889107720904123920325d2479a002c17d09fe02ac3bf806124ba496c8cc817703a6213c474877f1a6215742af925321d204bc986818f02ce001489890652476239c01b80e12e564954a829260815705f44bf817302fa01843d1833f23864a340ae81d30156213c3c983cf11220dfc92683b307720de41208247240655948f3417382ee0a040be806102e6134c06281ad025e052c27f87a30d2105ce0be806102e613fc6ba93bd0fde14c44c7928882e705f403084ff0796470c946815d03a6213c47481730fea1e4c2d993c7093649f4b63928282e7074c4288881109e23a40ae82810e420c6c91980e7099256041838071049a16cc6ae87110ae502ae19c856b1aea123c44d8de680c3188c0f686030b961aac2c1817d034e06a418c84e7145e05cc095812d01f20f3c030833103de14b426984cb255a2b9c711858d0a9e554c019867504ba4a640ed81e3012213e424a869d0dc602ac6bc82f706825ea472d40ab81f21e4c4c3961f063a268405597a90f9a4f5419b8e5a8a5b01940e184172aca10dc298898f134105ce3bf915b232e074c425884302e5139e0d484130bb21e6c26587c6863305f40d481a70d5602f418c812b01f20f3c0ba83310bd6080c296431982fa069c27383190352160c35587bf03da03e43ec8a2f2c3e070c21a8a2f2c3e172c21b80610a6228d44c7915f215248b48dc9287228226846988a630092211cab285a316d5139e0be86ab09cd104618684110f3518860d48065034e104c2ec81c309a24c34beb83bb0881160e35587d283db07b4355862283db07b4311452f882e26da0f6c6db034e19fc0d4860301f21fbc0f6812b079e04b419881ef0a5e132c9568ae7017e16343ab854f2aa630bc01986752d1a078cbdd84f90ce61b8c2c1844105ee35741a0cc3b0c42258c47f83411ab1160e1ff87cd0b0507b63ed81a701f21fbc0d4852f09964ab405f81110ea21d5c2a8854f011a059c3dd80330d8a07b422047db863214ba3ecc37f07aa1eb43d298628f8f1344beb46c587fe1f1c6ae467f8c46104c36d81a9034e139c2ec84cb09a20194beb86c50385176620981a9034e17ac3ab85510a9e0f0c08883bb118e4054220825103c603cc01980bf0bb1139e20981a9034e1f4c3cd830d054a587c273867e8fa71fbc07c47cd92c62424bc48d548b07160c6ae47c78efe10146ac47ab8af611023d1cd490be634c23cdc441078a1fd23c4cabd26f91dfe63283e917551cc615284408e3b0f3c07c46db82fa188a369d30d25391b460428538891f123c6f846c9805a04ba362c4410d470eec9864699a2ca4a348a39283020a54f2348d1c320ea1a36b9494ac8d0f12cc280467fa61a070a310c9bb0f9d176603297d7038613440b0811101225cdc19845bd80ca070a2dbc7810a2d167e08395688b1b06a406192ad0eae1d443fa89d50f7507b63ab8761124a4e3419a81ed0af516160af8a068b0726ec3e9457f896612b4229457d87d2317a198c36f2ac61d8419885ea8ae71dacaa7879a8aab0f749de452f9a6217dc6884061987e0184882452d8a9e00ca293c52d0a4e0242281c2490d3113fe9938d5c899338fc07393a288bf1e3422f447186920a345c4446f881a071a221c02709be136474b43dd804e1154062897087972f146884373897a12e43a0436d89725c6219ec4b516e50c0e01384a3092e4012174c4db137d0b5e56c8b3508c62a4a15ec4db07b907ae2f08372839f17f43d0401587e21fbc00a8d58819b009c22a96311eb2404474f96e91e21017e27f84c9300d005621e805f0332005406687210e9e190c363805f2ea607ac70f81272c6210ec013803d0eaa1b5c3ae875f039e161c2c195f9157a0fe4037937c83d71ecc35241cf8bda060e1418600827f4abc71a40158e4204fc3fa8015097a5d1404596030d5905e619c81d51af905362228497090504fe3d98014823f22cc24140b7a5d20ff41bb4015802a14bc05b801500be1c843fa86010862) (q (ReplayFast.packedGroup 6 0x4c42217c19f001f17bc0058175001e10bc36881a2885f10bc00581750e760bdc3af83712be658e433a87f10c86323462c8c8e885f1e2c00581750ebe0dc4af996390fe221dc34e89fd0f45003e00587f10db6002c0ba81a10cb610f400740b99e9e4064c6a400f80161d7c19286d90d8e0adc34e8877004e115436b86c709fa1e2c3f887a315ae26745998a9106d227f2005c00b02ce21a400780b915b50b0e79993a126821afa05cc00f0016066c36c875f07c61fc43da82c32c4602e40138fcf1fa63d947ed855d2cc50b0e36c819b2c461b1c937400f8016003c0ce9623033e0ab43da843f05860f141e0846d085d0f0608583c0885f0bbc34c82c90b1a14b21e0c7550eba014c5178697055214ba1b0ce8508ae3a1a05cc3cf0efd003e005962302ce1fc401384550c86191c322800f03220434bf4833f078256d41b08b4f031e0b5c3d08033277a024c8058f731d363f4c7c484db01710d860058193001f002c3f8802708aa1b5c363800f09fa10bc9c081a906c216be986846d277a009c7aa900b1e5e3a6c26d96ec885f002cb11800f0f6a1fc40cf82b1024e0ab436c875f07c61e2c1e782c30fde10fc3bf8b390fa61f62158c2ad0dc6009a007c7f1004e11541588f531e9e003c5a796091ea90ac63c5800b2c461fc4013803d08aa049c3da800f169e4e049de90171ee640840ae82490c922ccc9be400f833a002e0138779001610bc34887b50ece3d4c761871d1eaa3d6425085af0206147c1588e831e6a3a94b10824301b2003a2d7c0271ea612843c982ef1dd60b242d78f4a8ecf1a4421d81ad0d221fc4217876710fe0f743e64767801610bc3bc810305de0b242c687b51a02049c013803d05864fa49be4691887e1ed4348842f032e009c22a86d90d8e066415c887f15991a860138e8f1eca265c7ed4691887e1de4005842f024e06643da8197004e00f436c86c7057221fc564869105861a841778699059216349be46e9824e3ce40718e828a5b4fa4013803d08aa2b34219c12726f910be00587790fe21e4c3b3842f0a5a069407a9381024e009c22a8643277a53cc0f38c450232058c28f82e506520aa4013803d1a021634a70855d273d10be3f8843303460b0c1e283f1085e51bc3f289870dd11d9e3c987c7004d10ce3f887930db21d7c36381a107c61f141e795d524de1dfa005c7f1004e11543c5800b169e10cc3e68767088635f4417c55d0ac63b7a3e6c02705ae1e843c9882f01f64ef43e690168f634ef4296400b8fe2002c2194439948e065c11a400b879e009c22a86d70d8e06640cb84fd0016594c16b87b10efd060e01384550dae1b1c0c144338fe21e4c36c875f11020f3c21c83c508660f8c3f286e90f8a261c186877e8177009cb1d80bb1e5122063c592d910ee1ed4161961d0fe22ce43d1487f8c8e53ea43bc1271e9e03ac79c4869879e5fa2423c02715162b3c2318b028b1b16340134825804e00f4403937d27563d3c78a96e11d05205601384551e864c4474796ed1e411f6e30b8a2e8fb3009c01e81d926fa213433f93ab1d123e6c0a28f1a8fa73d0c0ae8fce80171e2c3c980271f9e3f2c747800b1da51f369688ee08f8f3d4c76196191e291f160138fcf1da6586479047a38ef21e4c013803d26f64df44758f530e3a4f1a362cf3504823cf234ec6c5238209147b0446d88da1a720afc15f123a3d4a3cdc04f00923ad23c5c027093e12848044779ac8e593a3b3c793004e405c8058ee100163a6a38ec02708aa4ea2374c793004e3f9c76a96191e451b8e7998f431d0626647ac46db82ea1b4e8b1881b0a451b462788c4082bf057c0ae8f3c8d8b47047c7469d9ea6054c7754699809a012c7784691ac3a0934122941f2cb63dd233fc245047e3d72334c33903aa33ea326c653160d18861dd88c68bd70ce459a86791675171e36786c70b8d179e03d807918350e6679a8eeb0022009c01e95f9101221aca2b82f082a30e6479e81511dd50e660a7815b1ded08be11783988bb3056c2ec45c78b0e171a2ecc15102be440a2e3c3730b8d16ee24c848128b614822dbc4ad0b6116ce046808f07ad16c627895d68b07160c90845a38fba11022c6c49709423ff22c1cb1924ad0e061c08b11225e0e1c8fb45798af230522b9cb4b1e710b5638882d48ad71444a744383849e09248e8438196220e0c1c091108a77199494b415782ae056c5f44157a322055c860452f970a1652296c0271dc23cbcb0c90168a3b0ce40ea8ad315ae132228bcb750a12143c8524513828e104c0e541fd851a07f227cc51d094a13e227fd0810e4a423227cc49f094e49ea27bc5bb0b720242214c147038e051c214989a825304a44c6898889cf0aa411a44d18672075461444c9894a4c12261c4a50b61010637e8040853707e4378829a87530ea4c5e42ab8ef20aaa247caef15d6466a211c71104d24a7a208c40d03990f2e372864c866f1dd419b43b38dea4aea19bc777066d0ea6401896519bd0a6637582fb04d20a621bfca2f038d0d060b19546866f1dac670407d898a01f218ec8e90b610c661168516861f130c3749348843f087c68a40598f8a108c86980590f1507360c681cd0ecd0c1e28d8512854b037cbda40dd881a5242006c0dd00190a8601c947909ed08d6013845513e9081e12d820683db023436841db8e7e14ea0bac74f0eaa) (ReplayFast.packedGroup 6 0x73e013800f00161ecc037801505ae1e4c10581cf1d863cf47a18563068d073e00a819b05ae003c013845500161ecc03787e5028211041ff963904162d3c31a897109a61e4c01e86430c8e19140938175188a069c081827f0422015401981cf01f653cc9ac87730e1224e44b184a31226261432e82bb2a4a3b3a13fc12700de1a6413f42d78336005400586d90ebe1b1c32382d70c5e13c415c800f08420dbc10487ef1035108600587b3002a003c36c86c703360b5c27882b90c8e083403782b108424c34217848d81760aa4afc442f85520c0a210c19b05ae13c400a86e9001e002c3d9806f0c8e1b6436382b9041a58e415881750c5e17bc22087e507fe0504128827e871f1d543ae860313f62cf400c427f804e00f463e827f19150b5e0cd8015004e11543af82d7071e00ac1b8438f85ae066c11a838f018a21fa1c7c015004e11543af802b06e90b5e0cd82350c8e0b5c062820c85af003c00a819b071e58e416b438f804e115401542d7801e002c3d9806f0d8e1b3c3a08631002a17bc3c984410fca0ffc0a08251191e009c22a963110ee00f470f82bb05ad09463218a0310322822105c6d90d8e0ad401384551fa63e7c8108f731c3229d20cdc7f1071e00540cd800b0f6e1fc43d98793004e00f422a875f0c8e21dcb18820b04a20cfc1b784212efe0824b0e8079085e1e840d493bd11f23d547db9621057510be013803d00ca1e84b1093bd1eaa0aec7db442190ee0a0458e818f27024ef47aa8f9f1f6e388464f830b02b6529a128c20b00161ecc01384552c6221dc0cd87b70fe200f4037930d08421e849de8f552d423c22105c00b0f6600540cd87b70fe21d7c3238371085e0834105940b04a20a0458e802708aa1d7c1b8806f2c6221dc01e81a70f42040c9de81510d323e7c7109322885f00543af800b0f6e0dc43f896390a05066e3f8819b071f1fbc29842c98ebe0dbc34e8ac9261a1a8432b87250199066e00587b3002a1edc3f886d70db21b1c323819b0326067430082b90592082499f897885931d7c3a7875d0eaa17b4af4802708aa58c443b803d06de1a74158930d02a257e49be41eb804e00f4217419b802a1d7c00587b706e21fc43aa875d0c8e19143a7860103360834105940b163a02f44bc81890232161c2f6419b801600543db87f1004e11543d9875f06e201bcb1886c70d9e1d0443b86d9056a0b242dc81eb017205d40cd41eb8c0200541c781eb0345066e43b8027007a190c3228065091a066a281c02718fa62fc63842c99a860e3c03280b902ea0b22203d3411e650ee6145828f1d090e3e32386450c0206240d141958032069a04dd30d145e06ec2c44015887a1fc404d800b002a0e3a05dc12702a214b204dc0bb0016026c25c87f1080e00546a185c102ca065427d438f871e026a0cac02708aa25c40ca8c45023102ee20386430c8a002c00a8d63004e00f47aa8fff024e013c24b87b70f663edc69a90208137026c20387f10016009c22a8b4f002a350c27d409b8176009c22a963110ee101c3218645001600546b18793007a191c7aa8fff1f3e3884810804f049a1edc7db815b26f6140cafb88931ee60a0404d83b8880f067c20340158b6a0052203c43d03421ba432186450016101c31780151ac61ecc18184b9001e009c22a8647082a0fec037820d159a05d42e081652bf214b2261c7550eba1d6c323874f1cea2a22217c17526f902e63af83250171101e21e802708aa1b5c3638283034221dc05d86430c8a002c0078631002a358c323841507f601bc1068acd080e013c8028e6727d62a52203c17505df009c22a963114e10b5e7d88f8f0e4a3eea164c6430c8a358c013803d03371e6c9be417582aa056c76740bb8f66002a007c7b70017009c22a86470c8a1fc4005817502be003c0cd810d11f202ec177852305922d3c16b818f031219ec52693bd01263d548058e9b276e5b0a177c75f011609741b797e88593066c0c9800e8337003c00581750fe21d7c05d83712be658e44ff80188177003c00587f1033205d4369802708aa2d3c16b8018801f003c3f8800b0db5003e0079381001605d43f8802708aa191c3c58b4f033623242588345017606a49de94d31eaa3edc7b9812711a1066e3f88027001e11545a782d72702002c0af879310ee02ec9de90171eaa402c3f281d9000a213c2b688e9098502ee05d83f9001e1fc40138455169e06949c085ae81771fc4007802708aa2d3c9c0879303361ec2007c00b02be05d4013803d0ebe003c21780bb0a460b44368808b0476095c12e86e906de4c3409782ef0d3203ec164858d26f620f42968eeb080e3d4a296ca71004d0d163cd89e7118502ee36c875f085e0f8c007800b02be05d43f88647033a02ec3a3836f0efe205205dc7f10016003c2178345033a05d439d95d902be594c095869713ce14b403486c513ce0a0436c875f07c6076442687e5086e0c349d594f9130e02ec748452d801605d41a288c909621cecaec800f085e0674b29812b0d2e279c46182810f16057c013852d1e9e3a0c072962e8a5b002c0ba8345119212c439d95d9001e10bc0ce965302561a5c4f388c3004e057c01e812714f5115e120823f1f1d0d16005842f10ee1e2c007815f02ea1fc401384550db21d7c36386470056067415c874706de1a74412899d152227f48ec935b068a))) (q (ReplayFast.packedGroup 6 0x64c057815f0d3a0a0c02684410fd20ffc0a089391a2902be00586430d8e1b640ce82b903261b5cb4c84b11a020abc14180af08d90abe3238747057628641dd82af048a1dfc7c942af8efe3d92141c78b0dd2209213fc6d90d8e0ad401384550585073e0cf80c682e71d7c323827f0419031e06380b3039e1b1c36781730e820dcc14185b1017d073e06382830166002c0a282af001602cc0638283028a05ac16b81cf0872068a16bc4b90b91073e36c86c705060ad4063800b01661fd43ee8d41032e073c2de42af90fe2c7405e81971a820462141c64705060fec64d428382e602cc063843b034257a4181800b004e115436786d90d8e1a7415b8acd05061d042e3848c850710c4005802708aa1b5c36387f5055e377c14142c9ac0207ac45e8dce855f002c36785bf2b2e18020b9c0b30016031c25e947f1835055e38e81951eb105162d187f481f358e45b840c7801602cc06387a901f1031e059802708aa191c06381a10dd2051415483fb07f210ec1068acd00de055cafc81bd0f35055e2c681ea828b002c36786c70e82060c0a1c61f0fe9031e059800b14861e2c0c185e10342196c527877908761a740058d7515ae2092059c6330c6217fc3c5800b004e190c0a280b3033e064c0638129087e050c7a78e8305623c547ac84db26c6025c51e82812985050e0af81290f161d7c09381d9109a10dc442881502864d8c1b7930d0386279c10582af1049050e1409653067e0faa094c00b13e1033635187da81370ac4013845526221f4c04d8a9502ad031e059819f0f52064c0a285ff00161c3406380cd1d063d0c78a8add1e7205cc79e40cd82be1b6436382b910ee1e2c0ec884d2756050c066977f13d620940268e871eee0b9c78c40cd82be1b1c36787410db20ae443b878b0c8e4c34106806f019a2094164898a818f1b1c367870d0e821b6415c802708aa588c5648acd0336189c3f58435038e147c98682ed067e188409481d3109a4eac42c80c706c103363c5800b08da0334412844f16a10aee33f88dd1ebd02ce0a280bf087a02ca157c00b004e01347c68f791eba2d5c7c340b383321de40a2878b004e1154323887707f20fec106843b0e1a1fcc34e8acd04ca0abc0ec80031cc64f9c42693ab016a02cc146935a855f009c0ca90111dca3a7c1748f30832b002c32196150329051600580270ebe190c32381a1033a0514b2494d306ea1fcc21f963910b6406c7ac8ee5024e158405141458bfe06840ce81970c4e1ea4005875f0c8e1c343f9814500ca0abc1b8820d2c72216c72b8c5c855f10d40e4414590ee06743bc819703421e2c36c86c7050202f415a867b0232591407d8329028a0abc0dd8440855f06740d095d5067e0abc15d961710663b0a15dc027007a4df4ade804d1d910abe7a195bd1da5051643b87790f16009c01e81452c424df213fc87f06e10996013803d0865066e11a800b004e1154321931101363f6c51e8da6832b002c321974e828b15cc3bc878b00162b7438e848f1e7102ee36b86d9015f215c0de80ae81730abc42340618ebe0dc4b298235004e11547c98ed31eca3a3c98884711f4d00562ae839c801f20bc013400b8016066c0308075001e1cfc31a8dd0801f066c007875f002a02e41b793630502191ca69800b0f66018402a820b00ae0c0c023805300a202ec40e40b98336003c00587b300c20154105805700a60544b0880b90606082c0a88f3d07323cca05cc0570606009c01e804700a600449be409b804e3d943248fda80c3002c3d9800f03360054013803d08aa1b5c3af86c70c8e1fc405c8169013605141b794d304b24d8c2808599050258c43d081a9277a23e47aa90211f6e3aec0308a4d02b6093c52a414580161fc40cd81950336026c05c800b0f4258443f887b3001e009c22a8b4f2c6200f498693bd00223d547848a5f2d41026e00580b902d21fc43d9800f033600543c9802708aa1b643af819307c606740a2836f09ae09649b186970b32279c077963109ee1e7c04d834516de1f9421b830d130e2d0a111d37d0417082c12782431ef1082e7dd82411f19051605c800b261a066c3f8819d028a065607b873f1ba1055e0138fdb1d1e3c842518222828b066c0078b6f27321a64b08800b0f664fa40a88011002a0bbc1584143804e3f2c74781451e4102e600a81950336002c00a80b9035613c405fc019034502e6007819b14da0054b1c875f0fe2002c3d9802708aa1d5436c86c70c86191cb1880b9169e1e840d3870b035a1554081828125c63dcc0ab8f890022150a05cc02708aa1b5c36380b909fa003c0cd8a6d002a58e43af83250fe21f9405f85fd039e19ec07d81430282268c3118f571dc6049cade40b980161ecc01384552c62003c0cd8a6d002a58e43f887930eaa1d743af86470c8a1d3c30081890bda57a41a287ef0ebe0c94013803d31aa02e47d88f6d024e091c15d41cf817e065c08c419b802a1d7c0cd82d7001e073c1b8836f004e115432383dd188a04ac10480790cf5073e0cd82d70c8e09fc16b802708aa066c4b881cf031e4e0400587b3169e18d400a86c70db20ad410587a7080e003c0e782d70336009c22a8b4f12e203d40058015188a215c3d9820b031e4e0403786350c865ec4a7996ef04ca084422087e507fe050449c84a30919073e16b819b0c8e073c13fc3dd0419) (q (ReplayFast.packedGroup 6 0x1bc23a80af01463d6480d9011024e157426c8d7f1b02360c5438d850eda1c0432a890f122624144a2978911a260ba057c0070dae190c322931b092501be003802708aa2d3c030800b0c861a943d080a31eb2406c808900500de15740ae84d9088a15b4ae040a38016065422785f70be6364a037c02708aa58c40038b4f0c863d6480d9011200a049c2ae84d9088a36046bd846508fa226446684f880c3018431682a9000e407400586430d4a408480b87550eba16547ff856f119d0186003800b0c861a9481087eb02823d5480b815d004e12840078455169e18dc227860300de3c24030804b08ea099434082431aee39a2037c007261a0cfc09380cd1f6e581c4cf4061800e002c32186a520421d543ae859b13c65892007c00b0c861a94013877900c2003c0ca901b00de18b481282a9200a026c222856f09a6570204dd0250dae1d7400385e520361d542ca90050ade35ec2fa8de480df002c32186a5000e018400781951dca055c093802708aa2d3c31b90110c0613646bf8d851b0618640b880a280c3002c32186a5000e009c80b90211dc215840ca402b80a6015c00585e7078e211c716802b0011001e0038061001601dc03d85c900dd023e03a807b0a7101be00380610016179c02b80530c860f1c57f85eb1c590186003805700a6002c3aa875d0bfe189c59e8787017100ae56f844f16b100261e3800b0bce015c029864316162d4c5b282151c59001e015875500c202cc00586cf0012001c0ce806e80131cfc004406180c2001c01580b30016009c01e87550eba1b6436386470dd2067c0c982b900de3124047809b2c46082410692e90882057c11d812b0d2e0aa41818595118606ec40594ff109e076459b409b8db21b1c15c800b15921a841dc833903aa2f02047c06100de002c521406f8ebe1d3c3ae802b0eaa001c0c985ed016608d43004061833a001e03080bf087a001a030c0b3000e191ca6981a100c258e43af83750175018621f8006801351ec3fa4007804e00f436c86c700c2002403782b90dd205cc13f8ac90d420ee435f80070946270405786490e423a14763830b02aa21f450295f6800f0ee40138f751dca3a7c1918245000e05544eb84612a5901be004802b01661d543ae86d90ebe1d3c0378173032e23c42f6860080df01843a7806f0ebe002401580b30eaa1b3c3ae86c7032e17b404796390db21b1c15a875f06e2002c013845522e6216c7d18fdb1eea0a0c145898280df1d7c3a7875d00561d540cb85ed00c202cc36786c700de023e3a084f10c0101be01587550166002c36784350fbe1fd2004c02b0166023c21d869d03420184037802708aa2b3437481990dae1d74c67800b0c02134c27383031aea05d40138b2508d60b24a8780092081023e323806f041a0cfc03080b72c3a130c21d81a10dd2066436b802b0eba633c059800b0c0251fc269815f09ce0c0c461808f1e2a3b0c7a9871d0249023e0058d7514a22c92037c43b0342066436b802b0eba633c363806101661d5436c875b0e9e0a041fe82b715120ddc03786e90016009c22a860128fe134c0af84e70606230c4a593e70289018601580b30bde002c32386451486023c3d480f9034606243af86470db21b1c15c874706ea068c00586430d4a1c84013803d01360184b1c869d0fd211041c7814107fe3d5c7d0900f060a09440ba849f2bed03e6047802b01661d543ae86d90ebe191c3a781970bda03e43a388f10c0103e6047875f06ea00ac3d4800b148602cc04d9639016602ee0058b7081371b6436382b510ee002c013803d08aa190c2f196990ef20abc2588d7515ae29ec6d9408f8016290c01580b30dae1d74c6781828057023c01582d105520c0c1a280b30016073c04d8c49033a064c0af873f01f24d8c140830d0a6248c405d84d3041600444a5852d1d0503e604780b30056073c04d819d05a2067c15881270ebe0dbc0058c4902be0aa41818345004e00f49868b6f0445026e0e7808f00560b441548303068a002c20a8a6d087a1cfcb1c885b1eb23eec7ba8127048e07aa015c19b011e02cc005802708aa073c07c802b01364d8c18d81430c01026e01384550166023c0cd87a9039e03e40158193033a04a400589e9007a0ac4093809b2bd216fc1a2858716de0544111d3990445026e156875f06de1dfc7ed838301350a0e7ed8f591f763dd47728f31024e05d412382a081f3002c3af8a6d06e203e20e7c43f011d066e21e808e828b3a0c7408e7d024e2032063c0f709721ada057c00b0c861afc10a8ae517c9023e06380b30016009c22a86cf0dae1b1c0c9808f189216fc719802b06e61804c6687f4811f031c0ce86e9039e1b6436382b903261ea405985ef0016009c01e86470c8a02bc0cd82a90b1a0a0c0af81450e420aec106820925d20cfc095808f0476230c0198697100e024cb8c93ab09a602d474c8e9f0b0a3a2a15dc6d90d8e0ae4013803d08aa2b2434e86a107721afc991804f0cb10a0e2f780b3018e073c0ce87a9032602bc0cd86e92c4609fc5648c9f055234042c68193033a14b423686a30781066e005802708aa1b3c363802b0e82051436386cf0e821b6415c962304fe2b240cd8c9f07720aec141815d131e402215dc00b0c8601344d689a917a226c2057c00b0c861a9439c86d90d8e067415c86470e8e002c32186a50cea) (ReplayFast.packedGroup 6 0x3f42b181228417062431b42038dea537c439829483eb014c8d541eb83d6082c5e041eb840631f40ed8dfd03d630a43f48df912b237d20edc1eb18525d2c38881db040631f41068deb03ea18741058de717821dd4673420d9a62080c0bd8c7d03b607ac61487112e96082c5e0826907d210349bc92e707e2334c18f877708021f5c8ac8fbd0ba1082e4628d3084070cb469841db8c06076c0fac4111a6107ae9bb8d3083b737ac3048db4824b1e0c09240c39b16030c6b886151b12180c0ed8d8f0dce39346bd41db8fe6362a061cd8b1a1a060c06141d988021ddcc6141cf8f1e08ba0d0d7690bf615441e1812f176d067e31d86850d85018619780608337336471a41958e0a4d520c5c2d92f69030e9bc83f102f6030a0a9c15301fa24c42af952a83131fcc01541798afa2e92037cc75038d00ae3f5802a80c3080c1b7402b805601842fd81831a9d00ae030802b02f217bc20981890e5a2554489806f031506262fd85ff1b3237cc6e48d5f1c8d05e69bc802b80c2060c2fd85ff1a1e17bc2fd86e70312065430b819b082e3cac7f2872d12aa23fc3818d210a36602c33a802b0fe205e20cdc72d129a4a6c05b41958312062e2f7872d129a4a6c2fd8d3d267a34820c4c5fb1aa5060e2ff862701b901be30b85130792051c3c8980f01521d842a68597074611d4108822d27f23452030c5ff0bde189c06e80611ad61fc45f58d37017634a2030c5ef0bfe189c06e818903061fc4373806f1b2a01843598d24831317bc2ff86270c6603743f8818b032a105c0c441959a361cb44aa88c111fe30546968d9b0b9e1b9c28d8c9126de602c2168bf9049a0bfc22e880f102e4eac42681d3236e29f46b685ab1015062e2ff86271a7603760bd846f07e210340c580dd30d9062668d8d2d0a361c143738d6d043e349c726872d1a8e180c4aa8f2b1fca23fc01586753015060e69d8d951a3905e610f8d5082eb181472641738e06605a0b8cd0b1a3216946864007800e0d02052c0070149057e00389f282af001c2cf40ab800e02aa0a8c0072a8d05160038b5a8287001c4e64141800e2742098c0070bf104a6003829e824f001c1364125800e1fea08fc0070aa504660039696822b001cadf4103800e551207cc0070229033e00392fa819b001c37040bf800e1d8a05dc609075102e6304853726fd02de658935d1815018637380608167111424140af92025bfa051c227054d026e7028bc7089230aa037cd1b25523422030cd6d255234aa015c78d0b3a1c5c35c402789624e3a011c14f0ab1008607b81da803318bc62440118bea4cc49b884c50e8a5edc2e9400f82ba0c22005c9ab062100262588408800f002c3218009001e015402b85e7000e515c59d4007801e002c00486430bd6002c00785e700ae0c0c029801100ea0154023807b0012001c013803d08aa1b5c8108f1100de053cb3a832926f9005608f87fc801f0024003800b004e11540078015169e12e47198007002a009c22a8c45001e2d3c25c8009001617240b280190231005600480150016190c33440158042003c004800b28ee51fc00a80232e0e4042011c00b004e13640bc4021800e003c004800b0c8651fc00a866920410056005923e801f002400586430cd2003c0038009004e00f4363864320423d6480d8127094215740ae8df515ae1e846f593bd0aaa17d43d38015260a11ac2b6894120090056323823b03ea08247ba400f800e002c0138455001e290c5a7400f8016290c003800909f60024005800702f21e2c32186451eaa405c805812702ba003cb6784b126e615b49b596991f12115c28e400f800e00247aa901702ba049c184800900160ce40ea8007004e37d422c8f55202e05747ff884909b63a6c4f18103270220146f5400980161d543ae800f0136002431480a28013002c2f3805700a60f1c05780090a5201844238e2d0bee008c010800b0df22bd433c8ae0801302bc003800b0bce015c02a8053004e11543aa86cf005600244b88329002a065456f855d29c224ca00ac3030022009c01e901b1e22005480240af878e002c2f3805700aa014c003864320423e247ff89e30c99026e005800f0eaa1d7404d862b01472cf43c3409b800e009c22a8b4f0016179c02b830300a6004402a803d078e211c4f180610886136419490091ff60054781406180ae014c00585e7078e211c71680550c862a8454c80610b4a5382037c05100ae001c0138455169e002c2f390111d7e13647378a82801f003c31a800f0c8619140988007004e11545a7806f0e1a026c05786d70eba17943f980a2815f1b5c3ae80070bca009c22a8b4f2022401481284d90a122e0a04dc62b001d01be003800f0c8619147aa812700de18ac0988007203a4084013900b093e1b3c3638fff088a142404d87210e8214842dd88cb0ca6207c7c4923113ce0afc0678eba8137001c80585092042009c22a8b4f0b42002c321809b147a58542318dd7186e374a04dc027088a002c5f585bb0cf23752037c027000e402c24f800b007a190c9c984bd1f3e5a6460d8fb704ae3e240268418801f1fcc00740618016190cb09400f80de0aa4037862d00c2003c003802708aa1b5c363864501361494622818f10ae4a7204dc6d70eba001c2f2800b0c861a9401380a32036157404d406f80c2002c32186a5000e009c22a8b4f2c62))))) (q (q (q (ReplayFast.packedGroup 6 0x146402380250eea4dc44b188ff0e4e1cac489807705f601e402b8b690d0a2d3202bc025008e015c028847d0ef60b1c853407980a61fc4008862d00461b9c3818519008e00943ba937112c623fc39386750e560bdc02b80550ce219bc3ab86d50d4e01e415a89b280f3008c37387030022146402380250eea4dc44b188ff0e560bdc4af88012ebe0f9c3e188f1133617cc4ca407780a61fc4008862d00461b9c3818519008e00943ba937112c623fc39386751226015c02a89e12946276c3388757139e1a9c43089d2804b00941748a5c808f00940118603008e181ca58817b14b9011e02382e914c1014e1748a68804b015c02980250b2e0ba43f14025804a185c0bd8a68804b014402981c307fe105c2098617002201d403d853900ae009422f861d0046079c03b8777162e2acc01194a10a82076a03bca21145628dc512877328b1011e3018d68804701dc0118011008e18b403c8d69166101e6011804700222b2c2948b790c5a015c02986350b2e2c4c2e58605044501de008807500f614d43f9804680471fac3f48022808f004403a807b169214e43f0822c8047023c008c0110046011c0fa8b4100ee1f9430f8b2d158a1b9c3018e4d15e901de0088b49002207d43fa80231682085c03b860300f223640b681e705d2089c4798b1680f3008c301801103ea2d0438183ff0faa257c40087f5042e01dc0f3872c80ef01dc01280790bfa43fc265817d28d60b643b08431176e044410489c8842f180c10b829528c20ffc16cc17d11b10a564af880103d66374549421785d2180c10b8227050b257c400872c844f1b9c028805328c20ffc0e1816d0bae29820fac04700221fbc19c418b80aa01446e54047844e0046011829505da1fc417a8011008e062c1838ac48317180c9c1896312261dcca5182e6808f180c373938312c223ec4b188ff122618ac023805100a607d4a518bb9305e19f4be7896f08f617649fe818b2b1d07d63f881f48023008c14a82ed0fe20bd431586270c060b64008828485b301e414a865100460bb43f8807b05ea1c8435686e70c064e0c4b088fb12c623fc48987730c56011c028805306062ee4c17867d2f9e17643cc958f05ee0b64177849b0c262aac4ba850b12d213fa177c04700a225dc557847912d2142c84642858dce4e0c4b088fb12c623fc489895f0ee6011c028805327220a145508a8312da2ee4c17867d2f9e11e42ec93fd0f320b649824285a706257c9c88af52706257c9c886e712c223ec4b188ff12261c243b9804700a2014cc17867d2f9e5d7c2ec93fd0f32563c17b82d9126a0bbc264986f050a259a17ac023052a0bb417a86032706257c9c887f315e10bd63f982f486072cb43098b0e85eb185459342ed8fe21fac01182ed0c2e2c4a176c29516fa1fcc5bc8af9287a2b2a14ac7f1052a2aec38c8acb158a1dac01182e78c062a9ca2f8615155d0a5614a8ae9052a008c3f98b650c061b9c726861516410a560118719052a0bb438786270c06015c02a87f10fe62fac1738a410eee1f3c4b188ff05ea19d4b9a81f5161d0bd6373982d30160bdc55082ef13660e844f08a7704ee1c6ca0742ef87f6541a173c05700aa01e403d82e685db1fc45be429580ae015403c807b0f261fcc14a82e78d5e603215ac3fb11e10a5638c805700aa0a5433a8671056a1da43ab860301065da4530945f14b10ad60418a7e852b185c38c860300ae015415a86730dfe0b9c3b8829505d310340bd88d885cf1e4c5248a27066e0b9a15ac60301060ad2173c7cf12c223ec4ae8a24856b1da414aca7f14ba1c3c3e7896111f6257452c422396620bd457c41f595ea218430a8b2c8047008c20d97a28047014402982ed05de131c01181f50c0a0c0c5a441f580462d240118aff05de0bb4304802300ee015c02a805300f607d411185ef0b9227e43c187b72e6a2cf429e87610d6a0e7c3bb8773146d088e028805705da0bbc01185cb03ce0b9a011c2ef05da131c02b805500a2014c182830b03ea5cb42d0863105ce17cc57c897315ea18243b58cdf052a0d3c4b0895f1896053c9e488fb26a21e743cc85db0cea151cb9a802315d2088c17482b523f90c2e02b805116264d4c06185ff05ce17cc567430585de0bb4302830515f21fcc72686e716f10c1630484c700a2014c181d33d0a8a257c9a885db02da0712177c05100a635a40e2817b14c10bb655982ed155e24642fd807700f61fc4be342ed80ae2b2c02a80530fe62b0437382ed15565cb40fa8ac50b421dac55385f3286a30dc33a973515750bb64308aa685d3015402886532126142c90042e78a2e356a16bc1a926c206b2168c3f90c410b261f680be85870ce43f987eb194e0b0c6448beb0dce4ca463b42c394220ce42fd86ab18d10aee015863685731bcc5bd42b7924a057a0dac10b02925cfc0da412393ca048a15ac241070e0e2a158d2e500890abe2b7800e855b2114b5742a9870e0a860a794ec853f0574254937c836b160408c41778976269a054c0a92e421984a1b81b502ee550c38b429586ae41fa139c27307ea05eca9d427387ea031413994fc850718940c4427f92a223d446b8d6706962caa136c12f034d09962af85ac84a301ac0e84235a58e078c9879854845f04141c48132845b0ce4113c1d503d5088e23c868329b5087e63183e91751085625c9516841b) (ReplayFast.packedGroup 6 0x2b2068c5791ad502b644482f7015a103422040ad874a1edc16e8354803b027c072809b03f21bc4005809907d2524c4aa895310e22224959829304ce1b0413480b1003a04240b6934f18020c841a9811b07e2068a04fc5f30131026e0bf8012802f019c139915d0027133400580e50132019c00b8013182a35b42f987070d0a24bc34f97a917660bdc0f780c50159004e139801317de313c2f983e9292621cc06840138d0a05bcbcc8013013624dc30d8bca8137186c61940178016039404c80670c7635ac62682730dda17cc5f68269292625543898de08017039404c8067001635ac00b94870dca4c7c00e84c71a59005e2f98d6b0dca29f453c863b290e2ecc98f81f929260c4c18a8953129a19d433b845b11123454279896b06a60474696809b013e09ac00b400b80ce09cc37680e501324e140b6800b17da2ef40ef84c7032a05ba005c16d0be61bb42a081f907d2524c189801d12aa254c33a86c1098e242443892b31bc2256c17b8ddd0e3613cc2058ccf00160c8421597d9074a0e14220819923c5077e263801d07d205fc5f74195a99210740b683e7003905fe3f88bda82df150431d86850c722e7c2f9831281cb31ac9bb8bf5192631ac03382731716329404c87f1058617cc497409b898e065204ccd3b1906019c04c8bc70136383c4ac93771855026e49d817b00b22f1c1f481f9064236e4263809b111625541a99493023617bc1f881a6813309cc033c06701ca34ea033c16f03c205bc04c85410be2019c0ef97c302da0fec231856903ee22fc46088b112aa05fca5441f78be208e20efc46311ee23d4401890911ae255ca54856902ff0d2c3e5416f9a360396462806782de346c0b78d3b01320da40b78d3b0be2118c37784c500ce02644da89b9263e03920b7c0990b9605fc1f881df05d218045ed81f907d205ba0efc17f07e202640ef8bc703ee09fc30180dc83ef17c437787c9057225544a9816d1182235c11c41df81320fa404c81f902fe17d41f881de82ff02646c38bbb03f20fc42f983e902fe077e97380dd134a0a0c8ef417f8be60fc42e5860102df477c0acc9a525cd03963e482b912aa254c48488c111ae52a4272971702b207dc04b84a701ca4f12033c0670132361c68d85f3062623145dd406782de0264262817f0a8217c428a832725ba019c9f180e51206242c252934511b65f0c595815908c61b941b486b319de58ec13c88170ae20c720bfc16f0dca17d4396895511fe602c6dc416f813205bc70782e70bea0c4c5e38d3b02fe12aa0b7c1df02de1fcc6d841df9b4605be04c92dd0be222c44a9949325ba242c46d8b2b023a145448193452f86025c2f884c500ce0394b1d816f102502666398c830132145496e890312164d1446d97c31656056404b80ff306a20ac0b7c84302dd02666398c8301322554c6e409999061bbc2f88463098a242446094a909c2531c12480e5094e07ec04c853f2a72077a0fdcc8308c61bbc46094c7098a17c427080e5121252a40fd8a13142e18ecbc587230a1a14849cd88cd2756056446a88d7268a254cbd287c9052258ea0acc5410be2118c59581590ac907ee64189511006255c1bd41df83be14fc0fd418184fa06041f042e98be207aa084cc0d0fe630443f58c15017630241778c070b4a30140848c0e8177303460382ef05ea1dac05d8c110dce15b448c8c0b0be61f0c4a9894d11f64d1494d95cf07fe0ba41bc86f7028e603c2018bf102da228c43183af2f8620ec4258c030272074c2ff910485eb1fac60a40bb85ea30343f38c150176300c60293532ed2302a05dc2ef181a1f9c60a957d01750bd61778c0d0fce30542a480bb980e302c2f980bb18090bbe60687f118250ba617487930fd61342174c2e9181630545fb877128b23012174cc0d07fe185448c82292ff617ec0be83fb038e072451797f284e309c4bea40cf819e04ba173c2e905ce361a174c2e90606305a174c2ef05d23612177c2f505de1a146bf42ef9a160cb417a8c6d05de32f4bb3935d1b0a257c400872d0bde0c1468542ef85de342c17a9705176a1bac17d8875125208443b5891f1b090bbe20082ef19790c1602b87f127790c0e9bb8d0a85eb360c3f981ea85df4de468542eb85d634ba176c7f305750bae4629377184e2efc1758def065a31ec4ac8dec85d72efc175832d18f50bae9bb8c27254e253494d937919a24d743f48df285d31fc40f542e78fd607aa172c16504110aee31386330c62004600882ba85070044141420b8022082a069c01101a500ae008802a831300440c440c78022031a16cc0111c3900160088004856b0044293429580220cc2113c0112f35088e0088736842f004464e4209802216620fac01105c9079e0088e2a83b7004435e418b80221e52088c0110e950246008848a811f004439e40138022004a03dc0110e6501e6008852a80ef004437d407580221b2a02bc0110d55015600886a880a700442ee405180224a62023c011062d00ce008868a804b00440194023812200460298023004a1dd402380110a3201540288057082e0bac17b86e70e062f0a02bc2e900a6105c0c58a7280a7014c3f9801100ea01ec29a805705d229ca02bc0230dce1c0c0088519008e00943ba937112c623fc393872b00a61fc402b8ac5139619f417d80791575015e02987f1002218b401186e70e06)) (q (ReplayFast.packedGroup 6 0x2872033c56d01ee00740b082d900aa008c52b8fa51fb208ec12c8f7b1ec601b47e680518f2e12a4057809a801f0144033856d1e823f247e684a501d2002407c800f0fb6082a07ccfcd1e82007476894f71fa2062418440679e823f240748009003a190431f8a2f1da200e40338eaf009203e407d81131e3e027439740f980ce3abc0248009145e3b4401c8f411f9201447e684a501d210fc7d2801d2782007473c972b10163f6412382411ec6050c7bd40679e823f240288fcd094a019c077d4371f89027e320863f029203ec39740519e8210fc7d28fc9001239e40b284b5013e3f641308b2300a23abc0798e8d01de052407c85c481df18fc2b685870b163f547e288a110525bd204fc16501d2002400e86410c7e093c25380ef1ec6096401189af01e63abc7468049006e542c04a809f0fee03ec0a440ef849e002401d809f153a28bc78f8ed101230884094406d807618f431d8059013e077445d40679f9a3f2407481bd1faa082c1574009803a02447bd810f02c60e447de80671f82002411d8243047e3f647c8805101de03cc7a08eaf1d1a0b3c3274009822e3b4401c80671f82043c0488f7b009a00247e68379003a190431e821b10d601b412d81471f2200fc7e484a5023e202201fc4b301ee00fa0a3c10f00da096c1bc86410c7a02447bd821b1022212c08b8ed10072019c7e0804d00123f3400e973d1f9212cc01f8f4101ea3714746406d86f2190431e80911ef6086c432885900ce3f04087816300123f3431d8f6305820a0403684a509523f247ec805504c63e441b2828d1d19049e42c93ab0c765c7cb638e8d09a60a72036c3790c8218f40488f7b0436219442c863b1ec60b04087811710da23bc4358ed10072019c7e08163009a007440480d7042e3f64349830100d9045e08780911ef60de4320863d0c76042c9869339067e3d8c11e952080cf043c0488f7b00ce3b440858117047a4ce47b1406780123f34250810f07223ef40488f7b06f20074320863d0ac2026445788a510d620d410e82cf1d5e06bc033410f81223dec0048fcd06f2190431e8fa50482086c4328899024e3b440878fc10277128404c410f9f4a02447bd824106f2190431e821b10ca21640938ed102523d8c08780091f9a21b4477809b1fb212dc65095f08253190431d834903fd049e0048fcd1f4a0de4320863d01223dec120821b10da23bc04d8fd91cf2045c7e0930d023b12dc46382b704ba1e14a94411786f2190431e80911ef6086c4328899102201340048fcd003a18fc31d803d09421ff4234855d1fa20674051cf4101c23a3204dc63d0c761e5c12784a90d2902461c98fa500123f341bc801d0c7a18ec0488fd90f2e093c254869511de225c1db40998c7e18ec2b0846881230e4c7d28397072a0de473c86410c7602440518397072a39e43a88117024e026c7c8809107263e947a080e7013224947e0411781363e4404883931f4a00247e68379003a18fc31e856d0b1e3f14027849b090622ec459889525aa0cfc9868ed1059a3d0204dc14701220e4c7d28397072a0de473c86410c76026c051c0bf02ae0fb49868f631da20d2405181fe81370e5c1ca8e790ea2045c08e809b024f3f1425883f2823b04747e4811f81d23d0208ec0d7027605da04dc0091f9a126c027809107263e9400e8e790c8218ec04c8fc10286231c7b1930d00763b44403834914b502660048fcd0936013c1bc801d0c7e18f431d803d2cda01cc44988ab114a120c23485a50ac20ed459f8ed081230e4c7d28e790132091c12581171ec63e440f182e1028e4ba4094809108a10026004809b023a3dec1c98fa5021e091c1bb8f62823b026c73c8241047a090c08e8fa51ec63f643c885810b160e3408f84bd024d0476120824301cb3e94b658fd881373d041bc86410c7a026c7bd821b10221ac2056c4b90d35026e04d8f40813f162c7e2804f003a016424e96e4813700241c9810f1f4a3b440b2837901a202b47e084b5013e36dc425884f116622441538f6300b2026a04fc165013e1712056c16501a20e4c7d280091da200e41bc814715f602b43c9804f2b8a3f12056c0d1003a02b49be84a31fb1034607480e71f923e441298208815b12f44d385c501ae027e3c98afa813755dc7ec40999cf209041238f7b1ec60e541cb82c880db10fc7c84067aa5e3c7a02cc63f0c7a15b42c58fc5093a120a004c00900ce3d02004c0591f4a059473c823b0496090412782471f223dec7ec8f6304120e541cb930d056e12f40af8fc91f82008c4d7858101e63abc0048e8d057a3f12033d30d00b23e941bc801d067e0ec4448956c80b3042c0b2801d1cf20e441c98147261a3dec2c481f1077a0d8c02680891f821e7c7b196cb2e7600f411e8fc915623d0200ec6410c7a01b47a0815502b6053c7688fa51df200741bc8393261a3deca8f8016803b3d040a78ef902aa3b440ad8fa502ba3f340a58e790369005e320863b067e0d8c0ff8f6280274bfc718400b80161fcc0338099001617cc1bd801317b609cc6ae401399260fa44a6934512aa18ec00984c72fca0ecc0b68c4300b23572009c95312aa21c463c81f90026046c696817b00b23094134829b07e26092009c88906a60c846969379199d002e00b800b003a03441f8809b01ca002c00e80d1013e026400981592926254c18a83e903f2) (q (ReplayFast.packedGroup 6 0x19e7e4803589b61364746819d1fa10086038806b093e125c7e48fc51e82003625e801d001a3abc0788021009d00360b480551f2212f40008ef9006a079c4d38fa5001a3dea01ac6410c7a03d474680351ef60b1c0cd8218806b03d474680011df2007433296d5092200c42b696d70a760de415f813f0271002645788a9113221ac40f884d1e82002424a807100d6128424f84a3092e3f347e48fd91f8a00d47c88db71da2013c07880f51d5e3a3471a82bf058e3decb6a80310a75013e0008ef90c8218f40b481e7134e3e946798f7a806b00242518fd9093e3f242508fcd114a20d40008ef9003a01540b48ed1041a3f4431795d080133d04454883700023be40048fcd009e3b440b4806701ce03a406880351f223f247bd8f1f018e0aa47d240679e82226442680012b9a3be202cc63f0c7a0162027cf4100123f3444c884d009e36da02cc50b0901013e7a088a5106a22bc42f80011df2007403480e701c203a47c88e8d1f92031c090820d1f4a0cfc7e8812909e203047b1404d8496093407240099e82229441a80011df2002476880fd0ac25d6201fc575029900d6070800f831e3a32004c03d115222947a080091e3e3d0444c884d00023be40c7854b1d19002641b80011df2012c00e86410c7e011408283e50ada15d409987f71faa3f141bc8093013a025c7578e8d01da03540e08fbd045e3dec16f92cf1f223f64073824d00e5000e7bd8fa505e23d8a000c009007e3c7c0008ed1145e00d42b6800f1f89000601f8f1f035e3abc0008fc100063f342508f41003a026444c884d2a9100fe0008fc100063f342508f41007e3b442b08099208e029a01fc0011f82000c7e684a10012007431f863d0c7628bc2b680351f8a02cc45a88b31132239423481010aba03e201ac009145e3d0401a80e701d23e447e484ad00cd00d60048a2f0b1e164c7a0801d1cf2190431d930d067e041c0af81151ec60d647d2824710a6075a001cf4100023f0401e8009003a05940018a0b1e3e00d47ea81bd1d5e012406d809d013d00d60b2800900063d045178ed1029203ec0008fc1007e007431f863d0c76125c09185631fa202b47e48e310a12593442540039e8200047e0863f0c7a18ec2b685870b163f547e28497016622d445988a71132212c41188fd08ce134c0078f1f006a3abc026860d0b9a000c7e8404d9f8a14247e4863506d900d606d856a801f00047e084970c7a02cc4538f41003a06bc1798eae8007134c00e81d11c62035c4c08fc88003003c7c880011f9203ac00e8003035e06c40d98f411d5e3ef47ea82cb27660fba001c00f1f2200047e480eb003a3c7c0018fd5037a06fc7a08eaf1f7a4ecc2764003806a3f1400080031f9a180c0078f4104163f242528f9101d600740eb884f11d2294c080403580023f240018fcd0c06129400e863f08fe15bc45988e504160402001c00f1f2200047e480eb001239e40b28f41006a3c7c0018ed1021628bc98695c92e7e16040da815f1f8a3e947b1804f0932234201ac0011f92003c7c880090c7e06cc08981b1153a06bc7ea95c91f7a15b47578fc505965bd44148034800700e47a084b502ca003c7c880011f9203ac00e804d0006027404b8eaf1d1a28ec11d937d093208047e2404d81fe3d0401c80011f92002400e86410c7e38c442587f7009e00fe6108fc480033d040078f9101ce00047e681650012007473c86410c7600fc768810b145e5cfc2c081b5261a3e9419f815f049607444298f62807f00fc7e2804f001e3e4407380011f9a0594004801d0072074442588b310225a4c7ea804d0292282c04f802f1e3e0f4404b8e8c809b059431f863d0ada016424184851fb201c4288804d1d5e3dec12b89dc807f00047e6858b08990006259803f010e000200ac63f0c7a126c00a4087807200dc7688e8d02c203d4011400180023f64254800f1f22093401f8f4101ce12cc0578fc5088e5b3409e802301e23abc024829e80033d040078f91001239e404380011ef601b47e28091015e092c1228fa51ec6078c26088870281024673c863d007200ec1a880911da23d8c3318031056e57c2057c04f01ce002400e863f0c7a4dec3fe88511166120c2b68a2f1b6e3b42048c037143a3a32036c4470cbe54240364001847e0002043c00f1f223d040738009003a39e4038849b1f8a111c32f950900da3dec010804c80db5b5c33281e92e3a0332026c6410c7a013201fc00f1f223d04073801d0c8218f4043808b047600fc7ec81771ef6075c4258811009b086416282c71f7a06ec757403f8476039c00e84a900023dec12a8fa5013622dc9e0400181ce0074320863d00023abc0dd8fbd058a0864010d84f03ad000602686410c7a0b1c10c881110ce1ff441180010191003e7a0800f007e3e94004806d145e3b440108fcd05ca2a7411d82591e3e02447b14021801e00240368a2f1da200740108fd10abe02bc26984ef1d1a03842d340af801e03dc39f885c804316842758189004101b6007803f1f4a12cc03680af1f9901b607b816505ca015452b823b04b23f647bd806d1ec500fe12f803e815f003c25980671da215b4057810f09523f6409e8054821f168400e810104ca03e60c48fd0815f168400784b300ce15b400e88ed11ca23a444f88b3109e026c7ec8251001e18fc31e80f9090603847e28e8d088e) (ReplayFast.packedGroup 6 0x3c7a0800d1f8a03c475781692d6e14447ea862913f1005e00780091f8212cc010801510d6013c0788eaf012a217c00980011df2012c73c86410c7e207c3fb8e3501f60afc16397b11ef6005c08e8910805f008400a801300123f0400784b300023be4025801d0c7e18f401788b3103e20440018f9101c6202444f80351fb2013c0788f411d5e0034b5b8fc50a22120c7ea856d0c5222e201ac021002a05a4007863d0c7600d2001c01502d200247e0800f0966000477c863d018e03dc1048a5704b2000a017c0210026000477c804b003a1ff40708f40804300540b4800f047608247c8824b048a3e941198f62802b003c0048fc100023be47e68019005e3a3400a8fd12e363f1424d802111563d04420804500e100be00c800f00123f040008ef92e3e063c7e28f411e3e126c1588020802b17bc05880151ec601642f780b1002a3d8c03180091f82000477c8e790c8218f47d2802f00a23f64b4680310896111c1b5855b09823f1405f811d0936008444388bb1ef621ac679405180320074028402f802600247e080011df2012c320863f005e03ec086968d1e3e3f6404b87ff0135018e0048fc11cf201647d2824f049609047ec8f911ef65a34017814280b34ce401bc10d035100560048fc1001e12cc00a8245048e3e447d280f705b1005600c80011df2007400a8fd9095201447d2803710a200e62a58f40806f004c0048fc1001e12cc0008ef9009600749bd890d01ae0b647c84015806e3e947a080190026003c0048fc100023be4025801d1cf2038400a87351f8a0de41c3806d1ef500de00c801300123f0400784b300023be4025801d02ce079c02a8f4101ae3e4400a81d11f8a049c426401380123f0400780371d1a13bc2598472801f00247e080011df2007473c863d0c763f240078fcd096a3d040748013007200ec01b806306a23b447b18e8d02d2063c78f8059279238c42b6884f0b8a22dc3c98c951fb21ebc15b813080b31e043c685c480273f247a080e900123f040008ef9003a18fc0098fd500b23b4407e81d1109622cc41b89d900ce57f202ccfc91e820164746806901d200247e0800f1f9a12d40008ef90096007473c8169032604347e881d109ba213c2b681f10b8a3e943d9889d1fb1004e00981b700d101667e48f4100d200247e08013031e3b440008ef901fa0074718884b106e57f40438dac802701a475780131da2000477c80fd1e823abc7e480091f820074718884b116620dcafe856d01de126402c40139e823f2400e818f03263a347e880132df101a67e480011df23c7c08280731d5e027403440739e82000477c8f1f1f9203a40048fc100e6025c74693c92cfa021e2b680ef1f923d0400e80e900123f040078fcd096a000477c804b124608ec0268a3b1f22587c0b582e305be0e02039c0011df2041402586410c7e1fe44268f4100023be47e480e92b99003e0078f4080d3037c0048fc100023be4025801d0c8218fc3fc803f1072142c09a806794a63f1201fc6410c7e032a007cfc9094a03a40078ed1003a00fc469801904ca00f47e8403f803a21540e8403d80123f040008ef9003a22ac469802102023f142ff96c6803300247e0800100323be2007cfc901d212940048fc100023be400e81d1109622cc0108fc52d8e134ca1b856d279201fc0078f1e804318fc31e8575090500662b6857501dd002631f863b001200647e684a10276119c768806700323f3431d863f00121284234855d1fa204ec76880011df218f40c98f1f020a00f47e28189004100f6a9e92e5007d008600480191f9a04ec768863f0c76128423384d308d215747e88f4100023be40c98f1f020a00f4025801d0c820d0c25685b71d5e14cc7468c2d013a03dc3fc87f71f2220844038813101e0be471a40199e8200847e480011df2006476880fd001218fc31d80690c5e3f442b1972500d611a2034c0211f9212e40348fa502d61edc2e4406980323b4400480011df218fc31d80691fa2158c23482a31b56548c2518fc506f20e1c2b68fd9259e3dea034c63f0c7600240398e8d00d2134c23384a31fb2038400c8ed100023be407e801d2b7a1a3419f8349050255bc7b1406981c200847e480011df2006476880fd007a01a424b8fc506863abcb6e88ac80e700847e484b90b6101a60008ef9009600744b481ab1f210086004863f0c761a2424f846700323b442b18fd109b63a3401081971e3d008600c8ed11e8203a40108fa500023be4c19967d074e2ada010cf4102d618fc31d800900323b4434485631fa200847ec84bd0f724c5a010c0e902d618fc31d8009093e119c26d8e8d00323b4434485631fa200f40008ef90096007431e867500421e4caf5823b048609341248f7b1f223d8c07985a90f3e08d2010c0e902d6000477c804b003a065c78f8a1b105a1d9419f8db71096213c41b880b054208ec1bc83d68033002401e863f0c7605a400c8fd90946119c7a080211f4a019c0008ef90096007431e863b018e3e4412680e700e623bc01ac6950f260852010cf410c7e18ec00480191fb2128c23384d3007a021c7c8803503563f2200cc169007a00840348fc900aa3e4400c8fa51e82021e12580011df2039cb50407183263c7a00cc0691f9218fc31d80090042119c0b487b903ea006407a8fd109be3a32034c63b0c7e0024010803508cd)))) (q (q (ReplayFast.packedGroup 6 0x32e204dc777128e4ddc6a840999a56378c0bd9379199a4d749c28c22812b02546a240978fd60ce204ac32d012a38dc04b987b1791025e04a8e370fd22fac37382c307e20fa4953800112aa4ddc1378dbf1862629470b409587e24da46708095118a2f2204ac2c30dea0fa40ec93771861024e5e692a7190d01de03b80971a2d01de17380951a36026c06188611a1e344404c8ca91a124cf44af88010e5a17bc30a80772ed205f43ab80930bd20c6468a40938eae1d4406180951a364cf44b088df0c16218468782ab0e3e16840b886750125026e04e85f30135027668480951a361cb44a69345317a026e68789191a21026604c8d190fe2344204cc0971a2e025468d837905ce013c68840978fe6344204ac7eb1a21024e02987ba810f1dac4a6929b010e353c4a38d28810f253c66f8d2880d30e845c3404f8ed6013c034886128b2347a034c0930ed601a44b1895f12122004c6e872d3162352c30a982b1a2501a602782ed0fe21fcc90d80690c060ffc04387bf2ed260ac0be87510eae15440e380590e920522049c04f05da1fc449f893d10024a6c58d872d243601a41f385f30c060ffc0438bb702fa0dfa043d2651a79013e38182ed0fe61facc6d804f128a24fc49e88012536637458d872d0be602dc687948701020d346a5404f85da636c30b86e70ed61c0c0438093125a258470d86750cfa013c68a409385da636c043876b1162024c49588011c761cb2049c2ed31b6021c30b86e70ed61c0c70d80918d0a352a027d5cf07fe02dc795804e810f185c373876b0e0617cca2c872d12aa253447f929b1c36573c33a867d07fe34546558f2b26ba02ec027cfe5009d02065d98baf0dce01fe5d48ba52b0a2e8a03cc27b2f9a0f841ef86d504fa0cec19981e480e74504333913680d71b2403d40119a8e00446ae8d3b0be617dc6a9957d1a35004600881d51a7500466a380111232354a008c72d12aa23fc69687050dce1c8472a87270a3234ec726860300d61684008406b9a8e01ac0398d5280d71e4c2f985410e5a254c4a688d711f64d142b3811b00f2346c69697e526fe05b43018d5d0bfe069c0d28429197625241fc806a80f334b46cd816d0be61cb42a0895311ae159c262811b12aa230437387210a36357427180b105760692039cd4700e6346c3598d6080e755f46ae4035917200d2024c049054901c630f861d000901be3df861d000d01b61af940680a70f3c21d806f0fe21f941e284350f7e1e943d687b70c3a001c002806d0bc201c49b6961f00a501c630e80050bde17f469f8d5d1a2249b4691406f887e10d43d287ad02fa07341e287bf038e07240818007024a4cfcaa596a909d20194037406d938e072a029c11100a61efc05581a280d701ac63587eb045901ae62f806b18c221846318c652ff6316c9908c5c80d70b0c3b58d751232318ca2c8c5c80d30cdc997406780ce2e545cc87eb0fe62e7c5ce87750e0601a43e7895f10022e4c43098dd172e5fec5c7406980ce2e543058b9080cf019c5cc8919172e17cc5c9406780ce2e7c0348b9d0dce2e640358b9512322e5c9548b9080d7019c5cf8069173a2e44142933c80d31fcc5cc40678fd62e62031ca2f038501660b2815080571dcc015405584d221c4471829880a307e448488712976020433a84f30211013ea3286b904561c5a021c6090085013692186fd018a01e4138822680971e043384035832200d2005c6bf00162f4a022c17d0529010ec378963270500fe676803f0fe633e201fcced007e1fac67e403f808600fc65a4043865a32d201fcced007e257c4008c55254e231435f403f98aa1c840bd803f07fe4adc35f83e9254e255443883f126ee2ff415d986b053100fe38187d10eea336c01f8ce5081e332a01fc91919d900f612f848880731c840f6403583260012017c5f50bee0baa015c6771251008617e82ff26f500762a7845280270314009400d87ee003200cc7c10289005e62883e9171900565cc83e918a5004e37e80330d0e1aea007c0c5056621ec14484b3008d003631083bb0e610026390802a80074eac48b400180123f340008ef90032000c76880fd008620dc4258841003a054c7a08fd103a201ac01e40098012000c768800f1e82003474680e1002a3f140008ef9003a18a40e88fd5109615dc05040098006003c0098eaf001a00247e08b7f06d9004e31f864100023be40018ed101fa004c025800d1d1a02543fc883910421fdc00a8fc5001e007400b89311b5a38d42b6847706f20afc11282131ef655947b1804d048e3e440638fa4802f000477c80031da203f4009804b001a3a3404a80d9007d005600b80091f82111c0068e8d001e5ac42b6975d09a6005200bc00d014500560008ef9003a01fc01c400d801e0024bb08fc0800700247e0800f0966000cb4a8e8c800700247e0801502d2003c25980011df2007431d802f001a3e4406380f700aa082452b825900063e947ec8f7b1ec62194435849d070e216441f8fc52cf2113419f856d025e03ec09b400d805e01ac0048fc100023be417b800d1fb212747e296c709a6005c9d5884d0071005e00780091f8202d4b7b80971d5e02a478f400d804200540b480091f82003c25986410c76005c413800d0046013c12e88651ec621640fe4017805e01ac0008ef91e82005c42595cc801b0054017806b0042) (q (ReplayFast.packedGroup 6 0x1fc40bd937907e24ddc196840d0302026200cc07700160b9c00c860301ba01da00cc07728c205cc202895f07ce200439685ef0316000c6c840158ed65652005d37907e202bc1ff95ad00324ddc0bd92b929220f7c02183e10daa1d64027800b0462030405c801500462c8c13081c3014a31d2011c66d004639846498cf5084a396a011c401007e2564629401580ce10045ed400b87fe56b400c937702f64ae4a48808f0086013c2208b4507a60f543da87b7002a019c200800a802b0ffc1ef83e12b5a081c021827d0676009436f876105f6008c1f480150802324a011d17d241e45548e5921500b6057401d8249095252049be920d01ae15fc011400782a2001c025404f8006018a025c0c1088101260298440805b18540144027ad62009caa94029923200b403d80290092012cb9095a88097012403d80290bf600b431b817d038e0714b0f80d503520694042808900d602ac1fe8000809300b40be9484805b1efcc1585fb2ed21d443ab802d009218da016c02d00e901260538058805b00b40538063018e0522000c41b07fe10dc20b840d0826012404e84350dce032c3bb89290e0656844b188ff0e56129c28c810910f2614c4388675020e00045a28bab052e246c99d983d0422084c06f8d150f02012c3dd8c211a461e240594001ab42258447d89630dce1ddc49487030fe251cc0008ba5009e2ec2000c8ff0e56129c43c985310e209a414b891b2676000410980df012e3cdc064917a8197019c6568cb30fe2013c00040c9920e0eb426a85072f6902ce28785071e6e108a04ec40d082e04240248413081a0ffc17d80672b42257c4008ba50dce1f0cc6e8bab0be601dc04e93331751012620d80490fe210346ae40498826103420b843707fe30542bc8435168a0bb40518cbb176629f453c8d3b00921cb4c6e85f31a365fec6a9404984d21dc4373870712aa254c43c88ff11f6246c99d87290e56084c3478097230e3cdc8bd85f7120e0eb42838048811f1c8404740038e42000a037c721016501960378064815f02bc03240818e420202063c7212ab1030e15a806481831c842bd40b98e42264205bc7ef00c902ae3f6806480c71fcc03240198fd20062021c0af081a619c206817b04f64de497383f103020f840478043015602b42ff8ae707b6035403140ad87e20f8497393792572037414183db035228bc2de40aba6f20fc4206817b04f6023c02181810c2e1fc404cc0ab0391010e0bd840d257200640328099081a05ec1f0826700f200640328c43186a30f43738043183d02666218bfb17e62e0438189bd0dce1ddc673408f803201d404780b2803361f404c801880e31854038402b8dca00aa007c3fb001d0076267801c810f1b940cf4083a54e1df44a64065810e01940018d368033020c20d87e50f7a4de40bd88c526ee4b9c1f883e10ea61d8413e80ab3112006400387aa810f07ac032c0b70fe2000c043400d882607240e381a9034e0194006930c814f104c056861502fa071c05381a104520eec24340a782fa0fec1ec80a6810f2fac3f58d6b0ed6021cbfd8cbe810f1fac6b58beb00ee021cc6e4003881a1f0419692e7118a4ddc0bd83f10ea61d641f082bb000611041ed857b019d02de6ac80c11b3e63744a980b726f233c4137842730fa38f464785410172107a05bc0c1016e38f406e861d016503060ed80b71c7902e6a4c8603233a397205bc22d016e4de467880c10eee02e46e640c18be617dc71e8d9f03b6356205dc4b3124251aa05bc7e51cc902b630a80ac816710341f880b30882014c3fa40b58fd61f9411640b3886e061c05792bd30b6063416d82770b86070c2bd8148815f1fbc3f9822c815b05f40e4405d80ba2ec2052c7210e2901761f482c2807b1c8401e405b80b6017415692f8813702944a1406f881a05ec1f883e104fa1b7c11192e70ec21d643a987e9065a23140c19377015607240e1806f0b22023c229809b0c0101be311806f145e17f422097d7034502ae2ab80d481531e3c33540a78bf65fecbf940a39ada1fcc5f5817b07e24db400088c517dd02863048cde813b2ea404e8ba6813f35446b686091a550276bfd8ba326422e8204dd30d034613d40d3409786fa520a02ac32b27bd000600080970e42027421a809b007a000e0c387c102f64b9c0d387590ec20462000c001012e0f9c1f8864b00aa0fe41618003021102763908097050200f404d840d088215ec206818702f60cb4136409b800232e402a80970002192c39087f52b42257c4008d3931ba51cc03b85f32ff6354202ac0971ad900f617687f480030a0404b809b00aa1c8401e82c326f24a9c4a6929b0002025499e8d2a80030bec38386eb26f24a9c4aa88ff0e56253494d83e904d2000468a93832e161414695403d88260eec19586f707f20b441df8441007a1fd417689910e2a008c2e281a901ee18dc0d981cf2b5d015604b93791ad9000e134870705f61bac953895912aa5154101887110f223fc3a1877303e60a6416a83a10e560154001409ba6f20422001d6f70006325204cc3f10ba9000619c894d25361fac48c80990136000404e809f19d24de46a8409fa5364d143758609128e103c26387450e860ffc2ed92bb02da603c5ff409da6ba1ddc4a38c3880031bac6278d6d1ca609a438983f10001026e04e809b26ee35b204ec0d326ee) (ReplayFast.packedGroup 5 0x3232003c0b500024ddc02188c526f2007c5ed806717ae19dc4ef4001816a4b9c3ac8753081a0fc40bd88c526ee4de43e0800100f2188c003846e804302d40008d4926f2338c720800b003656844af8801065a23140494001845a000405b80b5030a0fc408880570bbe4d7c03740018002009c00f8021196618eca358023266614f45d580831a7d009e05b8019003e00a40f54001803e02dc0f5803b18ca000400f80b7079e008c26585fd07f200f4974820f04b238bc096803102fa4cfca35982b00e208240138d3f0a7a1d5c69186030b425ee4bdd867311c23452000cc65016e008c1fc8001009100f61e783f9008900869bc802118ca0b441168055007a4ba2010c22d26f2007c05b8021175600f69bc80b7003e008c0f5803b803200a66af8d2280430fa49538955121201444ad8d14803f007c9bc8d54803f08b405a80b703d6396c01f801f28e617bc2f98e3900ae355200fc00b1aa9006e05b822c802b2bf462e400d801a018cb38400d968e00343db803c801b1edc0068b4702d60e942d085bf2e76171425a833d2f76031400a8021003600ec381801f128a24fc49e880125362c6c90d8603005232041a68080807700340b585c5067a5cec25a97bb002a008400d85bf012a34e4430802d1aa1006e2df8b470036028a010c01507f200340b5973b0b8a12d43a6843525ed006e06296cb02d62eb41dd83f92b8616fc5a383a50b42006ca24866f0eb21d5c3b492e90f3a0dd449f818f100241cc6a998ab1a75006e3b797af0f3a251449f880116362ecc6b08d150e0209d200ac16b0b8a16cc9bc800d067a0314b9d85bf168e5b2c2d0801b0c561b9c1d28029087e10ec010821f00ba05e400a98aa80432c6c6238953190a23ec00f401b82d6570cb65973b001a171425a97bb0b6602a49bc833d018a16fc5a3931f163625544a988ff11f618ac21a80290dce10fc21d80a3188e12fcbcf400d968e05acb6583a50b4200643db85bf2e76570c2e28495096a18ac21f843b0052006c2d982d726f202c4006816d009e20c40e9884b10de06e4396895512a6253446088fb268a4a6c18780210c1e01f43084021803e02548df8d5080370eec19f8029087610fc00c802f1062160c1cd81d310a200ec0d6806d00362a5c51782b318de01cc1ad828f029e1afcbfc8021046e5ea201dc019007600bc05893d712aa2534460929b061e347c69691bf1a41013e017801880774b0401d404b8086042201dc00130cd008e87f80bb0669006605a80230032368a011c02300ed006600c80770f8205ec9bc83f1065a2314206818107c202dc36686d50dbe019404d81a8804705ec20680ad0c2e))) (q (ReplayFast.packedGroup 4 0x1fc1d2828b2aba003a00ac3e70002000c016800d002a087c050860912c60d9c47f83a522de35e400b804b075601a2009c00d0002000c016872d000a2c6c3b587030dce01fc007834d079a258c17589471a39003e6928d3328b2352a006c00100061b9c0168d511a56007c7268d388007000c01140098b420022002c0c507f617bc00280370359001606283fb0bde06b4057800d000a04bc04680390dfa031402f400da90e1bf406283fb000a17bcbe981a9261a5fa4046808b001a10dcba3862d00bd00360628041000b17bc1fe800d000a490c009800f025608140264005800a013a006c0050bde00349de83fd018a1bf41388013025a04ac0078227040a008c0614013818a2db2006c0050bde4ef40628b6d07fa0f3c03084d700261bf406280330a022484083812d001e011c1ae88f10dba02fc0d487830041001601683fd0bde009cc6d817d000a04ac09683fd1172170400681a9095e018405e801d0049009e2f783fd176d008e05a8b44802302d40084021816a00d200fc0b5013d001605a8004803702d4696400b816a354a003c0b51a75000600d80b50042007c0008d5d03d651146914001816a007c9bc800b26ee0fc4021840d02f60f841338001000e0bec0118cf505a63982011d3770086001c17d8001065a002c00f89590056) (q (ReplayFast.packedGroup 3 0x1fc40004003800a0004001802d001a002c003801b0dce05d40084005800a253494d800f001a1dac4a380090d0a000c6924009801a00144a6929b2436180c4a988fb12aa23fc3b5870300021b9c70d85ef0011003e0008003005a0034007809100130034002894d2536486c301895311f6255447f876b0e06000437394350012386a007c001005a0bac006800512a623ec4aa89090ed6000c71d40058e5a00040028019005a00ba002c00d0e5a2c6c3b587030002000c01686e7000a004c03f800f0d0a0f2c1458287079a021c17584c71a39004e006872d163600143b58001000600b4373801305ee1c9400a809d28d2) (ReplayFast.packedGroup 0 0xaf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37602 : (runProg 6 (evenMask 217) (s37602,get4 s37602 0) p37602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,Z6640,(R u1 Z4 1)⟩,⟨Z890,(R Z4290 u114 114),Z7620,Z890⟩,⟨Z1571,Z5221,Z1571,Z1571⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z5775 u106 106) u114 114),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u68 Z166 68),Z3548,(R Z6934 u80 80),(R u68 Z166 68)⟩,⟨Z1076,(R Z4470 u103 103),Z7821,Z1076⟩,⟨Z1788,(R Z5379 u106 106),Z1788,Z1788⟩,⟨Z2673,Z5966,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z395 1),Z3763,(R Z7196 u80 80),(R u1 Z395 1)⟩,⟨Z1198,(R Z4598 u114 114),Z1198,Z1198⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u53 Z2807 53),Z6206,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4126,(R Z7426 u80 80),(R u78 Z633 78)⟩,⟨Z1346,(R Z5066 u48 48),Z1346,Z1346⟩,⟨Z2219,(R Z5667 u106 106),Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6418,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,Z6694,(R u65 Z24 65)⟩,⟨Z947,(R Z4328 u103 103),Z7661,Z947⟩,⟨Z1592,(R Z5264 u103 103),Z1592,Z1592⟩,⟨(R u79 Z2446 79),(R Z5799 u48 48),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3608,Z7003,(R u65 Z202 65)⟩,⟨Z1105,Z4504,Z1105,Z1105⟩,⟨(R u4 Z1833 4),Z5411,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z6030,Z2709,Z2709⟩⟩,⟨⟨(R Z461 u14 14),Z3801,Z7236,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),Z4632,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u48 48),(R (R Z5534 u29 29) u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2859,Z6254,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z698 78),(R Z4167 u114 114),(R Z7456 u80 80),(R u78 Z698 78)⟩,⟨Z1392,(R Z5103 u29 29),Z1392,Z1392⟩,⟨Z2242,(R Z5690 u48 48),Z2242,Z2242⟩,⟨(R (R Z3078 u58 58) u64 64),Z6482,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,Z6772,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4360,Z7701,(R u4 Z978 4)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5295 u48 48),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5822 u48 48),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3675,(R Z7078 u80 80),(R u78 Z268 78)⟩,⟨Z1130,(R Z4540 u103 103),Z1130,Z1130⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6106,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3860,Z7279,(R u79 Z531 79)⟩,⟨Z1291,(R Z4660 u48 48),Z1291,Z1291⟩,⟨(R u57 Z2089 57),(R Z5554 u29 29),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z6309 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z751 79),Z4196,(R Z7481 u80 80),(R u79 Z751 79)⟩,⟨Z1424,(R (R Z5150 u48 48) u106 106),Z1424,Z1424⟩,⟨(R Z2290 u106 106),(R (R Z5725 u48 48) u103 103),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6537,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3496,Z6835,(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),(R Z4392 u29 29),Z7766,(R u68 Z1015 68)⟩,⟨Z1726,(R Z5331 u29 29),Z1726,Z1726⟩,⟨Z2646,(R Z5846 u48 48),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z345 4),Z3721,Z7123,(R u4 Z345 4)⟩,⟨Z1162,(R (R Z4568 u106 106) u114 114),Z1162,Z1162⟩,⟨Z1945,Z5478,Z1945,Z1945⟩,⟨(R u117 Z2752 117),Z6154,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3883,Z7386,(R u68 Z574 68)⟩,⟨Z1326,Z4694,Z1326,Z1326⟩,⟨Z2151,(R (R Z5576 u29 29) u114 114),Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6358,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4244,Z7533,(R u1 Z819 1)⟩,⟨Z1497,(R Z5180 u114 114),Z1497,Z1497⟩,⟨Z2325,(R Z5749 u103 103),Z2325,Z2325⟩,⟨(R u128 Z3295 128),Z6577,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z6654,(R u1 Z11 1)⟩,⟨(R Z913 u114 114),Z4295,Z7640,(R Z913 u114 114)⟩,⟨(R u96 Z1580 96),(R Z5226 u29 29),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2415,(R Z5780 u106 106),Z2415,Z2415⟩⟩,⟨⟨(R u68 Z170 68),Z3566,(R Z6942 u80 80),(R u68 Z170 68)⟩,⟨Z1082,Z4478,Z7837,Z1082⟩,⟨Z1805,Z5394,Z1805,Z1805⟩,⟨Z2679,Z5982,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z404 1),Z3780,(R Z7200 u80 80),(R u1 Z404 1)⟩,⟨(R Z1207 u32 32),Z4606,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1982,(R (R Z5521 u29 29) u103 103),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6218,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4134 u29 29),(R Z7431 u80 80),(R u79 Z638 79)⟩,⟨Z1358,Z5076,Z1358,Z1358⟩,⟨Z2223,Z5672,Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z6434,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,(R Z6716 u80 80),(R u65 Z29 65)⟩,⟨Z954,Z4338,Z7670,Z954⟩,⟨(R u79 Z1596 79),(R (R Z5270 u48 48) u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2485,(R Z5804 u114 114),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z212 65),Z3632,Z7023,(R u65 Z212 65)⟩,⟨Z1116,(R Z4518 u103 103),Z1116,Z1116⟩,⟨(R u4 Z1838 4),(R Z5419 u29 29),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u114 114),Z6050,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u78 Z467 78),Z3826,Z7244,(R u78 Z467 78)⟩,⟨(R Z1256 u29 29),Z4638,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2070,(R (R Z5538 u29 29) u103 103),Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z6270,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4171,(R Z7462 u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1397,(R Z5107 u29 29),Z1397,Z1397⟩,⟨Z2256,(R Z5695 u114 114),Z2256,Z2256⟩,⟨Z3088,Z6498,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R Z6787 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4368,Z7723,(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),Z5306,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z5828,Z2576,Z2576⟩⟩,⟨⟨(R Z302 u15 15),Z3688,Z7091,(R Z302 u15 15)⟩,⟨Z1136,(R Z4551 u103 103),Z1136,Z1136⟩,⟨(R u117 Z1903 117),(R (R Z5457 u48 48) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6118,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z543,Z3866,Z7288,Z543⟩,⟨Z1302,(R Z4672 u48 48),Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R (R Z5559 u29 29) u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z6318 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4210 u103 103),Z7501,(R (R u79 Z755 79) u80 80)⟩,⟨Z1430,Z5162,Z1430,Z1430⟩,⟨(R Z2294 u106 106),(R Z5731 u103 103),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6545,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,Z6852,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z4396 u29 29) u48 48),Z7783,(R u53 Z1027 53)⟩,⟨Z1736,(R Z5337 u29 29),Z1736,Z1736⟩,⟨Z2659,(R Z5853 u114 114),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z352 4),Z3727,Z7134,(R u4 Z352 4)⟩,⟨Z1174,(R Z4572 u106 106),Z1174,Z1174⟩,⟨Z1954,Z5485,Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6170,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3907,(R Z7399 u80 80),(R u68 Z587 68)⟩,⟨Z1331,Z4700,Z1331,Z1331⟩,⟨(R Z2161 u58 58),(R Z5581 u29 29),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2999,Z6370,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z849 65),Z4252,Z7562,(R u65 Z849 65)⟩,⟨(R u62 Z1518 62),Z5186,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2345,(R Z5757 u106 106),Z2345,Z2345⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6588,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z6666,(R u1 Z15 1)⟩,⟨Z917,Z4304,Z7648,Z917⟩,⟨(R u96 Z1584 96),(R Z5231 u29 29),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5787 u106 106),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3583,Z6967,(R u68 Z174 68)⟩,⟨Z1093,(R Z4487 u48 48),Z1093,Z1093⟩,⟨(R Z1816 u103 103),(R Z5400 u48 48),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,Z5994,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),Z3787,Z7217,(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),Z4618,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1995,(R (R Z5525 u29 29) u48 48),Z1995,Z1995⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4146 u103 103),(R Z7440 u80 80),(R u78 Z684 78)⟩,⟨Z1373,(R Z5091 u103 103),Z1373,Z1373⟩,⟨Z2233,(R Z5680 u48 48),Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z6453,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R Z6733 u80 80),(R u65 Z33 65)⟩,⟨Z964,(R Z4346 u114 114),Z7678,Z964⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5282,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2492 128),Z5810,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z228,Z3641,Z7041,Z228⟩,⟨Z1122,(R (R Z4526 u48 48) u103 103),Z1122,Z1122⟩,⟨(R u68 Z1854 68),(R Z5423 u29 29),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6062,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,Z3830,Z7254,Z493⟩,⟨(R u121 Z1271 121),Z4648,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u103 103),(R (R (R Z5544 u29 29) u48 48) u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2897,Z6286,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z743 79),Z4179,(R Z7470 u80 80),(R u79 Z743 79)⟩,⟨(R Z1415 u32 32),(R Z5112 u29 29),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2267 u48 48),Z5704,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3094,Z6510,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3472,Z6800,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4379 u29 29) u103 103),Z7735,(R u68 Z999 68)⟩,⟨(R u65 Z1703 65),(R Z5313 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5834,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z315 79),Z3692,Z7112,(R u79 Z315 79)⟩,⟨Z1150,(R Z4558 u106 106),Z1150,Z1150⟩,⟨(R u117 Z1917 117),(R Z5465 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6129,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3875,(R Z7301 u80 80),(R u4 Z554 4)⟩,⟨(R Z1312 u58 58),(R Z4679 u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),(R Z5563 u29 29),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R Z6328 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4222,Z7512,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1435,Z5169,Z1435,Z1435⟩,⟨Z2313,(R (R Z5737 u48 48) u103 103),Z2313,Z2313⟩,⟨(R (R Z3233 u61 61) u64 64),Z6553,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,Z6872,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4407 u29 29),Z7791,(R u117 Z1056 117)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5356 u48 48),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2663,(R Z5861 u114 114),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z367 68),Z3733,Z7156,(R u68 Z367 68)⟩,⟨Z1179,(R Z4576 u106 106),Z1179,Z1179⟩,⟨Z1965,(R Z5490 u48 48),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6182,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z3931 u103 103),(R Z7409 u80 80),(R (R Z621 u14 14) u15 15)⟩,⟨Z1337,Z4708,Z1337,Z1337⟩,⟨Z2195,(R Z5654 u103 103),Z2195,Z2195⟩,⟨(R u57 Z3003 57),Z6382,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z869,(R Z4259 u29 29),Z7578,Z869⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5194 u29 29),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2353,(R Z5765 u106 106),Z2353,Z2353⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6610,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z6678,(R u65 Z20 65)⟩,⟨Z940,Z4312,Z7654,Z940⟩,⟨(R u96 Z1588 96),(R Z5251 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u79 Z2437 79),Z5795,(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u1 Z181 1),Z3599,Z6978,(R u1 Z181 1)⟩,⟨Z1100,Z4496,Z1100,Z1100⟩,⟨(R u4 Z1825 4),(R Z5405 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6010,Z2692,Z2692⟩⟩,⟨⟨Z436,Z3795,Z7227,Z436⟩,⟨(R u96 Z1222 96),(R Z4626 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2030,(R Z5529 u29 29),Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6242,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z688 78),Z4158,(R Z7450 u80 80),(R u78 Z688 78)⟩,⟨Z1388,(R Z5095 u48 48),Z1388,Z1388⟩,⟨Z2238,Z5686,Z2238,Z2238⟩,⟨(R (R Z3073 u58 58) u64 64),Z6466,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,Z6757,(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z4354,Z7689,Z969⟩,⟨(R u96 Z1643 96),Z5289,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2507,(R (R Z5817 u48 48) u114 114),Z2507,Z2507⟩⟩,⟨⟨(R Z253 u14 14),Z3647,(R Z7070 u80 80),(R Z253 u14 14)⟩,⟨Z1126,(R Z4534 u103 103),Z1126,Z1126⟩,⟨(R u68 Z1862 68),(R Z5428 u29 29),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6082,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3839,Z7269,(R Z518 u15 15)⟩,⟨(R u121 Z1279 121),(R Z4655 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u103 103),(R (R Z5548 u29 29) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2902 128),(R Z6302 u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4187,(R Z7475 u80 80),(R u79 Z747 79)⟩,⟨(R Z1420 u32 32),Z5134,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R (R Z5716 u103 103) u106 106),Z2276,Z2276⟩,⟨Z3098,Z6520,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3489,Z6821,(R u4 Z143 4)⟩,⟨(R u68 Z1008 68),(R (R Z4384 u29 29) u106 106),Z7756,(R u68 Z1008 68)⟩,⟨Z1718,Z5326,Z1718,Z1718⟩,⟨Z2636,(R (R Z5840 u48 48) u114 114),Z2636,Z2636⟩⟩,⟨⟨(R u4 Z335 4),Z3712,Z7116,(R u4 Z335 4)⟩,⟨Z1156,(R (R Z4564 u48 48) u106 106),Z1156,Z1156⟩,⟨Z1935,(R Z5474 u48 48),Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z6142,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3879,Z7353,(R u4 Z561 4)⟩,⟨Z1317,(R Z4684 u114 114),Z1317,Z1317⟩,⟨Z2140,(R (R Z5568 u29 29) u48 48),Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R Z6342 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4233,Z7522,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1479,(R Z5175 u48 48),Z1479,Z1479⟩,⟨(R Z2320 u61 61),(R (R Z5742 u103 103) u114 114),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u128 Z3242 128),Z6561,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z6889,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4417 u29 29),Z7806,(R u117 Z1065 117)⟩,⟨Z1771,(R Z5372 u103 103),Z1771,Z1771⟩,⟨Z2668,Z5914,Z2668,Z2668⟩⟩,⟨⟨(R Z384 u80 80),Z3739,(R Z7188 u80 80),(R Z384 u80 80)⟩,⟨Z1183,(R Z4588 u106 106),Z1183,Z1183⟩,⟨Z1971,(R Z5495 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6193,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3954,(R Z7419 u80 80),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1341,Z4720,Z1341,Z1341⟩,⟨Z2210,(R Z5660 u103 103),Z2210,Z2210⟩,⟨(R u57 Z3013 57),Z6406,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z882,Z4278,Z7599,Z882⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5214,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2376,(R (R Z5770 u48 48) u106 106),Z2376,Z2376⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z6642,(R u1 Z8 1)⟩,⟨Z895,(R Z4291 u114 114),Z7627,Z895⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),(R Z5223 u29 29),(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨Z2401,(R (R Z5776 u106 106) u114 114),Z2401,Z2401⟩⟩,⟨⟨(R u68 Z167 68),Z3550,(R Z6935 u80 80),(R u68 Z167 68)⟩,⟨Z1077,(R Z4472 u103 103),Z7827,Z1077⟩,⟨Z1789,(R Z5381 u106 106),Z1789,Z1789⟩,⟨Z2674,(R Z5970 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z396 1),Z3775,(R Z7197 u80 80),(R u1 Z396 1)⟩,⟨(R Z1203 u32 32),(R Z4600 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1976,Z5503,Z1976,Z1976⟩,⟨(R u53 Z2808 53),Z6210,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4127,(R Z7427 u80 80),(R u78 Z634 78)⟩,⟨Z1347,(R Z5067 u114 114),Z1347,Z1347⟩,⟨Z2220,(R Z5668 u106 106),Z2220,Z2220⟩,⟨(R u121 Z3028 121),Z6422,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z6696,(R u65 Z25 65)⟩,⟨Z948,(R Z4330 u106 106),Z7663,Z948⟩,⟨(R u79 Z1593 79),(R Z5265 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2448 u103 103),(R Z5801 u48 48),(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u65 Z206 65),Z3609,Z7005,(R u65 Z206 65)⟩,⟨Z1113,Z4510,Z1113,Z1113⟩,⟨(R u4 Z1834 4),Z5412,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z6034,Z2710,Z2710⟩⟩,⟨⟨(R Z462 u14 14),Z3803,Z7238,(R Z462 u14 14)⟩,⟨(R u57 Z1244 57),Z4634,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2056 u48 48),(R (R (R Z5535 u29 29) u48 48) u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2865,Z6258,Z2865,Z2865⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4168 u114 114),(R Z7457 u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1393,(R (R Z5104 u29 29) u103 103),Z1393,Z1393⟩,⟨Z2244,(R Z5692 u48 48),Z2244,Z2244⟩,⟨(R u128 Z3084 128),Z6486,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R Z6781 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4365,Z7707,(R u4 Z980 4)⟩,⟨Z1659,(R Z5297 u48 48),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5823 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3677,(R Z7080 u80 80),(R u78 Z269 78)⟩,⟨Z1131,(R Z4542 u103 103),Z1131,Z1131⟩,⟨(R u53 Z1874 53),Z5451,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6110 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z532 79),Z3861,Z7280,(R u79 Z532 79)⟩,⟨Z1294,(R Z4662 u48 48),Z1294,Z1294⟩,⟨(R u57 Z2093 57),(R Z5555 u29 29),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2920 57),(R Z6310 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4198 u29 29),(R Z7483 u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1426 96),(R (R Z5151 u106 106) u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2291 u106 106),(R Z5727 u103 103),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z6538,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3498,Z6842,(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),(R (R Z4393 u29 29) u48 48),Z7770,(R u68 Z1016 68)⟩,⟨Z1729,(R Z5332 u29 29),Z1729,Z1729⟩,⟨Z2648,(R Z5847 u48 48),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z346 4),Z3722,Z7124,(R u4 Z346 4)⟩,⟨Z1163,(R Z4569 u106 106),Z1163,Z1163⟩,⟨Z1948,(R Z5481 u48 48),Z1948,Z1948⟩,⟨Z2753,Z6158,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3884,Z7388,(R u68 Z580 68)⟩,⟨Z1328,Z4695,Z1328,Z1328⟩,⟨Z2154,(R Z5577 u29 29),Z2154,Z2154⟩,⟨(R u121 Z2945 121),Z6361,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4249,Z7535,(R u65 Z840 65)⟩,⟨Z1498,(R Z5182 u114 114),Z1498,Z1498⟩,⟨Z2334,(R Z5751 u103 103),Z2334,Z2334⟩,⟨(R u128 Z3296 128),Z6578,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6658,(R u1 Z12 1)⟩,⟨(R Z914 u114 114),Z4298,Z7641,(R Z914 u114 114)⟩,⟨(R u96 Z1581 96),(R Z5227 u29 29),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,(R Z5782 u106 106),Z2418,Z2418⟩⟩,⟨⟨(R u68 Z171 68),Z3568,(R Z6943 u80 80),(R u68 Z171 68)⟩,⟨Z1087,Z4480,Z7838,Z1087⟩,⟨(R Z1813 u103 103),(R (R Z5397 u48 48) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2680,Z5986,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z3782,Z7204,(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),Z4608,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1984,(R (R Z5522 u29 29) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6220,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4135 u29 29),(R Z7432 u80 80),(R u79 Z640 79)⟩,⟨Z1365,Z5087,Z1365,Z1365⟩,⟨Z2224,(R Z5673 u48 48),Z2224,Z2224⟩,⟨(R u121 Z3038 121),Z6438,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z6719,(R u65 Z30 65)⟩,⟨Z956,Z4340,Z7671,Z956⟩,⟨Z1597,(R Z5276 u106 106),Z1597,Z1597⟩,⟨(R u128 Z2486 128),(R Z5806 u114 114),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3633,Z7024,(R u65 Z213 65)⟩,⟨Z1117,(R Z4520 u103 103),Z1117,Z1117⟩,⟨(R u68 Z1848 68),(R (R Z5420 u29 29) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u114 114),Z6054,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u78 Z472 78),Z3827,Z7245,(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),Z4639,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,(R (R Z5539 u29 29) u103 103),Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z6273,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4174,(R Z7464 u80 80),(R u78 Z703 78)⟩,⟨Z1398,(R (R Z5108 u29 29) u48 48),Z1398,Z1398⟩,⟨Z2258,Z5698,Z2258,Z2258⟩,⟨(R u128 Z3090 128),Z6501,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3469,(R Z6789 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4374 u29 29),Z7725,(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),Z5307,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u58 58),Z5829,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R Z303 u15 15),Z3689,Z7107,(R Z303 u15 15)⟩,⟨Z1137,(R Z4552 u103 103),Z1137,Z1137⟩,⟨(R u117 Z1905 117),(R (R Z5458 u103 103) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6122,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3868,Z7290,Z546⟩,⟨Z1305,(R Z4674 u114 114),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R (R Z5560 u29 29) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z6322 u80 80),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4212 u103 103),Z7502,(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1431 96),Z5164,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,(R (R Z5733 u48 48) u103 103),Z2295,Z2295⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z6546,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,Z6857,(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),(R (R Z4398 u29 29) u114 114),Z7785,(R u53 Z1030 53)⟩,⟨Z1738,(R Z5339 u29 29),Z1738,Z1738⟩,⟨Z2660,(R Z5854 u114 114),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z353 4),Z3729,Z7139,(R u4 Z353 4)⟩,⟨Z1176,(R Z4573 u106 106),Z1176,Z1176⟩,⟨Z1961,Z5487,Z1961,Z1961⟩,⟨(R u53 Z2757 53),(R Z6174 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3915,(R Z7402 u80 80),(R u68 Z592 68)⟩,⟨Z1334,Z4705,Z1334,Z1334⟩,⟨(R Z2162 u58 58),(R Z5583 u29 29),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3000 57),Z6374,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4254,Z7567,(R u65 Z851 65)⟩,⟨(R (R (R Z1521 u14 14) u29 29) u32 32),Z5187,(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R (R Z1521 u14 14) u29 29) u32 32)⟩,⟨Z2346,(R (R Z5761 u48 48) u106 106),Z2346,Z2346⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6594,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z6668,(R u1 Z16 1)⟩,⟨Z922,Z4309,Z7649,Z922⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5232 u29 29),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2428,(R Z5789 u48 48),Z2428,Z2428⟩⟩,⟨⟨Z175,Z3585,Z6968,Z175⟩,⟨Z1097,(R Z4488 u48 48),Z1097,Z1097⟩,⟨(R Z1817 u103 103),(R Z5402 u48 48),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2689,Z5998,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z424 65),Z3789,Z7220,(R u65 Z424 65)⟩,⟨(R u96 Z1216 96),Z4620,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1998,(R (R Z5526 u29 29) u114 114),Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6228,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4150 u106 106),(R Z7442 u80 80),(R u78 Z685 78)⟩,⟨Z1375,(R Z5092 u106 106),Z1375,Z1375⟩,⟨Z2235,(R Z5681 u114 114),Z2235,Z2235⟩,⟨Z3052,Z6454,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z6734,(R u65 Z34 65)⟩,⟨Z966,Z4349,Z7682,Z966⟩,⟨(R u96 Z1637 96),Z5284,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2494 128),Z5811,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3642,Z7042,(R Z249 u14 14)⟩,⟨Z1123,(R (R Z4528 u48 48) u103 103),Z1123,Z1123⟩,⟨(R u68 Z1857 68),(R (R Z5424 u29 29) u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z6070,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3833,Z7259,(R Z514 u15 15)⟩,⟨(R u121 Z1274 121),(R (R Z4651 u48 48) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2078 u103 103),(R (R (R Z5545 u29 29) u106 106) u114 114),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2898,(R Z6294 u80 80),Z2898,Z2898⟩⟩,⟨⟨(R u79 Z744 79),Z4180,(R Z7471 u80 80),(R u79 Z744 79)⟩,⟨(R Z1417 u32 32),(R Z5114 u29 29),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2268 u48 48),(R (R Z5708 u103 103) u106 106),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 Z3095 128),Z6512,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3473,Z6803,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4380 u29 29) u103 103),Z7745,(R u68 Z1002 68)⟩,⟨Z1706,(R Z5320 u48 48),Z1706,Z1706⟩,⟨Z2623,Z5836,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z321 79),Z3696,Z7113,(R u79 Z321 79)⟩,⟨Z1151,(R (R Z4561 u48 48) u106 106),Z1151,Z1151⟩,⟨Z1924,(R (R Z5466 u48 48) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6130,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3876,(R Z7305 u80 80),(R u4 Z555 4)⟩,⟨(R Z1313 u58 58),(R Z4680 u114 114),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2131 u106 106),(R Z5565 u29 29),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R Z6330 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4224,Z7516,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1438 96),Z5171,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2316 u61 61),(R (R Z5738 u103 103) u114 114),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6554,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3534,Z6876,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4408 u29 29),Z7792,(R u117 Z1058 117)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5362,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2665,Z5865,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3735,Z7168,(R u68 Z372 68)⟩,⟨Z1180,(R Z4578 u106 106),Z1180,Z1180⟩,⟨Z1966,(R Z5491 u48 48),Z1966,Z1966⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6186,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R Z3934 u106 106),(R Z7414 u80 80),(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨Z1338,Z4717,Z1338,Z1338⟩,⟨Z2196,(R Z5655 u103 103),Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z6386,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z875,Z4266,Z7582,Z875⟩,⟨(R u78 Z1532 78),(R Z5201 u48 48),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u62 Z2354 62),(R Z5767 u106 106),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6614,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6682,(R u65 Z21 65)⟩,⟨Z941,(R Z4314 u29 29),Z7655,Z941⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5258 u103 103) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2439,(R (R Z5796 u48 48) u114 114),Z2439,Z2439⟩⟩,⟨⟨(R u1 Z182 1),Z3602,Z6980,(R u1 Z182 1)⟩,⟨Z1101,Z4498,Z1101,Z1101⟩,⟨(R u4 Z1827 4),(R Z5407 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z6014,Z2697,Z2697⟩⟩,⟨⟨Z440,Z3797,Z7232,Z440⟩,⟨(R u96 Z1223 96),(R Z4628 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2033,(R Z5531 u29 29),Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z6246,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4160,(R Z7453 u80 80),(R u78 Z695 78)⟩,⟨Z1389,(R Z5096 u114 114),Z1389,Z1389⟩,⟨Z2239,(R (R Z5687 u48 48) u114 114),Z2239,Z2239⟩,⟨(R (R Z3074 u58 58) u64 64),Z6470,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,Z6758,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4355,Z7694,Z970⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5292 u48 48) u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5818 u48 48),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3649,(R Z7071 u80 80),(R Z254 u14 14)⟩,⟨Z1127,(R Z4536 u103 103),Z1127,Z1127⟩,⟨(R u68 Z1863 68),(R Z5430 u29 29),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6086,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3854,Z7272,(R u79 Z525 79)⟩,⟨(R u121 Z1280 121),(R Z4656 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,(R (R Z5550 u29 29) u106 106),Z2082,Z2082⟩,⟨(R u128 Z2903 128),(R Z6304 u80 80),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4188,(R Z7476 u80 80),(R u79 Z748 79)⟩,⟨(R u96 Z1421 96),Z5137,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2278,(R (R Z5718 u48 48) u103 103),Z2278,Z2278⟩,⟨Z3102,Z6526,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3491,Z6823,(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),(R Z4386 u29 29),Z7760,(R u68 Z1010 68)⟩,⟨Z1720,(R Z5328 u29 29),Z1720,Z1720⟩,⟨Z2637,(R (R Z5842 u48 48) u114 114),Z2637,Z2637⟩⟩,⟨⟨(R u4 Z339 4),Z3713,Z7118,(R u4 Z339 4)⟩,⟨Z1158,(R (R Z4565 u106 106) u114 114),Z1158,Z1158⟩,⟨Z1937,(R Z5475 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6146,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3880,Z7358,(R u4 Z563 4)⟩,⟨Z1319,(R Z4690 u114 114),Z1319,Z1319⟩,⟨Z2141,(R (R Z5569 u29 29) u48 48),Z2141,Z2141⟩,⟨(R u121 Z2939 121),(R Z6344 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z811,Z4236,Z7525,Z811⟩,⟨Z1490,(R Z5177 u48 48),Z1490,Z1490⟩,⟨(R Z2321 u61 61),(R Z5744 u103 103),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u128 Z3246 128),Z6562,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3545,Z6910,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4418 u29 29),Z7810,(R u117 Z1067 117)⟩,⟨Z1773,(R Z5374 u106 106),Z1773,Z1773⟩,⟨Z2669,Z5954,Z2669,Z2669⟩⟩,⟨⟨Z387,Z3750,(R Z7190 u80 80),Z387⟩,⟨Z1186,Z4590,Z1186,Z1186⟩,⟨Z1972,(R Z5496 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z6194,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3959,(R Z7423 u80 80),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1342,Z4726,Z1342,Z1342⟩,⟨Z2212,(R Z5663 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3014 57),Z6409,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z885,Z4282,Z7601,Z885⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5215 u48 48),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u78 Z2378 78),(R (R Z5771 u48 48) u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3321,Z6630,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z6646,(R u1 Z9 1)⟩,⟨Z901,Z4293,Z7637,Z901⟩,⟨(R (R (R Z1576 u15 15) u29 29) u32 32),(R (R Z5224 u29 29) u103 103),(R (R (R Z1576 u15 15) u29 29) u32 32),(R (R (R Z1576 u15 15) u29 29) u32 32)⟩,⟨Z2412,(R (R Z5778 u106 106) u114 114),Z2412,Z2412⟩⟩,⟨⟨(R u68 Z168 68),Z3553,(R Z6937 u80 80),(R u68 Z168 68)⟩,⟨Z1078,(R Z4474 u106 106),Z7828,Z1078⟩,⟨Z1791,(R Z5383 u48 48),Z1791,Z1791⟩,⟨Z2677,Z5974,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3776,(R Z7198 u80 80),(R u1 Z398 1)⟩,⟨Z1205,Z4602,Z1205,Z1205⟩,⟨Z1979,Z5505,Z1979,Z1979⟩,⟨(R u53 Z2809 53),Z6212,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4130,(R Z7428 u80 80),(R u78 Z635 78)⟩,⟨Z1348,Z5072,Z1348,Z1348⟩,⟨Z2221,(R Z5669 u106 106),Z2221,Z2221⟩,⟨(R u121 Z3029 121),Z6426,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,Z6702,(R u65 Z26 65)⟩,⟨Z950,(R Z4332 u106 106),Z7667,Z950⟩,⟨Z1594,(R Z5267 u103 103),Z1594,Z1594⟩,⟨Z2481,(R Z5802 u114 114),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z207 65),Z3613,Z7018,(R u65 Z207 65)⟩,⟨Z1114,(R (R Z4514 u103 103) u106 106),Z1114,Z1114⟩,⟨(R u4 Z1836 4),Z5414,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u114 114),(R Z6042 u80 80),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z464,Z3806,Z7241,Z464⟩,⟨(R u57 Z1245 57),Z4635,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R (R (R Z5536 u29 29) u103 103) u114 114),Z2067,Z2067⟩,⟨Z2878,Z6262,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4169,(R Z7458 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1394,(R (R Z5105 u29 29) u106 106),Z1394,Z1394⟩,⟨Z2245,(R Z5693 u114 114),Z2245,Z2245⟩,⟨(R u128 Z3085 128),Z6493,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,(R Z6782 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4366,Z7708,(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R Z5300 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5825 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3683,Z7083,(R u78 Z274 78)⟩,⟨Z1134,(R Z4544 u103 103),Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z5453,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z6112 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z535,Z3862,Z7284,Z535⟩,⟨Z1299,(R Z4664 u48 48),Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R Z5556 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z6314 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4199 u29 29),(R Z7484 u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1427 96),(R Z5152 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2292 u106 106),(R Z5728 u103 103),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z6541,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3500,Z6845,(R u4 Z151 4)⟩,⟨Z1018,(R (R Z4394 u29 29) u48 48),Z7771,Z1018⟩,⟨Z1734,(R (R Z5333 u29 29) u48 48),Z1734,Z1734⟩,⟨Z2649,(R Z5849 u48 48),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z347 4),Z3725,Z7126,(R u4 Z347 4)⟩,⟨Z1167,(R Z4570 u106 106),Z1167,Z1167⟩,⟨Z1949,(R Z5482 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2754 53),Z6162,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3885,Z7392,(R u68 Z581 68)⟩,⟨Z1329,Z4696,Z1329,Z1329⟩,⟨(R Z2157 u58 58),(R Z5578 u29 29),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2976 121),Z6362,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4250,Z7555,(R u65 Z843 65)⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨Z2342,(R Z5753 u106 106),Z2342,Z2342⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6581,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z6660,(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z4299,Z7646,(R Z915 u114 114)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5228 u29 29) u48 48),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5783 u106 106),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3579,(R Z6944 u80 80),(R u68 Z172 68)⟩,⟨Z1088,Z4482,Z7843,Z1088⟩,⟨(R Z1814 u103 103),(R Z5398 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z5989,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z3784,Z7209,(R u65 Z418 65)⟩,⟨(R u96 Z1210 96),Z4610,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1985,(R Z5523 u29 29),Z1985,Z1985⟩,⟨(R u53 Z2819 53),Z6222,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4142,(R Z7435 u80 80),(R u79 Z641 79)⟩,⟨Z1370,(R Z5088 u29 29),Z1370,Z1370⟩,⟨Z2225,Z5675,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z6442,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z6721,(R u65 Z31 65)⟩,⟨Z958,(R Z4342 u48 48),Z7674,Z958⟩,⟨(R u79 Z1598 79),(R Z5278 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u128 Z2488 128),Z5807,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,Z7031,(R u65 Z214 65)⟩,⟨Z1118,(R Z4522 u103 103),Z1118,Z1118⟩,⟨(R u68 Z1851 68),(R (R Z5421 u29 29) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,Z6058,Z2717,Z2717⟩⟩,⟨⟨(R u78 Z478 78),Z3828,Z7246,(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),Z4640,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,(R (R Z5541 u29 29) u103 103),Z2072,Z2072⟩,⟨(R Z2885 u64 64),Z6274,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4175,(R Z7466 u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1404,(R (R Z5109 u29 29) u114 114),Z1404,Z1404⟩,⟨(R Z2264 u48 48),Z5699,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3091 128),Z6502,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3470,(R Z6791 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4376 u29 29),Z7727,(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u58 58),Z5831,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z304,Z3690,Z7109,Z304⟩,⟨Z1138,(R Z4554 u106 106),Z1138,Z1138⟩,⟨(R u117 Z1907 117),(R Z5461 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6124,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3873,(R Z7295 u80 80),(R u4 Z548 4)⟩,⟨(R Z1310 u58 58),(R Z4676 u114 114),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u121 Z2125 121),(R Z5561 u29 29),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z6324 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4214 u106 106),Z7509,(R u79 Z757 79)⟩,⟨(R u96 Z1432 96),(R Z5165 u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2299,(R (R Z5734 u48 48) u103 103),Z2299,Z2299⟩,⟨Z3211,Z6549,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3506,Z6861,(R u4 Z155 4)⟩,⟨(R Z1044 u29 29),(R (R Z4399 u29 29) u114 114),Z7787,(R Z1044 u29 29)⟩,⟨(R Z1760 u106 106),(R Z5353 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R Z5856 u114 114),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z361 68),Z3730,Z7140,(R u68 Z361 68)⟩,⟨Z1177,(R Z4574 u106 106),Z1177,Z1177⟩,⟨Z1962,(R (R Z5488 u48 48) u114 114),Z1962,Z1962⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6176 u80 80),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z599,Z3926,(R Z7405 u80 80),Z599⟩,⟨Z1335,Z4706,Z1335,Z1335⟩,⟨Z2189,(R Z5585 u29 29),Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z6378,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,(R Z4257 u29 29),Z7574,Z859⟩,⟨(R u96 Z1527 96),Z5189,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2347,(R (R Z5762 u106 106) u114 114),Z2347,Z2347⟩,⟨(R u128 Z3307 128),Z6602,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z6673,(R u1 Z17 1)⟩,⟨Z935,Z4310,Z7650,Z935⟩,⟨(R u96 Z1586 96),(R Z5234 u29 29),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u79 Z2431 79),Z5792,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3586,Z6973,(R u1 Z176 1)⟩,⟨Z1098,(R Z4491 u114 114),Z1098,Z1098⟩,⟨Z1818,(R Z5403 u114 114),Z1818,Z1818⟩,⟨Z2690,Z6002,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z427 65),Z3793,Z7221,(R u65 Z427 65)⟩,⟨(R u96 Z1217 96),(R Z4622 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1999,(R Z5527 u29 29),Z1999,Z1999⟩,⟨(R u117 Z2833 117),(R Z6234 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4152 u106 106),(R Z7444 u80 80),(R u78 Z686 78)⟩,⟨Z1381,Z5093,Z1381,Z1381⟩,⟨Z2236,Z5683,Z2236,Z2236⟩,⟨Z3060,Z6458,Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6736,Z35⟩,⟨Z967,Z4350,Z7685,Z967⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5285 u48 48),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2497 128),Z5813,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3644,Z7050,(R Z250 u14 14)⟩,⟨Z1124,(R (R Z4530 u103 103) u114 114),Z1124,Z1124⟩,⟨(R u68 Z1859 68),(R (R Z5425 u29 29) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3835,Z7265,(R Z515 u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z4652 u48 48) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u103 103),(R (R Z5546 u29 29) u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2900 128),(R Z6298 u80 80),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4185,(R Z7472 u80 80),(R u79 Z745 79)⟩,⟨Z1418,(R Z5128 u106 106),Z1418,Z1418⟩,⟨Z2274,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2274,Z2274⟩,⟨(R u128 Z3096 128),Z6514,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3475,Z6811,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4381 u29 29) u106 106),Z7751,(R u68 Z1004 68)⟩,⟨Z1712,(R Z5321 u114 114),Z1712,Z1712⟩,⟨Z2634,(R (R Z5838 u48 48) u114 114),Z2634,Z2634⟩⟩,⟨⟨(R Z330 u103 103),Z3707,Z7114,(R Z330 u103 103)⟩,⟨Z1153,(R (R Z4562 u48 48) u106 106),Z1153,Z1153⟩,⟨Z1926,(R Z5468 u106 106),Z1926,Z1926⟩,⟨(R u117 Z2745 117),Z6134,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3877,Z7333,(R u4 Z557 4)⟩,⟨(R Z1314 u58 58),(R Z4682 u114 114),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2137,(R (R (R Z5566 u29 29) u48 48) u114 114),Z2137,Z2137⟩,⟨(R u121 Z2936 121),(R Z6334 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4226 u48 48),Z7518,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1439 96),(R (R Z5172 u48 48) u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2318 u61 61),(R (R Z5739 u103 103) u114 114),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6557,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3536,Z6878,(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4410 u29 29),Z7797,(R u117 Z1062 117)⟩,⟨Z1765,(R (R Z5366 u48 48) u103 103),Z1765,Z1765⟩,⟨Z2666,Z5867,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z373 68),Z3737,Z7182,(R u68 Z373 68)⟩,⟨Z1181,(R Z4580 u106 106),Z1181,Z1181⟩,⟨Z1968,(R Z5493 u48 48),Z1968,Z1968⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6188,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),Z3938,(R Z7416 u80 80),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨Z1339,Z4718,Z1339,Z1339⟩,⟨Z2198,(R (R Z5656 u48 48) u103 103),Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6394,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z877,(R Z4270 u103 103),Z7586,Z877⟩,⟨(R u78 Z1534 78),Z5207,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u62 Z2356 62),(R (R (R Z5768 u48 48) u106 106) u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z6616,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6690,(R u65 Z22 65)⟩,⟨Z943,Z4322,Z7656,Z943⟩,⟨Z1590,(R Z5260 u103 103),Z1590,Z1590⟩,⟨(R u79 Z2440 79),(R Z5797 u48 48),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u1 Z186 1),Z3603,Z6986,(R u1 Z186 1)⟩,⟨Z1102,Z4499,Z1102,Z1102⟩,⟨(R u4 Z1828 4),Z5408,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z6018,Z2700,Z2700⟩⟩,⟨⟨Z450,Z3799,Z7234,Z450⟩,⟨Z1231,Z4629,Z1231,Z1231⟩,⟨(R Z2052 u48 48),(R (R (R Z5532 u29 29) u103 103) u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2847 117),Z6250,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4163 u48 48),(R Z7454 u80 80),(R u78 Z696 78)⟩,⟨Z1390,Z5098,Z1390,Z1390⟩,⟨Z2240,(R Z5688 u48 48),Z2240,Z2240⟩,⟨(R (R Z3075 u58 58) u64 64),Z6474,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z6760,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4358,Z7699,(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5293 u48 48),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5819 u48 48),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3651,(R Z7073 u80 80),(R u78 Z262 78)⟩,⟨Z1128,(R Z4538 u103 103),Z1128,Z1128⟩,⟨(R u68 Z1864 68),(R Z5444 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6090,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3858,Z7274,(R u79 Z526 79)⟩,⟨Z1282,(R Z4658 u48 48),Z1282,Z1282⟩,⟨Z2083,(R Z5551 u29 29),Z2083,Z2083⟩,⟨Z2904,(R Z6306 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z749 79),Z4190,(R Z7477 u80 80),(R u79 Z749 79)⟩,⟨Z1422,(R Z5147 u103 103),Z1422,Z1422⟩,⟨Z2287,(R (R Z5719 u103 103) u114 114),Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6533,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3493,Z6825,(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R Z4388 u29 29),Z7763,(R u68 Z1012 68)⟩,⟨Z1723,(R (R Z5329 u29 29) u103 103),Z1723,Z1723⟩,⟨Z2639,(R Z5843 u48 48),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3716,Z7120,(R u4 Z340 4)⟩,⟨Z1160,(R (R Z4566 u106 106) u114 114),Z1160,Z1160⟩,⟨Z1939,Z5476,Z1939,Z1939⟩,⟨(R u117 Z2750 117),Z6148,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3881,Z7365,(R u4 Z564 4)⟩,⟨Z1322,(R Z4692 u114 114),Z1322,Z1322⟩,⟨Z2147,(R (R Z5571 u29 29) u48 48),Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z6350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4238,Z7526,(R u1 Z814 1)⟩,⟨Z1495,(R Z5178 u114 114),Z1495,Z1495⟩,⟨Z2322,(R Z5746 u103 103),Z2322,Z2322⟩,⟨(R u128 Z3247 128),Z6570,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,Z6911,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z4419 u29 29),Z7812,(R u117 Z1069 117)⟩,⟨Z1782,(R (R Z5375 u48 48) u106 106),Z1782,Z1782⟩,⟨Z2671,Z5958,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z3753,(R Z7191 u80 80),(R u1 Z389 1)⟩,⟨Z1189,(R Z4594 u48 48),Z1189,Z1189⟩,⟨Z1973,(R Z5498 u114 114),Z1973,Z1973⟩,⟨(R u117 Z2789 117),Z6198,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3971,(R Z7424 u80 80),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1343,Z4728,Z1343,Z1343⟩,⟨Z2216,(R (R Z5665 u48 48) u106 106),Z2216,Z2216⟩,⟨(R u57 Z3015 57),Z6410,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z887,(R Z4287 u48 48),Z7615,Z887⟩,⟨(R u78 Z1543 78),(R Z5216 u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2383 78),(R (R Z5773 u48 48) u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,Z6634,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z6648,(R u1 Z10 1)⟩,⟨Z911,Z4294,Z7639,Z911⟩,⟨(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R Z5225 u29 29) u106 106),(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R (R Z1577 u15 15) u29 29) u32 32)⟩,⟨Z2413,(R Z5779 u106 106),Z2413,Z2413⟩⟩,⟨⟨(R u68 Z169 68),Z3563,(R Z6940 u80 80),(R u68 Z169 68)⟩,⟨Z1081,(R Z4475 u106 106),Z7833,Z1081⟩,⟨Z1799,(R Z5390 u48 48),Z1799,Z1799⟩,⟨Z2678,Z5978,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z401 1),Z3778,(R Z7199 u80 80),(R u1 Z401 1)⟩,⟨(R Z1206 u32 32),Z4604,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1981,Z5507,Z1981,Z1981⟩,⟨(R u53 Z2810 53),Z6214,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4133 u29 29),(R Z7430 u80 80),(R u79 Z637 79)⟩,⟨Z1349,(R Z5074 u29 29),Z1349,Z1349⟩,⟨Z2222,(R Z5671 u106 106),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z6430,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z6704,(R u65 Z27 65)⟩,⟨Z952,Z4336,Z7669,Z952⟩,⟨(R u79 Z1595 79),(R Z5269 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u128 Z2483 128),(R Z5803 u114 114),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3620,Z7019,(R u65 Z208 65)⟩,⟨Z1115,(R (R Z4516 u103 103) u106 106),Z1115,Z1115⟩,⟨(R u4 Z1837 4),Z5416,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2714 u114 114),Z6046,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z466 u14 14),Z3823,Z7242,(R Z466 u14 14)⟩,⟨(R u57 Z1251 57),Z4636,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2068,(R (R Z5537 u29 29) u103 103),Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z6266,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4170,(R Z7459 u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1396,(R Z5106 u29 29),Z1396,Z1396⟩,⟨Z2250,(R Z5694 u114 114),Z2250,Z2250⟩,⟨Z3086,Z6494,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R Z6784 u80 80),Z88⟩,⟨(R u4 Z984 4),Z4367,Z7719,(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R Z5302 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5827 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z277,Z3684,Z7087,Z277⟩,⟨Z1135,(R Z4550 u103 103),Z1135,Z1135⟩,⟨(R u53 Z1885 53),(R Z5456 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6114,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3863,Z7287,(R u79 Z538 79)⟩,⟨Z1300,(R Z4670 u48 48),Z1300,Z1300⟩,⟨(R u57 Z2102 57),(R Z5558 u29 29),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R Z6316 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4206,Z7499,(R (R u79 Z754 79) u80 80)⟩,⟨Z1429,(R Z5156 u106 106),Z1429,Z1429⟩,⟨Z2293,(R Z5729 u103 103),Z2293,Z2293⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z6542,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,Z6850,(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4395 u29 29) u48 48),Z7778,Z1023⟩,⟨Z1735,(R (R Z5334 u29 29) u114 114),Z1735,Z1735⟩,⟨Z2658,(R Z5851 u48 48),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3726,Z7129,(R u4 Z351 4)⟩,⟨Z1172,(R Z4571 u106 106),Z1172,Z1172⟩,⟨Z1951,Z5484,Z1951,Z1951⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6164,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z586 68),Z3902,Z7393,(R u68 Z586 68)⟩,⟨Z1330,Z4698,Z1330,Z1330⟩,⟨(R Z2159 u58 58),(R Z5580 u29 29),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),Z6366,(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4251,Z7561,(R u65 Z845 65)⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨Z2344,(R (R Z5754 u48 48) u106 106),Z2344,Z2344⟩,⟨(R u128 Z3298 128),Z6582,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z6662,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z4302,Z7647,(R Z916 u114 114)⟩,⟨(R u96 Z1583 96),(R (R Z5229 u29 29) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5785 u106 106),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3581,Z6964,(R u68 Z173 68)⟩,⟨Z1090,(R Z4486 u48 48),Z7849,Z1090⟩,⟨Z1815,(R Z5399 u48 48),Z1815,Z1815⟩,⟨Z2683,Z5990,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z421 65),Z3786,Z7212,(R u65 Z421 65)⟩,⟨Z1212,Z4612,Z1212,Z1212⟩,⟨Z1986,(R Z5524 u29 29),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6224,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4143,(R Z7438 u80 80),(R u78 Z683 78)⟩,⟨Z1372,Z5090,Z1372,Z1372⟩,⟨Z2230,Z5676,Z2230,Z2230⟩,⟨(R u121 Z3040 121),Z6450,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z6725,(R u65 Z32 65)⟩,⟨Z961,(R Z4344 u48 48),Z7676,Z961⟩,⟨(R u96 Z1633 96),Z5281,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2491,Z5808,Z2491,Z2491⟩⟩,⟨⟨Z225,Z3639,(R Z7038 u80 80),Z225⟩,⟨Z1119,(R Z4524 u103 103),Z1119,Z1119⟩,⟨(R u68 Z1853 68),(R Z5422 u29 29),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2718 u114 114),Z6061,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z490 u106 106),Z3829,Z7248,(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),Z4646,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,(R (R Z5543 u29 29) u106 106),Z2076,Z2076⟩,⟨(R u128 Z2894 128),Z6278,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4178,(R Z7468 u80 80),(R u79 Z742 79)⟩,⟨Z1410,(R Z5111 u29 29),Z1410,Z1410⟩,⟨Z2266,Z5702,Z2266,Z2266⟩,⟨Z3092,Z6506,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3471,Z6794,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4378 u29 29) u103 103),Z7728,(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),Z5311,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u58 58),Z5832,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z306 u15 15),Z3691,Z7111,(R Z306 u15 15)⟩,⟨Z1146,(R Z4556 u106 106),Z1146,Z1146⟩,⟨(R u117 Z1914 117),(R Z5463 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6126,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3874,(R Z7298 u80 80),(R u4 Z551 4)⟩,⟨(R Z1311 u58 58),(R Z4678 u114 114),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u121 Z2126 121),(R Z5562 u29 29),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z6326 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4216 u106 106),Z7510,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1433 96),(R Z5166 u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2310,(R (R Z5735 u48 48) u103 103),Z2310,Z2310⟩,⟨(R (R Z3232 u61 61) u64 64),Z6550,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3521,Z6870,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4406 u29 29),Z7789,(R u117 Z1053 117)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5355,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2662,(R Z5859 u114 114),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z366 68),Z3732,Z7141,(R u68 Z366 68)⟩,⟨Z1178,(R Z4575 u106 106),Z1178,Z1178⟩,⟨Z1963,(R Z5489 u48 48),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z3930 u103 103),(R Z7407 u80 80),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1336,Z4707,Z1336,Z1336⟩,⟨Z2194,(R (R Z5653 u103 103) u106 106),Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z6380,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,(R Z4258 u29 29),Z7576,Z864⟩,⟨(R u96 Z1528 96),Z5191,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2348,(R Z5764 u106 106),Z2348,Z2348⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6606,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z6674,(R u1 Z18 1)⟩,⟨Z938,Z4311,Z7653,Z938⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5248 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u79 Z2434 79),Z5793,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u1 Z180 1),Z3587,Z6976,(R u1 Z180 1)⟩,⟨Z1099,Z4493,Z1099,Z1099⟩,⟨(R u4 Z1822 4),(R Z5404 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,Z6006,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z428 65),Z3794,Z7224,(R u65 Z428 65)⟩,⟨(R u96 Z1219 96),(R Z4624 u48 48),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2003,(R Z5528 u29 29),Z2003,Z2003⟩,⟨(R u117 Z2836 117),Z6238,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4154,(R Z7449 u80 80),(R u78 Z687 78)⟩,⟨Z1387,Z5094,Z1387,Z1387⟩,⟨Z2237,Z5684,Z2237,Z2237⟩,⟨Z3072,Z6462,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R Z6749 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,Z4352,Z7688,Z968⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5286 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2502 u80 80),Z5815,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨Z251,Z3645,(R Z7068 u80 80),Z251⟩,⟨Z1125,(R Z4533 u103 103),Z1125,Z1125⟩,⟨(R u68 Z1860 68),(R Z5427 u29 29),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z517,Z3837,Z7268,Z517⟩,⟨(R u121 Z1277 121),(R Z4653 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u103 103),(R (R Z5547 u29 29) u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2901,(R Z6301 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z746 79),Z4186,(R Z7474 u80 80),(R u79 Z746 79)⟩,⟨(R Z1419 u32 32),(R Z5131 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R (R Z5713 u103 103) u106 106),Z2275,Z2275⟩,⟨(R u128 Z3097 128),Z6518,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,Z6820,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4382 u29 29) u106 106),Z7755,(R u68 Z1006 68)⟩,⟨Z1715,Z5322,Z1715,Z1715⟩,⟨Z2635,(R (R Z5839 u48 48) u114 114),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3710,Z7115,Z334⟩,⟨Z1154,(R (R Z4563 u48 48) u106 106),Z1154,Z1154⟩,⟨Z1928,(R Z5472 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6138,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3878,Z7339,(R u4 Z560 4)⟩,⟨Z1316,(R Z4683 u114 114),Z1316,Z1316⟩,⟨Z2138,(R (R Z5567 u29 29) u48 48),Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R Z6338 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4230 u114 114),Z7520,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1444,(R Z5173 u48 48),Z1444,Z1444⟩,⟨(R Z2319 u61 61),(R (R Z5740 u103 103) u114 114),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3237 u61 61),Z6558,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,Z6879,(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z4412 u29 29),Z7801,(R u117 Z1064 117)⟩,⟨Z1770,(R Z5370 u103 103),Z1770,Z1770⟩,⟨Z2667,Z5870,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z3738,Z7185,(R u68 Z379 68)⟩,⟨Z1182,(R Z4586 u106 106),Z1182,Z1182⟩,⟨Z1969,(R Z5494 u114 114),Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z6190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3942,(R Z7417 u80 80),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1340,Z4719,Z1340,Z1340⟩,⟨Z2207,(R Z5659 u103 103),Z2207,Z2207⟩,⟨(R u57 Z3012 57),Z6402,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z879,(R Z4274 u106 106),Z7588,Z879⟩,⟨(R u96 Z1537 96),(R Z5208 u29 29),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u62 Z2365 62),(R (R Z5769 u48 48) u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3317,Z6618,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z6692,(R u65 Z23 65)⟩,⟨Z944,(R Z4326 u103 103),Z7658,Z944⟩,⟨(R u79 Z1591 79),(R (R Z5261 u48 48) u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2443 79),(R Z5798 u48 48),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u1 Z192 1),Z3606,Z6988,(R u1 Z192 1)⟩,⟨Z1103,Z4502,Z1103,Z1103⟩,⟨(R u4 Z1831 4),Z5409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z6022,Z2701,Z2701⟩⟩,⟨⟨Z456,Z3800,Z7235,Z456⟩,⟨Z1235,Z4630,Z1235,Z1235⟩,⟨Z2053,(R (R Z5533 u29 29) u103 103),Z2053,Z2053⟩,⟨(R Z2857 u103 103),Z6253,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4166 u114 114),(R Z7455 u80 80),(R u78 Z697 78)⟩,⟨Z1391,Z5101,Z1391,Z1391⟩,⟨Z2241,(R Z5689 u48 48),Z2241,Z2241⟩,⟨(R Z3076 u58 58),Z6478,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,Z6761,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4359,Z7700,(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5294 u48 48),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5820 u48 48),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3674,(R Z7076 u80 80),(R u78 Z263 78)⟩,⟨Z1129,(R Z4539 u103 103),Z1129,Z1129⟩,⟨Z1865,(R Z5447 u48 48),Z1865,Z1865⟩,⟨(R u53 Z2731 53),Z6094,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z529,Z3859,Z7275,Z529⟩,⟨Z1288,(R Z4659 u48 48),Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R (R Z5552 u29 29) u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2905 128),(R Z6308 u80 80),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4194,(R Z7479 u80 80),(R u79 Z750 79)⟩,⟨Z1423,(R Z5149 u106 106),Z1423,Z1423⟩,⟨(R Z2289 u106 106),(R Z5722 u103 103),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6534,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3495,Z6826,(R u4 Z146 4)⟩,⟨(R u68 Z1013 68),(R Z4390 u29 29),Z7764,(R u68 Z1013 68)⟩,⟨Z1724,(R (R Z5330 u29 29) u106 106),Z1724,Z1724⟩,⟨Z2645,(R Z5844 u48 48),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z341 4),Z3719,Z7122,(R u4 Z341 4)⟩,⟨Z1161,(R (R Z4567 u106 106) u114 114),Z1161,Z1161⟩,⟨Z1942,Z5477,Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z6150,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3882,Z7384,(R u4 Z566 4)⟩,⟨Z1325,Z4693,Z1325,Z1325⟩,⟨Z2149,(R (R Z5574 u29 29) u114 114),Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z6354,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4242,Z7527,(R u1 Z817 1)⟩,⟨Z1496,(R Z5179 u114 114),Z1496,Z1496⟩,⟨Z2323,(R Z5747 u103 103),Z2323,Z2323⟩,⟨Z3263,Z6574,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,Z6914,(R u68 Z165 68)⟩,⟨Z1070,(R Z4420 u29 29),Z7819,Z1070⟩,⟨Z1787,(R (R Z5376 u106 106) u114 114),Z1787,Z1787⟩,⟨Z2672,Z5962,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R Z7193 u80 80),(R u1 Z392 1)⟩,⟨Z1192,(R Z4596 u48 48),Z1192,Z1192⟩,⟨Z1974,Z5500,Z1974,Z1974⟩,⟨Z2806,Z6202,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z631 78),Z4122,(R Z7425 u80 80),(R u78 Z631 78)⟩,⟨Z1344,(R Z5059 u29 29),Z1344,Z1344⟩,⟨Z2217,(R (R Z5666 u106 106) u114 114),Z2217,Z2217⟩,⟨(R u121 Z3026 121),Z6414,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z888,(R Z4288 u48 48),Z7619,Z888⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R u78 Z2389 78),(R (R Z5774 u106 106) u114 114),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3325,Z6638,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37602 ok37602)

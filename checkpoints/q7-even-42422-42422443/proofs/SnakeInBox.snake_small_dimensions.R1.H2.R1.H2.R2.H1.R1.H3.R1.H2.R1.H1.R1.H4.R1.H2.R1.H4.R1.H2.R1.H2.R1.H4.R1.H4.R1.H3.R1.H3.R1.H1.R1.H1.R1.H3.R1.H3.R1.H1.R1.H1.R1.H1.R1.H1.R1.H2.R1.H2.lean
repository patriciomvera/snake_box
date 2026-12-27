import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 138546787237916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 963882476215304246) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 7674638246268285353998) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 86870479028254) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1134993975837900830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8486457149184428113996) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 7969786155846221561878) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 102261024309255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 8486340038001930223660) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976533143) (lf 103364025933844) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 15570796648) (lf 3162383) (lf 3162383))) (node (node (lf 156132597514260) (lf 94564040146972) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823216672815) (lf 126450682937390) (lf 69823216672815) (lf 69823216672815)) (node (lf 811043) (lf 1044959922079203408) (lf 811043) (lf 811043)) (node (lf 3473729) (lf 972880885416919088) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 138546787336220) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1144031961552699446) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 84672327663636) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743115) (lf 98964972404782) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 954849988058923038) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 117654187327566) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 118757591285786) (lf 1007707) (lf 1007707))) (node (node (lf 954862087049461892) (lf 8926265422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622761) (lf 94564443177004) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 2056380) (lf 14564384921) (lf 14564384921)) (node (lf 3195163) (lf 14765654096) (lf 3195163) (lf 3195163))) (node (node (lf 87421577519247) (lf 138546786975772) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 139646433230894) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040484) (lf 101164465455116) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457357) (lf 8560226095687728234544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 8925855772) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 774706003769131038) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 102261024473146) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 990882087907393556) (lf 17114718439) (lf 17114718439))) (node (node (lf 711647915559436422) (lf 918833285130780677) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3959857203) (lf 1035914782559649822) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1026937269984641108) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529118) (lf 101166210285606) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910037) (lf 125353251864672) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 98962489376814) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1044959919126413348) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 990893084097576996) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 5234933788) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 918833286473154612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 936852085981970444) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 1044939579771912254) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384581) (lf 125353386082332) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 6862999530218191224862) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1144016568389943354) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 90170020102166) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 6040240135) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 94564442816556) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 138546787385434) (lf 65427317923927) (lf 65427317923927)) (node (lf 3416479) (lf 127555160834096) (lf 3416479) (lf 3416479))) (node (node (lf 50029725442067) (lf 86866653331484) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 954865381221548078) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 1022425979412856888) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 846777896155938854) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499043) (lf 1135009369000722460) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1135006070466101300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 12617629710) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 8191291225207982391364) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 92370185240710) (lf 116554675683356) (lf 92370185240710) (lf 92370185240710)) (node (lf 7047159881) (lf 6040436790) (lf 7047159881) (lf 7047159881)) (node (lf 893029) (lf 990893082621181966) (lf 893029) (lf 893029))) (node (node (lf 11476787339) (lf 1144001175831429150) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 837756398149779486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465169) (lf 963882476886474828) (lf 5436465169) (lf 5436465169)) (node (lf 8523800663) (lf 990893083158052886) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004497941) (lf 1135009369605242938) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 918828888426643500) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917878962077846) (lf 15234940950) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326223) (lf 14765506622) (lf 3326223) (lf 3326223))) (node (node (lf 17044242358287) (lf 1144008871808172060) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819316894) (lf 116554675683374) (lf 12819316894) (lf 12819316894)) (node (lf 1859747) (lf 127558584336488) (lf 1859747) (lf 1859747)) (node (lf 3359043) (lf 7969849220534656024624) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 138546787385372) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 139646433181750) (lf 6107521035) (lf 6107521035)) (node (lf 1135037413527748780) (lf 96766955749396) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 774698310208405636) (lf 112159112134702) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703017) (lf 1026907583170592798) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 6443188302) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 855787293628678170) (lf 2056379) (lf 2056379))) (node (node (lf 84022336846697872777953286) (lf 138547391594574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 1026915279752134700) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 15235416144) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490077) (lf 122060286967896) (lf 3490077) (lf 3490077))) (node (node (lf 122606218076303) (lf 918833285130780700) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 963869282075590708) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127207) (lf 108861046964236) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440975) (lf 936852088934760504) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1237127) (lf 98964972404764) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 86865042849822) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 954865381624414266) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726385) (lf 990888684977258516) (lf 7315726385) (lf 7315726385))) (node (node (lf 86871016292486) (lf 954862085975212084) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170915) (lf 1035914782559698974) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1035944469373648980) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457101795695841518534718) (lf 114360350015526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972893717) (lf 139647037456480) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1144013269854748718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 936839988602601510) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375405) (lf 1044938478649671716) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 6442893340) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 98962489589812) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 6493920524759159963662) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 999906882033008708) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 139646432673797) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 810734800385507358) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139655) (lf 1144016568389992506) (lf 44535523139655) (lf 44535523139655)) (node (lf 679987) (lf 12617695254) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 125353251864630) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 810742496966901804) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1144039658134208608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 114361557975096) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 1026907583170199580) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 1035930175722176558) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 127558584074344) (lf 140202699579551) (lf 140202699579551)) (node (lf 3473719) (lf 990896382766727206) (lf 3473719) (lf 3473719))) (node (node (lf 125905692598437) (lf 963882476215304220) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1144013269855109172) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 114358739402766) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539301) (lf 999920076843630662) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 117653784674332) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638012103) (lf 138546787237942) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 8191210130727875624974) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 94566925910060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 9371783745845017919518) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223377) (lf 1144026463994593356) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 990906277297782806) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 954875280114745420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1026915279751987244) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1022439171270885398) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277077) (lf 14765555780) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915343) (lf 112155286683676) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650796044446) (lf 117654187327534) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 6051198665889813790732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 7674728336952530599984) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1135033558256893980) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1135032458745249846) (lf 1679437) (lf 1679437)) (node (lf 909391) (lf 107762072190996) (lf 909391) (lf 909391))) (node (node (lf 1171471) (lf 8926216238) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 954849988461625374) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 126450683084878) (lf 14430134419) (lf 14430134419)) (node (lf 208915598884980) (lf 96768029491236) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 118208171548823) (lf 1135023663256404052) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104749883086422042) (lf 9371972904725949218860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 15235530846) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522847) (lf 127558247841886) (lf 3522847) (lf 3522847))) (node (node (lf 122608365592727) (lf 98962086723612) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161633475) (lf 7896044232040197341236) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 122055186694156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424597) (lf 7674728341350577111096) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335889) (lf 102263641554972) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 963857187447619614) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 963872580879171642) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260282928) (lf 936852086518841364) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 9371972897029367824414) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510330671253) (lf 9372081013107238862932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555359906676926) (lf 127554489745446) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563877015) (lf 1135033558861054054) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 116553870131246) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 103365904982064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 990906278237306916) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 139646432886812) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 954862083492184116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1049465172316979368) (lf 846759202847375374) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3318163) (lf 999917877149286488) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 774706006386376734) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 9371756724247253647390) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 954875276826361932) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 118757322850326) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 139646432886791) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 94563234922540) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 15234859020) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 127555697705016) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776331) (lf 94561087356956) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 954875276826345518) (lf 4228243487) (lf 4228243487)) (node (lf 17047478430) (lf 1044959921273897028) (lf 17047478430) (lf 17047478430)) (node (lf 3391803) (lf 8191291208715307974694) (lf 3391803) (lf 3391803))) (node (node (lf 8412490009117514285188) (lf 1135019264605519900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 963872580610506806) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941707) (lf 127552879132686) (lf 1941707) (lf 1941707)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 1135024762163740700) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 117653784674358) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 990906276760911886) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217805837) (lf 94566926254124) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743823) (lf 918821191442595870) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027423888) (lf 116554273030222) (lf 14027423888) (lf 14027423888)) (node (lf 1777849) (lf 101165404979226) (lf 1777849) (lf 1777849))) (node (node (lf 117110136283283) (lf 1144026464464650316) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 8486457131592242069548) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210438467608) (lf 15235072038) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227927) (lf 14765572166) (lf 3227927) (lf 3227927))) (node (node (lf 52231030431767) (lf 6040174620) (lf 52231030431767) (lf 52231030431767)) (node (lf 21475344440) (lf 138546787336238) (lf 21475344440) (lf 21475344440)) (node (lf 107598678076771388835266596) (lf 82472767504396) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 8560181059691454447664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 94566925828124) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 6862963501421172195358) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 7896125300132025040954) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 14765162516) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 138547391594542) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879645328) (lf 963857188119035934) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486623812) (lf 963886874932985940) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980484285) (lf 14765293604) (lf 16980484285) (lf 16980484285))) (node (node (lf 963853893275631750) (lf 117656804655190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 98961281417262) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244372) (lf 1022418281489170468) (lf 16913244372) (lf 16913244372)) (node (lf 3227941) (lf 7010555471708161441828) (lf 3227941) (lf 3227941))) (node (node (lf 999903581552459926) (lf 1135006070465789980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021443) (lf 8486340042399976734772) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071984270166999238) (lf 7010555458514021908492) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3178841) (lf 999920075904106552) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384583) (lf 117656804573212) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1035914782559289374) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 102261024571450) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 8191210134026410508308) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 112159112134710) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 94563234857004) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 990909030104334484) (lf 1135024762163822678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 114361021104176) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667668) (lf 810734797835190300) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916332548268) (lf 125351036895278) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 124809335144496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457327) (lf 7010555472807673069606) (lf 3457327) (lf 3457327))) (node (node (lf 88253503491431971867082756) (lf 963872580610506780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9298122882434240004148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892971) (lf 90169483231246) (lf 892971) (lf 892971)) (node (lf 3473761) (lf 7674737355146901635140) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2885787659) (lf 837756401169678366) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 86867458834462) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1026932871938031692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 137454121795762) (lf 7305658333195195957270) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12013723795) (lf 954865384644313146) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 1135001672419295276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441649815) (lf 1022421578547707918) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 13960183888) (lf 3195149) (lf 3195149))) (node (node (lf 102265185853578) (lf 918828887084204060) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576148511) (lf 117653516173358) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556818512) (lf 1044959921408114758) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522875) (lf 990893084902883376) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 6040436764) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1135009369000722486) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 7674593210272011567118) (lf 1958059) (lf 1958059)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 139646433083420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 112156629106742) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7969786151448175050766) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 1035914784774340638) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1144001175226859550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 9298113888429124780108) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 990888685111476246) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 102263641866298) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7822338316140471222316) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176198) (lf 124807187431444) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211535) (lf 108864402407486) (lf 3211535) (lf 3211535))) (node (node (lf 156132597514252) (lf 94564442800156) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823216672799) (lf 138546787237934) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 999917871176597592) (lf 1876195) (lf 1876195)) (node (lf 3506497) (lf 999902483181191216) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 139646433181724) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 6443188278) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 7674539170375017906196) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 8925921326) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719405) (lf 963857187447881758) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 1035945568885194830) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 14765211674) (lf 1007675) (lf 1007675))) (node (node (lf 954862087250813060) (lf 9060483150) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 1026915279752085548) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 15235268670) (lf 14564368585) (lf 14564368585)) (node (lf 3277083) (lf 122059750096976) (lf 3277083) (lf 3277083))) (node (node (lf 105014032031895) (lf 139646432821276) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 1135033558256893998) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 12617613324) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490125) (lf 990910677089189936) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 3087237127) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 9297933719155262193694) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1035930175722340410) (lf 114912724082829) (lf 114912724082829)) (node (lf 17047609574) (lf 846773496901402644) (lf 17047609574) (lf 17047609574))) (node (node (lf 711647915559436422) (lf 918833288956182580) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3557187619) (lf 1134993975838195742) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530389) (lf 1135023662652145748) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529086) (lf 12617826342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410071) (lf 138546787385349) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 1026919677798285358) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1022413883576811558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 8560118002699601379364) (lf 3227943) (lf 3227943))) (node (node (lf 87650737709102135901454371) (lf 116553870131228) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681115941660810297348) (lf 9371864822732938641460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 1044938477039058956) (lf 7047274597) (lf 7047274597)) (node (lf 3342681) (lf 936856487249707076) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 126452897726492) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 810734799580200990) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 1026922976333529146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 91269531746326) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 9060433974) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1026915279751725100) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 139646433230938) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 12617973816) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442059) (lf 954849988058529820) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341815) (lf 963872580610506798) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 104466221916222) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 7674674288259443916838) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565667) (lf 1144016568389681180) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1144013269855060020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 104463134605326) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 8560226106682844512324) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 1026937269984591900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 6443089974) (lf 13490512069) (lf 13490512069)) (node (lf 1024109) (lf 972880883135217678) (lf 1024109) (lf 1024109))) (node (node (lf 13624270987) (lf 94566925844524) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 837756398552432670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 9298122895628379537484) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 882808891124514838) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 1144016568860000314) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 9371864818334892130348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1022421579084578838) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178773) (lf 122058542137406) (lf 3178773) (lf 3178773))) (node (node (lf 34636696870935) (lf 98959536537628) (lf 34636696870935) (lf 34636696870935)) (node (lf 17047216314) (lf 1135023662652096558) (lf 17047216314) (lf 17047216314)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 3490115) (lf 990896383437815856) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 139646433230876) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 125351037239350) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 8926117934) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401453) (lf 1035914782559551518) (lf 401453) (lf 401453)) (node (lf 14295916739) (lf 138546787336270) (lf 14295916739) (lf 14295916739)) (node (lf 2072701) (lf 936852086921494554) (lf 2072701) (lf 2072701))) (node (node (lf 84023517438318590189256710) (lf 139647037456462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751532957909034) (lf 1135001672419639340) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 15235481688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522845) (lf 127557845188696) (lf 3522845) (lf 3522845))) (node (node (lf 122608365592731) (lf 98961281417244) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161584323) (lf 98962086740020) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 114358605185036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457359) (lf 1044938479991849016) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 98965106622492) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 837756396002197534) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 954865382027067450) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047094321) (lf 8191147083631627206676) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187857) (lf 963869285229969460) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1134993975838244894) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 1135023662652194900) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718431) (lf 118758396592166) (lf 17114718431) (lf 17114718431))) (node (node (lf 5973155865) (lf 1135032459349426276) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 102258474139694) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001999) (lf 1044959919260631078) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391789) (lf 8191210142822503530532) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 125351036895260) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1135006070466002996) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257833) (lf 8191020979543525720078) (lf 15638257833) (lf 15638257833)) (node (lf 3473755) (lf 936857586761334854) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 139646903238684) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 810734800788160542) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784587) (lf 8486529196882861523002) (lf 52232238784587) (lf 52232238784587)) (node (lf 111830139851395718072385586) (lf 104463671476246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 126452763508790) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 810742497369554988) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1135033558256894048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 118759604551736) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707979) (lf 1035914782559158300) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 1135009369000722478) (lf 4228309039) (lf 4228309039)) (node (lf 17047478486) (lf 1022425979815510078) (lf 17047478486) (lf 17047478486)) (node (lf 3277113) (lf 8191210143922015158310) (lf 3277113) (lf 3277113))) (node (node (lf 125906229469349) (lf 112156226453532) (lf 125906229469349) (lf 125906229469349)) (node (lf 963880284776317062) (lf 9298194940028278063156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 118756785979406) (lf 1958125) (lf 1958125)) (node (lf 3359079) (lf 8191327260602071187536) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 117654187327516) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 116554273030198) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 7305793436785970806798) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 837764097616855084) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 918821190637289502) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1026932871938179148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13798732086115580952630) (lf 8191291199919214952470) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 83418980840614172431630340) (lf 112159112298572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1144008871808450604) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1044959918186889238) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293461) (lf 122058944790596) (lf 3293461) (lf 3293461))) (node (node (lf 52231030431771) (lf 5234868252) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228325425) (lf 1135024762163740718) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 8560172052492199690288) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 1144040757645852700) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 1144039658134208566) (lf 44535388921869) (lf 44535388921869)) (node (lf 909359) (lf 108861583835156) (lf 909359) (lf 909359))) (node (node (lf 43433863553039) (lf 8926265390) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879678120) (lf 954849988864278558) (lf 11879678120) (lf 11879678120)) (node (lf 963886882651390098) (lf 138546787385422) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 208915598884972) (lf 12617809956) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 118208171532435) (lf 1144030862041055237) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 98959670804526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717709) (lf 15571116136) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359011) (lf 7674593222366639472676) (lf 3359011) (lf 3359011))) (node (node (lf 122608365592719) (lf 98962489376796) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 837768492777685044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 127552744914956) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 990900782021263416) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 112159246352412) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 86867458768926) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 963872581281824826) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 120958896734228) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3288473613) (lf 1144013270325116980) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9371981904228622581790) (lf 1482805) (lf 1482805)) (node (lf 990910679573217476) (lf 117654187360342) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2089213) (lf 101166881374256) (lf 2089213) (lf 2089213))) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 117653515976750) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 1022421580829409328) (lf 53332689936415) (lf 53332689936415)) (node (lf 3359023) (lf 1044956070835716132) (lf 3359023) (lf 3359023))) (node (node (lf 55528894275619) (lf 918836583665713180) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 9371900851529957670964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 7305586271203111387150) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 990906279982137406) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 86870478667806) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 837756396002263070) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 963882476215320652) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859795) (lf 14765178902) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 139647037456438) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 954857684640120876) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 1022425976460066828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 12752224318) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 810742494416699420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 963882476215304238) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 1022435875957178438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 846777896827027504) (lf 3440955) (lf 3440955))) (node (node (lf 8412526037914533249156) (lf 1144026463994478620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 102260621656118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 7674584203072756809742) (lf 1941675) (lf 1941675)) (lf 3359083)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1144031961552699420) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 117654187327542) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 8191327224318187470862) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 1026915281966759980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 918821191845249054) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027391120) (lf 116554675683406) (lf 14027391120) (lf 14027391120)) (node (lf 15571026104) (lf 12617728026) (lf 15571026104) (lf 15571026104))) (node (node (lf 117110136316053) (lf 1144026463994478599) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 9371900847131911159852) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210304249880) (lf 15235153968) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277079) (lf 122059079008326) (lf 3277079) (lf 3277079))) (node (node (lf 52231030431759) (lf 6442827804) (lf 52231030431759) (lf 52231030431759)) (node (lf 21475344432) (lf 139646433181742) (lf 21475344432) (lf 21475344432)) (node (lf 130307766132901) (lf 846759202713157644) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375437) (lf 7969930285327948841008) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 94560953008135) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 774706002561171486) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 918836585008037946) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 122055723565076) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 139646903238702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318323159184) (lf 9371909846634584522782) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544308436063486623764) (lf 8412679184486756958292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980353213) (lf 122056797306916) (lf 16980353213) (lf 16980353213))) (node (node (lf 963857191877664902) (lf 1144031962157006934) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399648923) (lf 954862082686615598) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 124807187562532) (lf 16913244364) (lf 16913244364)) (node (lf 3309861) (lf 7674638258362913259556) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552459918) (lf 1144013269854748700) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55530505183301) (lf 9371783757939645825076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 990888684440387596) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211609) (lf 1044956072177893432) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646727) (lf 9060433948) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292772) (lf 1134993975837835294) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960629901) (lf 1026922976333479994) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 7674728321559367811092) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 116557158711350) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 954857684640055340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 990910679573102740) (lf 1144031961552781398) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 118759067680816) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 86865042718748) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 138546787041326) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909938719) (lf 1044959919931719728) (lf 52232909938719) (lf 52232909938719)) (node (lf 3375413) (lf 990888686185218086) (lf 3375413) (lf 3375413))) (node (node (lf 88255274378863047984037892) (lf 102260621656092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 9371909858729212428340) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909411) (lf 91268994875406) (lf 909411) (lf 909411)) (node (lf 3490145) (lf 8191246189211708604484) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1812062219) (lf 86870478929950) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884133) (lf 86867861487646) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364581849158054887438) (lf 1135019264605536332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566565) (lf 7674593214670058078230) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 837764093925867564) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631495) (lf 936826794463068174) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 14497054808) (lf 3244301) (lf 3244301))) (node (node (lf 102264984453258) (lf 94563234840604) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 6040436782) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 1022435876628267088) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 8560118009296671146032) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 6443089948) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1144016568389681206) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 990883187016384526) (lf 1859787) (lf 1859787)) (lf 3375473))))) (node (node (node (node (node (lf 548871) (lf 3539313) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 963886874261880860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1144026463994478646) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 990888684574605326) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 1134993976576671774) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 837756397344473118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 9371900864724097204300) (lf 5436465229) (lf 5436465229)) (node (lf 7852433461) (lf 846777895082197014) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 1026922978548154426) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176150) (lf 1022424877485293588) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244303) (lf 114361960628286) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1035922479140667420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216607263) (lf 139646433083438) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022439175700070488) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 7231979457584931782704) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 125351037239324) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 125351037190198) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 90169885884436) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 9060139054) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 86867459031070) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 1135024762163740750) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 122056126218266) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 125353251864654) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1035922479141044268) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 15235317828) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 127557308317776) (lf 3375389) (lf 3375389))) (node (node (lf 122606218076311) (lf 98959670804508) (lf 122606218076311) (lf 122606218076311)) (node (lf 97322144410151951708749891) (lf 918833285130797108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1044961022799544484) (lf 104463000387596) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359055) (lf 999920075367235632) (lf 3359055) (lf 3359055)))) (node (node (node (lf 581639) (lf 9060073500) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 9371720695450234617886) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 1135009369000886330) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944145) (lf 7305703368091958116372) (lf 7449944145) (lf 7449944145))) (node (node (lf 79174434898054) (lf 918833285130780679) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959873587) (lf 1144001175227154462) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1144030862041104468) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902398014) (lf 104464745218086) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893719) (lf 138547391594592) (lf 5972893719) (lf 5972893719)) (node (lf 102816351084699) (lf 1035926877187244078) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 1022421580158320678) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 855787294299766820) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 117653515976732) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 954862082686828596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274569) (lf 990906276626694156) (lf 7047274569) (lf 7047274569)) (node (lf 3359067) (lf 972885284268736580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 138547391594524) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 7822230222052832739358) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1035930175722487866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 96767089967126) (lf 811091) (lf 811091))) (node (node (lf 936845489248256140) (lf 8926265398) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996995749) (lf 1135001672419229740) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1144039658134208602) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 104465953177656) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 86867458637852) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 102260621656110) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 124809066807384) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408183) (lf 8560118003799113007142) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436579) (lf 112155421147164) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1026919677798645812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007659) (lf 107761669537806) (lf 1007659) (lf 1007659)) (node (lf 3457381) (lf 8191291226307494019142) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 1035944469373550620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 125351037091894) (lf 14027399367) (lf 14027399367)) (node (lf 893005) (lf 999902480899489806) (lf 893005) (lf 893005))) (node (node (lf 11476885643) (lf 94567060062252) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 8412553054010376405022) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 9371909871923351961676) (lf 5436448785) (lf 5436448785)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 1144016568994218042) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 94564040425516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 108864805060676) (lf 3195157) (lf 3195157))) (node (node (lf 52228882915351) (lf 3624255516) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650796044446) (lf 1144030862041055278) (lf 139650796044446) (lf 139650796044446)) (node (lf 59930430971941) (lf 846754804666581004) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195205) (lf 8191210149419573297200) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1135032458745249820) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 138546787385398) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 12617678868) (lf 909415) (lf 909415))) (node (node (lf 918828891447050372) (lf 116557158711342) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401449) (lf 1134993975838097438) (lf 401449) (lf 401449)) (node (lf 14295916691) (lf 139646433181774) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756268) (lf 990906277566218266) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84023517546408279848181766) (lf 116557293027412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104751532957909018) (lf 1144008871808598060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 1859804) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3359007) (lf 14899970142) (lf 3359007) (lf 3359007))) (node (node (lf 105014031999119) (lf 954862082686615580) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 98962489393204) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 118756651761676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 7674701319752812838968) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 8925921308) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 86866653462558) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 8486457139288823463994) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 990893083023835156) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1140973581) (lf 98964972765236) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1144001175227203614) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 1144030862041153620) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114718399) (lf 14765309990) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 112155286749230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 828759095103651888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 7674728330355460833316) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 126450682740764) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 1144013269854961716) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241481) (lf 82472901722126) (lf 15638241481) (lf 15638241481)) (node (lf 3490139) (lf 999913479102775376) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 139646432673799) (lf 1646745) (lf 1646745)) (node (lf 103915728511141) (lf 8412526032412612132894) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139599) (lf 9298194943326812946490) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056419) (lf 107762206408726) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 126452897726518) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 9371756731943835041836) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1144040757645852768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 14765457464) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1134993975837704220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309023) (lf 1144016568389681198) (lf 4228309023) (lf 4228309023)) (node (lf 14967029918) (lf 1022431477776384068) (lf 14967029918) (lf 14967029918)) (node (lf 3309881) (lf 7674728331454972461094) (lf 3309881) (lf 3309881))) (node (node (lf 125906229502117) (lf 112156629106716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 102259816349750) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 14765113358) (lf 1941731) (lf 1941731)) (node (lf 3408231) (lf 999920077514719312) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1026938369496236060) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 116554675683382) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 7674728318260832927758) (lf 7315693613) (lf 7315693613))) (node (node (lf 42333143932939) (lf 94566926106668) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637904994319) (lf 7822338308443889827870) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027423944) (lf 1135019264605683788) (lf 14027423944) (lf 14027423944)) (node (lf 1908953) (lf 91269800181786) (lf 1908953) (lf 1908953))) (node (node (lf 83418980840616371454885892) (lf 1135019265209892940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 954857685043019820) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 15234973722) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 127556503011396) (lf 3162391) (lf 3162391))) (node (node (lf 34636696838159) (lf 116553870065692) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021652528) (lf 1144031961552699438) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280612) (lf 846758103201513484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 565253) (lf 86870344319004) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 918836583800078394) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 114359142055956) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863667727) (lf 125353251864622) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318323159184) (lf 9298113863140357341214) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 139646433230926) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 104464611000356) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 1144030862041055239) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559987) (lf 837768490630152238) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553297895628) (lf 1022408385884373028) (lf 138553297895628) (lf 138553297895628)) (node (lf 3424547) (lf 6789194542823244169252) (lf 3424547) (lf 3424547))) (node (node (lf 855771350710796430) (lf 1026919677798285340) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 837768493180338228) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 846767998806310924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 990906279579484216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 9060335644) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 86867861422110) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 9298122885732774887482) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657384043480219696) (lf 999902481302142996) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5435957261) (lf 102263507337270) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 9372080983420424912926) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217428) (lf 1135024762163773526) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2081020) (lf 12617908272) (lf 2081020) (lf 2081020))) (node (node (lf 14563877013) (lf 774706000279355420) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 6040240174) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 936845486160740400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408175) (lf 6789194543922755797030) (lf 3408175) (lf 3408175))) (node (node (lf 55528894308389) (lf 102259816349724) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 963869282344288308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 8191029986742780477454) (lf 893027) (lf 893027)) (node (lf 3408225) (lf 8191291221909447508030) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006739467) (lf 810734803405406238) (lf 1006739467) (lf 1006739467)) (node (lf 130304812916909) (lf 86866653528094) (lf 130304812916909) (lf 130304812916909)) (node (lf 43435743043599) (lf 112156226469964) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 122055857782806) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 102263641718842) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 94564040228908) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610110881991) (lf 15234875406) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 13154877508) (lf 3326217) (lf 3326217))) (node (node (lf 86871821664394) (lf 94561624227868) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 112156629106734) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 124809335324742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473723) (lf 7010591507102250238000) (lf 3473723) (lf 3473723))) (node (node (lf 8412526040113556504708) (lf 116553870327836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 102261024309302) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 846767998940528654) (lf 1958115) (lf 1958115)) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 6443188252) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1035945568885194806) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 999920073085534222) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 9298077834343338311710) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912656949392) (lf 1144030862041055310) (lf 114912656949392) (lf 114912656949392)) (node (lf 1024123) (lf 104463939911706) (lf 1024123) (lf 1024123))) (node (node (lf 810731505810817156) (lf 117656804573262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 963864884297777196) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 15235219512) (lf 14564384981) (lf 14564384981)) (node (lf 3293463) (lf 127556637229126) (lf 3293463) (lf 3293463))) (node (node (lf 10551960982613777399830) (lf 125351036829724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926021652528) (lf 126450683084846) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108474179749) (lf 91268860657676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 990906279042613296) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 94567060045852) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 7822194193255813709854) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124496039062568972) (lf 8486421110491804434490) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 127553281785876) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044590043142) (lf 98964972421172) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 86867861782558) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 9371909876321398472788) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1139548160517701820) (lf 127554355527716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 963857191810515078) (lf 9060483162) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 963869282075574318) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297895628) (lf 1022425978070679588) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326245) (lf 990888686051000356) (lf 3326245) (lf 3326245))) (node (node (lf 999903581552427150) (lf 102258474139676) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55531042086981) (lf 918833285265195060) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044962122311188646) (lf 855787292689154060) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227993) (lf 882809993186279486) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 9060483100) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292748) (lf 1144001175226794014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132676) (lf 1035930175722438714) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 990906277163565076) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 117656670355510) (lf 14026940559) (lf 14026940559)) (node (lf 11363716796102272647188) (lf 963864884029014060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1761367) (lf 125351037239386) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 14765391920) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 837756396002066460) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198956) (lf 139646432886830) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 124807187726392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 8191147093527231856678) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 102261024309276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 98962489688116) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 96766553096206) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885804043) (lf 954849991481524254) (lf 2885804043) (lf 2885804043)) (node (lf 130303739076749) (lf 1026907583170396190) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1144026463994495052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 846773497035620374) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 102263641817146) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 837764094731173932) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 15234924564) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 1802428) (lf 3260685) (lf 3260685))) (node (node (lf 837756402512576650) (lf 954857684640038940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 6443089966) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 120960238510160) (lf 843875) (lf 843875)) (node (lf 3375425) (lf 855787295105073200) (lf 3375425) (lf 3375425))) (node (node (lf 30239724199971) (lf 125351037091868) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028807) (lf 112155421147190) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 8191102044336818536462) (lf 1859755) (lf 1859755)) (lf 3408241))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 116554273030172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 117653516173366) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 8191147080333092323342) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 1144001175697211422) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 7822257243650597011486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 963882476483821644) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 7674674279463350894614) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 1035930177802911802) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 918828888023990316) (lf 34638307581975) (lf 34638307581975)) (node (lf 972895731106496662) (lf 1022425976996937748) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260687) (lf 118760007204926) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 1135001672419213340) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 116554273030190) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 1044959922616074328) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 7674701315354766327856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 126450683084828) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 138546787336246) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 91269397528596) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 102263507337262) (lf 112711552868493) (lf 112711552868493)) (node (lf 401455) (lf 86867861684254) (lf 401455) (lf 401455)) (node (lf 6107586627) (lf 1144031961552699470) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 127553684439066) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 126452897726542) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1135001672419590188) (lf 1531963) (lf 1531963)) (node (lf 977398781112287384) (lf 15235334214) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3391773) (lf 14765719640) (lf 3391773) (lf 3391773))) (node (node (lf 105014032031887) (lf 837768490630152220) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 98961281433652) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 107761535320076) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408207) (lf 855787295641944120) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 98959536390149) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 810734797835321374) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 1144016568389845050) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 7674638249566820237332) (lf 7315726417) (lf 7315726417))) (node (node (lf 86871083442310) (lf 98964972617780) (lf 86871083442310) (lf 86871083442310)) (node (lf 12550840499) (lf 1026907583170740254) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785941) (lf 1026937269984690260) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544365527102) (lf 108862791794726) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825410069) (lf 138547525812320) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 1135006070465789998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1022425978204897318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 936852087592583204) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 6040240156) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 98962086936628) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274537) (lf 81373390077966) (lf 7047274537) (lf 7047274537)) (node (lf 3391835) (lf 120959433932868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 138547525812252) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 7896017198347805163550) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 1135009369001033786) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 101165136543766) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 9060483126) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 1144008871808188460) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 1135032458745249888) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 86867861291036) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 102261024309294) (lf 4228341791) (lf 4228341791)) (node (lf 69825364353055) (lf 15235514556) (lf 69825364353055) (lf 69825364353055)) (node (lf 3424567) (lf 7674701309857208188966) (lf 3424567) (lf 3424567))) (node (node (lf 99517413531813) (lf 954875276826345500) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1135006070466150452) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 108861181181966) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 8191327255104513048646) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 126455112851590) (lf 1144030862041055260) (lf 126455112851590) (lf 126455112851590)) (node (lf 14564270279) (lf 126450682937398) (lf 14564270279) (lf 14564270279)) (node (lf 892973) (lf 990896381156114446) (lf 892973) (lf 892973))) (node (node (lf 13624369291) (lf 810742499852582956) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349391) (lf 9297996769550045495326) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223433) (lf 112156629221452) (lf 6510223433) (lf 6510223433)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 112159112151116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 94564443078700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1022435872735952918) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 114362363281476) (lf 3227925) (lf 3227925))) (node (node (lf 34636696870927) (lf 102258474074140) (lf 34636696870927) (lf 34636696870927)) (node (lf 17047216286) (lf 117653784674350) (lf 17047216286) (lf 17047216286)) (node (lf 64328477483045) (lf 81373255860236) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227973) (lf 7305793455477668479024) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1144039658134208540) (lf 15637749927) (lf 15637749927)) (node (lf 112163810721930) (lf 139646433230902) (lf 112163810721930) (lf 112163810721930)) (node (lf 1040495) (lf 104463537258516) (lf 1040495) (lf 1040495))) (node (node (lf 918828891648401540) (lf 117656670355502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 401425) (lf 1144001175227056158) (lf 401425) (lf 401425)) (node (lf 14430134467) (lf 125351037239374) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 91270471270436) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118207768879251) (lf 1026937272199315540) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751532957843482) (lf 9298185928430976794668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 2056412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490079) (lf 15571058792) (lf 3490079) (lf 3490079))) (node (node (lf 122606218043535) (lf 963869282075574300) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 837768491972378676) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 14765096972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 8191210153817619808312) (lf 3375445) (lf 3375445)))) (node (node (node (lf 139271) (lf 9060139036) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 954849988058660894) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 9371900854828492554298) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260479536) (lf 855787293226024980) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 9298185920734395400222) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 9371972926716181774420) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114587327) (lf 122056931524646) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416393367) (lf 1144039658738401380) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 5234933806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001951) (lf 1022418282294476848) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457325) (lf 7674737337554715590692) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 138546787041308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 954862083089530932) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 6124994650483552600078) (lf 15638241449) (lf 15638241449)) (node (lf 3539291) (lf 120960776110168) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 139647037456412) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 9297969747952281223198) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 9371981919621785370682) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056403) (lf 114359276273686) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 138547391594550) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 837764092583657516) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1144052852273938528) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 122058139484216) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 1144001175226662940) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 112155421147182) (lf 8523341879) (lf 8523341879)) (node (lf 139652943757470) (lf 124809335308356) (lf 139652943757470) (lf 139652943757470)) (node (lf 3359035) (lf 990906278371524646) (lf 3359035) (lf 3359035))) (node (node (lf 6641602578041397330052) (lf 1026932871938015260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 954865381221548086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 122055320911886) (lf 2056429) (lf 2056429)) (node (lf 3424615) (lf 1044956073788506192) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 1035945568885194780) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1144030862041055286) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 8191237152325639897102) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143965709) (lf 954857687928700972) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 7896125284738862252062) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912656949392) (lf 1144026463994642508) (lf 114912656949392) (lf 114912656949392)) (node (lf 1908921) (lf 96767358402586) (lf 1908921) (lf 1908921))) (node (node (lf 83418980840616371656237060) (lf 1144026463994478597) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825655849) (lf 954857685445673004) (lf 3825655849) (lf 3825655849)) (node (lf 12691760790363645214744) (lf 15235055652) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211543) (lf 114362497499206) (lf 3211543) (lf 3211543))) (node (node (lf 52228882882575) (lf 117653515911196) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926021652528) (lf 6443188270) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598382910851810972958756) (lf 7231790286609372577804) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260743) (lf 8191246178216592326704) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 86870478536732) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 774706000413687838) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 7822338323837052616762) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 118757188632596) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 126452763508782) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879678096) (lf 9371900839435329765406) (lf 11879678096) (lf 11879678096)) (node (lf 48933972254741) (lf 1135033558256894030) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980484317) (lf 114360215797796) (lf 16980484317) (lf 16980484317))) (node (node (lf 7895918115861830975622) (lf 1144030862645379156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559979) (lf 918833285130780718) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832795852) (lf 1022413883442593828) (lf 14832795852) (lf 14832795852)) (node (lf 3195173) (lf 846773497975144484) (lf 3195173) (lf 3195173))) (node (node (lf 999886538786652302) (lf 1035926877187244060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 55530505150531) (lf 8412553066105004310580) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 846773496364531724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 8191291218610912624696) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253511) (lf 116557292929052) (lf 1253511) (lf 1253511)) (node (lf 26941055131661) (lf 1026907583170330654) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 9371909862027747311674) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 1044938477575929876) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 102263641554998) (lf 5436219409) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 810742494416715820) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 972894631594852500) (lf 1144031961552732246) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 104465416306736) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 86864505847836) (lf 14564139161) (lf 14564139161)) (node (lf 139100905971885) (lf 6442893358) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 936845487771353136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440943) (lf 846773498109362214) (lf 3440943) (lf 3440943))) (node (node (lf 55528894341157) (lf 954865381221548060) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 963869282746941492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893003) (lf 84671925010446) (lf 893003) (lf 893003)) (node (lf 3440993) (lf 1044956072580546622) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812045835) (lf 86870478733342) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 954849988058726430) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 112156629123148) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 127553416003606) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 954865384510095418) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 94564442882092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 1022408384407977998) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 13289095238) (lf 3178765) (lf 3178765))) (node (node (lf 102265185853586) (lf 837764092583575580) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576148527) (lf 1135019264605519918) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818520) (lf 1022439174492110918) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506491) (lf 7674674293757002055728) (lf 3506491) (lf 3506491))) (node (node (lf 8412526040113757855876) (lf 117653516173340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 1035930175722176566) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7305658328797149446158) (lf 1958091) (lf 1958091)) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 125351037190172) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1135024762163740726) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 82473304375316) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 1144008872278605868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 9371864810638310735902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 117653784674382) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 114359544709146) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 9060433998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511025036863824265240) (lf 963864884700430380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 1859772) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 118761215164496) (lf 3326231) (lf 3326231))) (node (node (lf 10551960982613777399822) (lf 126450682675228) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 21475295280) (lf 138546787385390) (lf 21475295280) (lf 21475295280)) (node (lf 1062977070778040516) (lf 96766418878476) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440973) (lf 8191291214212866113584) (lf 3440973) (lf 3440973)))) (node (node (node (lf 122887) (lf 3087237125) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 774706003366477854) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9371864826031473524794) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 7231862348601457147924) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723245044522893318) (lf 98965106638900) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3691421747) (lf 1026907583170691102) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237843) (lf 116554675732564) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089087) (lf 96768163708966) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 139647037456474) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 98962086723630) (lf 105015911276715) (lf 105015911276715)) (node (lf 138553297895628) (lf 124809335046180) (lf 138553297895628) (lf 138553297895628)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 112155286749212) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 7822338320538517733428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 891816089708183564) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 999903583498125374) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253509) (lf 125351036682245) (lf 1253509) (lf 1253509)) (node (lf 11068532857727317475340) (lf 810734797969588254) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 1135009369000984634) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 84672461881366) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 6040240133) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 94564040163372) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775721031) (lf 126450683084890) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 122057602613296) (lf 3326211) (lf 3326211))) (node (node (lf 50029859676187) (lf 918821190502694940) (lf 50029859676187) (lf 50029859676187)) (node (lf 138551150149804) (lf 102259816349742) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232909873183) (lf 1022421581366280248) (lf 52232909873183) (lf 52232909873183)) (node (lf 3473717) (lf 8560081975002093977638) (lf 3473717) (lf 3473717))) (node (node (lf 95119098552483) (lf 1026922976333217820) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687948871) (lf 1026919677798596660) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 101164599672846) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 990906280384790596) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9597722763) (lf 963857190736281630) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 1035914782559354910) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644899552838074382) (lf 8412670172889455689804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 7674638250666331865110) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 102261024309253) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 837764095133827116) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 792714904921833492) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326221) (lf 14899707998) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 963864884028997660) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 125351037091886) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 124809335406672) (lf 811075) (lf 811075)) (node (lf 3408193) (lf 882808892869345328) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 126450682937372) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 954875276826345526) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7010555459613533536270) (lf 2056395) (lf 2056395)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p31538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec811479f8d221e7a898ce971c5205fc6cf512f9ff60e62896c24520611ac634e86b0a00f09148034e959d2a36740bf8e26a0ef12942ac852a904f1abc83b88269f7b3ef47e047ab90061eaa7dec5911f7944ae2ac86c0a253368c0bf8e9a8d6b1ad43b75127904a1b9c1cb511f83ae447a892c2d10cf1448e16c87e58fca200c3af5121848640c288fc6830af6185415182410b2a096c88ec7e310261d3288dc2bf06260c2a88cc7590ee91d4e4148752a22f08546a55107a20e014a88ad02b0ef91f163e288290fa615d2889c51d0a05444640187e48ddf203c37780528de3014c37881d8a21f1f8c409881e8e2b205438a4809903a2024335510d88e2442e272891c8e1b205c386510980a6026c883c6f90dd94416074812aa207440c2a185450a8e329a881d103196a155c66d51038ab2157465051019952158c66950ff99ae152c6564c9f8a9a154464f50438d4e410a87ec15102691d9e4098766a1f71a0c405c813101619aa3dec80f0f791c0640a87008df3205c37c494f8df2205c38b46f18e6e1bb228dc51b00a61bc43df4739901e1ce24a6c94d129e01c287cc0dd00e143de7fd839682af055c03847cd8a3a14e20bcc6890ab2129429587cd0fba1ddc418832f0bbe1b220bbc179004205da275c143029613aa87ac32f21de14c2879c21d03b143c616782cd216943be3bc87870f9d1f6e351837b0fb51b1e350854706d21b1a3dbc8130f6d43b63c387788fe3200c3f850838d460dec84150eb85460a7a413c8270ede1b0e34f86c30cc60caa874d02b103140c6351836321053ff6351836702ce3ff419685e72061439e25285430a51439635181670a9214b27fec3671ff9424e3079092a1c720743ea50e190321e9641487a48b6315f42d845ad87be16b286fc5c30c9d437637880528edb1f443b646e98dd21d223fbc62f0d8117a63fb85e88dc31b8440d50db890a194284cc6a10846185c84c50d987a2117286bc67709a94356188839ea1a720a43e250d18d3e1b1a867c69d0c320a8c35990cd8736432e40d881d0efd1f6e34586c48dcb1b943ed50c981ee04f2863c62f0d161b02862c7c50dd21f4c2bc50bd8c3242f436050c3895612b401642b78d520e1c36842b3856e019c15950c18c7a1a7c34583810d851ab634f86ad211a42fe34f86870c6a1b0a85ed08d0d651fd611782290b41082e2c2858904151fce37487f30bd11d562f4829d0fea20743aa50bb8dca1f3285cc55d0d3e42e435688190dd21f14413901ca1731574212863b0d3e195c32d86c1093214a285bc81d0f8d42d6216842b005942ce360849989321f1a858c02902e942be33c90ad811e0ec407f802ca1570d543128282a1530aac32750a78fde20b2852c5870b1200b2851c6890ac61b023d0c8030f414286327909f903620743fe509d9ff21fea84dc62720a9426641586e10f8e209c37488190d5a196c29450978c5e425634f86c2a1270aac32850918b0618742d0508f83960842846d077104d422e1aa90588eaf1d5c3f7c8130fdd422612082a50539400680085e88b630f7c2d8508781be0ae2842c5e90f96200c3fb5083858a0caa840c5d90bce1944147847ca0ff179c23e46c18d3e1b0283ec7c510521e6a83dc245054e0a7283cc7c520ef20a440c475990061d62104c04b04111bc63fc86f0a0eb0e9c1f65073807608a40e281f2a0e3012c1158208815300dc13980a8a0df03d40798678a0db0b1c1a3506b8cee140a834c4ef0cf1419e8338ed3044e3b82833c223044a3bc2832c0ff098212ca795d0651e56101c78f50658812101479250638072054c03850618b0a16dc302505f838a07c282dc04d20b54166115822905053c5682c8f1507fe3c9282ecd2707f234a2786cf0d1e3a0fdc78a4f0d87fa100c786505b875a0faa82cc40708063c3a82bc40b081a117282ac6a9049a1812000c00b000212dc1df4eaf842e08747574ebda0aa3b4410a8ebca0ab086c1108eaea0a7085c1128ed0a0a308941108eb0a09f03c408e504d81e2054c08e504b881a126a824c04d082201c2823c273057541163678edea0871aa41c650418b0a40fe3538678a07b09e481c503b867205ca81cc03701511cde40b8736a06f08a402581c5041940d6025822b041d1e4e40a87928d6b1ba440c86b4a0671a743b787770dd21b9440c87cd0a5614b432d85d70d6940c6334852ea05f09341448283069a020406f80aa8dc7075c3715009883601c23cfc79f0d6a2064374876f100e0cac2f1866a8f3f17542ec866b0656202c40987728dc70ef434080990af616643f186e30e9a1e7c80485e7087940b60328526a05720a43b75029a03215d224cc6e11055125624a80690931409e151839a8ee31a7c3b887770dc21b9441587cd0d82177429650098c364022802c57b0d061854802502586260e62811c2c705f1408628785748b3f160c2cf501f8e32203c382501d8d3e18ec21286c10cc214a280dc8330f0b0e6c373c6e70f0940667fc87d2a02f0e3c7795015879200b2809c1ed2023160c1e885a6a01f19fc30c86aea0070cb432e9002a01b20ac805c81d0ee1402604c825ea00f0b04195500583ae1662801c32f0bb21aba800c81d0fe93ffe35084a30a513ff63508167065d3fee3be8ff99052209a7fbc6190d653fd604c81829fe7152c21083df08f13fc6032806b0575) (ReplayFast.packedGroup 6 0x47267fc85290bba1b028e3c02305a147162e083dd0b71470e2e491b8a38342ec29551b98b7216f42f587f5237208228dfd08d0d5d46f60e481eea377043425e86af0f62208a8dcc1c50b4146de1d383eaa36b1abc8d9d0e9065946c61de84b9087246be3d087b2883b1904207841d0b7146b625484d2a35708bc10451a982a60c928d3d06f05c604728d2d0b70a51468e33e9178a3430efc3bd8052879f187c1e7859ea33f18742cf519d81ee466e0a78134a33308ec2e851978bf20d2a8cad1750a51464e11b832489d313a43db87c8a323054c08e518fa2e614b21cac2a30729032604380c8a31b41bc08e50078c26401a8c5c1ed05e5462630c86aea303057c8c051878db21c0a86cc61f21b1461604380c2a307108c3fc5181a17a14aa8bfc59322fb12e48bdc7b10fcd45e630b86aea2ef187c1e8859ea2eb41e4358480d890620328b9d0790d5d45c606e80c6a2df1eac3e5516d9062453e3728578a20b129487ac4230a5143ce29983d6a1cf44dc85ed0d30fa615da845c23103ed420611c85d0a0ef10942945065805204d2823c0f7026940be211852ca03b142428184b10269401e1de85928f531ea43db84e8a007036c0634ff78dae1b7a7f9c4231ffd20a635190f4903b18fc84048178d3a42f240ac6a9205d030602380c09027160c8a741798d4605e2408c69d200516b634685ac901f157480e480d8c6e3fca403c6a3200d200e020910490031a7c83b47f98d42439a3f5c03321e51f8e34e8ff68fc318cc84447dd8c4a422a000c40100011f4627790648f87037c823432f8d460cba2c9c57b0b25043e018810e83b700cc0ed41dd806607720ecc03303b10f0601a83c0877f00d41df43c3806a0f0a04fc02f013d026e017809a813b00bc04e412b808204aa096c041025904a60208128822700c408940b7807e02da05dc03f017502e601f80b8817f00fc05f40bd807e02f2101c0430405081602182048403010c10041178062045a1e2c0350789081e0218206822b00c408a4111806204421f1c04507c50f8602283e087cb01141f246c58d3e1b122d7c57d0b5d1d2e40e874a8e4f2074393479d903a1e723dac81d0fc11cce41487328deb20a437a46f390521bca3cbc8290fd51cb6414872c8dbb1fe436e47458ff21d1237ec7f90df91c1e3fc87068f2b1fe43cb46db901e1b6a3c7c80f0f1d1d0e40787428e33203c38c470f901e1c3a3c3c80f0f291d8e3c387628ea31e1c3a847318f0e1cc2395c7870e550e963ee83a48f631f743da47a38fba1e8a397c7dd0e5d1ca63ee87288bd3200c2f447ad900620020e1c81303851d76409875c8f33204c3d8479190261f8a3bdc77b0f211e363bd87c28f171dec3d647898ef61e62349c7d10d251d1e3e887468e771f4439d46d9902e1b6239fc8170f191c8640b87208daf205436b4735902a1cfa349c8110d2519ae406866a8e67201c33543a58f160e9237ac7890749070e39a81c28de71ccc0e140538dea014a376c6f300a51bae37680528dbf1bac02940118dbe004236ec6dd00211b6e36d80108db31b64008516b877a184c340843d01260a240e885988ef31de43c388330d911f1e2b0837f02ce0cb4334869f065e179c33185df0d9220ac40e87c70a610cae351832a86671a8c199432d8d460cb2198c6a306611ace34e86b28d931a7c364452d8d4214b2298c6a10a6114a635085288a571a84295452f8d4214ba2cac57b0b29165e2bd85968b3315ec2cc46e38c361b8a8abc04d22ad43f602490fca11f012c847516984520822054c0df01511fd62c187f4a0eb013483a50ab849a42aa864c0492191428e31d90a2a0db1aa4836505f8452417a826c0392099413e01c904e841b012c1064211809608421f7c04d07dd0fce02683f287db01341f643eb809a0faa1f8c04d07e11b4635386d0841f012c10741f1807607c21a7c6a9069d02b601b80ac815700dc05541cf8b12073a1d9c5870765048601c8120823f00e408f411d80720472062c0470189032602380c88b7f16142df4137809204da09cc049027104f6024813c8277012409d40c7808e031a061c047018502be01b80ae826b012409a41238072048a2d0c5830b4116962c185a48b7b16142de45bb8b0a16ea2dcc5850b7107be01d81ee83ef00ec0fb41f3807607ca0fac03b03e90f5601e83d487a700f41e943d9807a0f621ebc03d07ad0f6e01e83da868f1aa41a343498d520d221a5c6a906950d36354834ca01f1a7480745a38b06168a2d3c5830b4d1af635286bca2ab011c8aa514180764502105c04b04151b5e36b8010818303040449167811618128b2c053021e1c343764ae5854e0aac572516387de161c1d78678a2c319e4080915aa2bf17f412982510cf2457625784b10059456e2fe85fb012242928accf571ee60c0c73e515581ba45528abc3ad07d9455604580c2a2a718540eb825aa29345248a8c04d0a11453e2c485fd03e60a128a6c421090611f28a5cf110b223ae28a4c5090a0a0ebc1f651478952135a8a2c5210a0d450e2628678a283016400f81f2a27f3c0c6f184711e0944f67518e73031237b2871c01b003a05d235ac69d0d69209e2be86390d1e209a40dd0e31035209e0ff85ae8edf1a7441346e98dd21dba89dc67b0c221abe34e86aea2731d7c3a7c8030e9d44de2128ffea26b05fc68a51338072)) (q (ReplayFast.packedGroup 6 0x26744c5858313324d9c4c8853b26ca150c4cb851d0952135433c82e71df94d9e305901322ee47344b885c1133e1f8c155862d21414d969af89a10cf619fc4c589990c16267432d90f50846122c3e590bb0f42208c21c87e3076a47c44b85363a3b641da9b0d0790a554d7e3a5935b8da6268a9acd115072d4d5615583968e971d2c32b865b1332151c87a90bb10621fda9a9c42313314cee317860d0916193290bc24306551d2e3a5882b0cae18bc9a9474b932242dc3a5899526aa26623a5d0b71322195c32d867d0d021a144d0899d1316188c4cc85470e9614a490b859f0bae17744b885c126761b023a5c9910cfa2684311868513161d2c80590b70cb6151c29485e70bae17749ac8457132219f44d086230d0a262c340899d0cae1aec360882f0f5a4d6c4b882ab0c9e17042d0935d83a2096a9adc1ed0b420a2c2e082a10c9d4d6632e86bd06a6263c1b4832aa6ab1b8480585470cb64cdc4d093550c461af435285470cba195c420884526b2263c1b4862f0d8a0cac41785d904861eb44b8835713161a0c4ce858322ee0f442e086950b4e193426d81e304f2120483790b508c54d662a386570cb618bc360882f10561eb485b935521ea264431186bd06aa0d4c4b8898b0c1e0aac341864f133a17048bb535786de26329aac5290a66108c4c853538d824d462a38998a3ab19dc99091d50699404e3139012a6770aac99d882ea69f0bc426d534d86ea4d2e80d9094a6930b1c81182f302a6047a9a3c7b50ff94d1620d849aa687134417d53418ea2201299fc61f08ba11942cf80e10b9e1734038533d85160a1c0f0824f00594cee3d6864ea6731a2c4c653378c161aca99ad09d0d8148963109224a47b1aa491e53338cfa1aba097c027004204bc94d533185aa0762997c14f265b04e4995c0fb01f219e2007c00f000e11c405c83e10e131e24384531ba6361b7a994c4b7264f03a408953258bd617dc23044678b7e174222fc4670be2117a991c45b08921812990c2cd04a20d3298fc6210b414c7618385ab04094c6e38a8129030e030a98cc02f01aa1b7a98bc027004605ea98ac41b09394c4e37c873f013e0f1412a858b03ed4c4632086d0a61f0dcc1b2836b17f54c169828553260a152c528530d81c61272985c0e109354c26229849ca4d301ac934530782520034100530596f2153c5265303846e0ae2980c4e516f14bfe2f585f708c54bf697e85430a962dea97ecb8f0a8a2de297dd02b25f31df41cc52f780de019c24d47858f0a201297ad06f023d4ac630592b0a5e7038c24d806f05714bc681292efa1964852976c6250d79114e22184530c094bae2608678a5d303f4040833b02f54b9e07e8678a5cb03a408852e3839207ca970c2e902394b7e087800701354b7627c8138a5b7187c2d052d989ba149a96bc0f1023d4b56075817f02214b4e04080aaa5a302340ba52cf8e761c4a966c30303820812965c07501720274964c6f90e054b1e087928302554b1603a80baa58703e409c52c180fe036406146c39ff240ac36152bf8efe1df48058ff90d854af635192bb0bd21dd441786c2a577197c33392b9a12a4ade806832aa56b020c07080aaa56708c40f952b1a1421aba957c23303e14ab615f831305b14aae2598678a55312942508cc2a54f430c26b5277a4ee0e5a952c66306554a8e0678ed8a54301ec05c529f81a23772821c0db2086030294ec4a50942331294dd15d0a0946ee33f91baa53307040ec529784de07c294ac2c725270e3c1a452918d520b1c1a6928f8bfa19e27fbc1fd1fed4a360aa8122a51709341a5508da11a1aca944c2cf06994a1e84686b0a50b143c08684a109754a0e3868716a50302040ba527f810e05d293ec63d0d9149ee0c48de2a4f31d7416d52778e961dfa93ac68506260afc939c10d05b549c611090dca4df19f48c452418c264902936c6fd0e2149ae160832ca4d3019415c5267884610f2932c10d0979498e86e87bf0a2d1f5e3eb8576a4c3457c1a3525f8d121b1292ec6170d65496e07b8136a19f0dc4867430d86260afc186525982ee3a72408c16706ce204292bc1d70d06165292ac5e70665494e1c292518c7a4342927c67d0d6149362ec86aea497059c198524983ae0b62923c3c908c149160af9243894614aa920c3bd0b3148fe0f682f8a47b0b1c8af906ca47708c415c5239867619e291bc42321c948d614484570b4d48ce8af834ca463187c2cf522f8bc214a2916c07f005905e60b28178a45719fc35752298c32096a913c14d026948960f685a0a447429c41352218afa1a3c405521f858e0d2290ec2530695486e2e085baa4330de416281670666179c872521783da169a90ac67f0d61484e05a863f053d484609e90c901f20d22907c733103148363778704a41743bc29652098c060a1a903c2c506594816819832ca407054409d5201845a083a8ffc5c10b4142be36690af20a947f625484d4a3f7019424e51f982ba0cb28fbc2c705e947d619c8176a3e709ec30251f183da47be31085a6a3db187c1eb51eb86a61af28f4c2c10661479e121832ea0331a2428786c5203215da8f2c24d068d478e1638678a3c342ec41886c4a3bf19ec35751dd8c2e476e85d88230d654766126906ca3af09448eac2532185474e0419038a3a3078414151cf90461ca40c151cd8b9245da8e5c6851015) (ReplayFast.packedGroup 6 0xa2a953c021003a005401392a6a90b16d4106476d82fe1db2a41c41707ad520620883eea8ff07bc9dc81f2a8fb0e9c20583d2a8f71054293528381aa10dc04e476d80ee027238ec76d0e3936060a092831b0151e61168324a8ef01d406680b8a8eb4cac09b5473881e0faaa38c0f7027151be03f80d90155412611a9048911303bc09c48879112221c038546d858e41a2a35c015003a01c2a34c1c905a1519e009801b00e151961708678a89b0694a26546387520f52a30c04507464682a2fc2e103e5517607f817aa8b70bb4826545981060214302544d89ee5132a2bc41902a213dc29353ab8b3a0f52114c2292755515623880b8a85700c4a155453874616ac1f15451834e4612a27c075086e027aa26c15124b5512e06c9038a893106424e544786ca201a361c36904861b0aa22c68b06de0c4c87b9094a8870d5c976544187560f62a1fc4e50255043e07582d5021d50f612c809e8e7707043a3873b03b20a8c100420580860ff42d586ed0e8e0812a1dc4fd01f604daa1cc3f107e601a4a1bc025018940b6034902c847708ec11985a0a86b12a428e84d6a5074a0c088408981120312804c0e3201150ce03d80b6a86325741be8956a85f0a0c14480df0155344e2728d128fdb16543da87eca85b021c852538b8bfa50b26aec4a32715350602a82b89a7734ec6ae43f587ea4f6c6a0542d8512509c14353f7a7ee347a986c64b1a51283633983b5096e135c50651178282360607481289ae310649864d6d8f5a1f2a6a0cd6d1ae20ffc6c04d359a6a445c6a0542ba1ba1c44088542980ee026aa13c5830b124aca879d0f307a950960a680ef023d34ee68182d51a75508e22880aa9a6b088410d8d349adb101c2018d6c8de307043784117822e1baa96fc6ef0dd61bec38692de822f1c3408b542189a2115c1ec4d05806200d4682541f81b60ae2a0ec01b00aa02aaa0dc2ef27b933de021803f19ed356e03f80c49a9741641064d439a86356c10b8d4a9a87089410d8d42a7eb103c9fa54199a5634c42b98d28a82f1c6c09554159afe35663258d58a8270cb40c087290eed50460788120a81f033486e540da09e015c9e953b7829a4eda9eec5830b124f72a05d02b0eb550262c88d24a80f0314a02c38b0369500e02280411a19500633985850b0e0fb428353ff8bce14ba9fec5830b1208d40f9517f8c260ef48bf53fb8a86129429553f98b06161c26583d6a7ef1aec69653f58b0a161c27a83eea7e7135c29b48499092212c03853f19082211403853ef8896104c1ea53ed860634229e9c03927a54fae0a98122941b160c2c28a0c878b014c3bd83c4941b28342e18a0a936f160c2c289b70b8626d29f4c41301c2113424e53e79056402c19653e58b06161402d80590ba14f8e9e8869aa7af0da49eb53e184660a122b1c563154d4f7e2b38ca0a7bb08cc0f953db88a2038424e53d98d06164416c51018d7e440c8804d859a3a345c16a8cfc9aef160c2c285d09a2335dc6c284e51a214f5e1b78bf4a7ab057c62c53d381e2020485253d18b0616149e7c06d00d617429e6c4cd25194f2e3e790ed06594f26212852ca78f059493553c588364f0e071849aa7830d8c890911507354efe2ac854718a53146628854d18b14ef60e582d0a77741cc9d593b98c42167a96ec15125b94ede077811ca76b0e9c1eb53b389fe19e29d8c22d04194ebe07793ad829a04e29d5c1c503dd2d0e33f867b16854ea61668251068d4e9e2df91ab0b714e962d382350b3d2dbe245848716dd4e8e30f83c90b4d4e863138288a73f037c0718460a73b1294298536f877a4dba9cdc68b21294e6611981f6a72f0d340d5838ea727135c22b84d4a71f12a433c5353894a4e422d6c57d0b5926464cc8991132615144cd4991a6a6127c4c889a30e96264c9c9938ea72b42dc83b53938c164e46357907920ed4e363d690a8a7171f1483b535ba312427c85453539322268c9ad89a10c1626649a98997094a1a843a586a90d5e207c40c90d31336150c294852b0bc2056c9c5880b057a19e42fe834f06c21b3c9c6535b93224d6a9a9c99113461d2c9a985411336264c8a7938f8da626828a7c4870c161abc8a78822a6a726444d1899926a60d849c6c387131a255c4cc899113461aa4369899b1342152469892f123c6262a9a9c74b26a61b4c4c9899b134210942a284870c161abc41088230f561b9423c857507ba1434281538b8d2226329c4ced91e0a4e1e1c98ee8a6f7049c73a53538c561b429a8c8210f5a1932895c689225526464c8899aa67318841434991a67218bc9a886c110561b8499b89a1105e1eb43d0938726f62644245860d0ca20a8415589710c4a0934143809326a610ea9bdc62f26a21b0441787ad105642dc370933713424e1c416869f0e96210442286a90c464e144ca8999094614a429585e102b6202c15e937b0a1e48cc4cb538786aa25c4155860f0ca2121c4c953858a661af29c1c08106954e06876883321294dfe1b79094a6fb170c31690a8a6f720c4372899b0aee4d444cd5379a12a177c19553778556096a854c60f21514dd61598fa48653178c1948808a6e71fcc3a45371a2221f2a9b7c59308724db63d187e6a6d708d40fb474b8e96266a9b4c41707a94d9e317836925794d962e4869aa6bf1eac23c474b8e96268c353935f134219f433d867f132a))) (q (q (ReplayFast.packedGroup 6 0xa22abfc2ab07354bee97d9206aafb00ec01b82808ec305743b09578aaf705740b38a20886710cc32847618efe402c19747298cce17a20c2c7610e520612abcc371073555de04c861b04b955d61b5839aaae702d42af819eaae33b7c74b818d1cc955be0f082889cdb37940cb8e6caadb39c40cb8deaaad7378473481971dfd55a61d4842eaacf0a9c5ad5565854e296aab1cded1ce6065c796556182a64b5aaafc24d058e0d441a651d986a24762aaec4250a61436e31890daaab7111c22c8604aa9f1a041de954f2ab3128caab516ba2221e848b55557884614baaaad4590155554e95689d0aaa350bc0408288a68f4d1c327554fa6e21662aa6c3110d35552e06f80aeaa9310541eb549ba9360d32aa3c6330c9d55162e485baa163057c74b478b804a42c2249c0530f16124aaa1c5c9238616842d2840b074e187c1e94ae785562b9aaa0c04d07d200b2a9fc0e11fd54df630485c326fa4d1c92b47978f2e1feaa9ec10d1c5154ee11c82baaa733bac1c98edaaa6f023c0408462aa6b0ec433c5533894614baa98c049008e06f2a97c0e305750ec61d884b295cf0a9c573552da0d643f4285552b859a53f41a7552994ba0dac54155278c1e0972a92c45f08c600f485a55238d42128c40450158c3e167c2d081e5202954862d393a503dd547e1b7939aaa3b0dd42b090d0a34b44ac2528559234a20aaa8dc0810159546685495178fe61fea957c2c72a2e03c481192af05e9545e163934903e201ac119811f05e9545604781748ed30c2c14e87590ed1474612591d086f3305c1bc8ab697df2fbc1b48363182d2fbe627836f17dd544e2e0864e826f03bc09b55118d163fe481590950bbe40c29dfc633277d543e016804d28a5543601583af28a5542e0f081ceaa1309341415507a9fa4c82a82c62f05565112a81c2a30482454a874c245227643a481848298ac2059c86886c50bbe17743308828aa0310441f550df854e437aa7fc62727424acc14354fd8046009c0ba54fb8c7a0a9c80d90d0a31f108c8c75373854a09049b9825ca707008c125942e810702b404193828fdb18242e187ed294d538e12082a5201e454ca55c751104946fe8df9094a94f170c41351f9858247e290bc2c1242d28362868a0ca613038498452338d5248ca930c6a924c151b630594e2a46b187c91a473b843e1ceaa30c3f728c11c760a1871c840b086c1024d4180b235029b1c54526c540662a69018a2bf1aa48af5163809a458a841c68b2105515630594aaa77f182ca53531d8d5251b2628d3bf18a1003e068800e825f017c097522781de489a2f2c21b26390ca62f28328a29f154c8a752bb8bb64aea409c5ed1025514e32093a6a73718bc9cd410f828e043a973c0d125cd50f6069943ca89f0344a2a543f8806514a998c145287d4ca6068944ea597033496546f5828a4ca22c0c21f266115fe2bf86f4838716040e146f38b021bca1d2c57f0749535e06f94d6877f08d41df549d86a65272048c42d01214a9e08c92a6a8bf08cca2f53ab882e4eaaa42c22f29094a6610a9298a71717b49c545ad8c6e16b2962c0cd25894a5e1189296a5470344951529f81ae4a7a401c141100553e6115820c8fbb09343ee47d187561f423e1c2370f85263e4c8898ea89701fca2553b588164ed26adc0d91ab54fe620a93f8a70b188c9c25381881646da83ac40b20e9417e01d905ea1070dec9c09082a9ef0a9ca7754e7854e449c90a54b1859652c2a71d1bf27354a463058ccb0da6333494894e1997e157464d52918ba633343078b1729c6312c3058ccb06aa539ca709095105642dc65f85d70a5a14a40ad849f252253d65e88c15171253c61539444a9c3538466654e3997e28242eb85d30bb20594a788ccd06d2538c197866129e71ddc85d852ea9e3182c3698ccaa9df0d949ac9446a9db43b441286b0a9d7059429654e9a0623052a73c36f182953962ae852ca9c70da40b29381065d53863458c14a9bf43bc19854dd89321b22a6dc5d30bb24ae2a6cc5692621055e11b8156a9af08c413782baa9ab20243b2830aa9a7054c97a52db87a64b6c1eb54d1880a035c36f54cf81c202baa66c40d07e1532e2648678a993009c09c54c78082051437754c58b3e07c20edc21b0b2207040ed516780de01a415c408981b603140449166a987002c05d478f81ba06a48c243bf8b3a07ca002c0350f1e1bbc00283bea983037c7f554bf81b64612a5ec065093552ee070845125a552e62f585f9050552de06e80c4a01308e480454b5811e023430254b3811e10ba3fac7f5041952c6164802ca2d307148b454af8c2e108c21c51e38d52478a060c0db018152b62108438a9570aac8c494a9a13e1942a53c2a70c9d483e91582bf241d529620683eca94718cc14f54a18afa18b43f9549f8c3a1af2a4ed06d293717cc35e549990664342a4bc82b2016481aa46d48d08b952560f181cea3db47b42315493a14a0e9c33c82cd005952462c3858307ad523e81487f69fd7020481c4fe786f62722048c0a5049e024270dce1b1fd611c47f3548d8c4e40e422f548b83ae3cda6c0c0e91b014b960a092e48e3b0c7c38e8128a91301d4a4450118c3e4042a44c0cd0139521e1348604a847114c05552e780f651523dfd0dd0f7e1462941c0e12845441e0bf807701aa441c941428b81fe4b9a140c2810be6) (ReplayFast.packedGroup 6 0xf446354bb996d20a9c378860d091619443fe879d0dc2122c3068c5d084610e41da8b010da631b2580c7e3227648545808c6b23e22ee2378c63316d1085610a86f08e331c643a19306ad5701d405b56a984e65302b53c26d04515a96995813482af105401e804701b6055ab51c35525d95a86167834ead3f552c76e569d81be0aeab4dd007077a4db2391c0ad2a36094c1a6416d8dba1c8c0b65699894a155c83b55a1ab4220629e4c54527914d3e80883d1269d5a5e3d68774ad2b03a4a1555a5894a1e7a926d091045216ea3e3d00b0dc24934818437f86fe1f1aad0c6a12b490f0620183c0aa57187cad0549384a254aa007c3f9001d04be02b812ea4831a0492050078d02401aa2fc1c928bd4c6e021931aa15f1aa4857520f8cfe483a92bc04d2925448e30a925703ae448ab49d61101b606f2b46c6132d195936162964d22591756251922f0d5e17542eb880b0f923ffab48c48108c546be8d7843cad1f1874af6568d877a120ca56568b8c62121c32656898c5a1932b43c3b50b82467a963c0e9258d5a16122832aa1b7183486d51b3a3661ac2b41d10f0d5d5a061258208acff0e9c1ea5255a01642dc92a567d8cca43d2b3dc4870ca159e6245860d0ca159de317864caceb05945145673891211e2187c04300820c3a92ad2550a6159c62fb8464acdf1a8c31e82450bd14d0e0f6934323e11f6e16286a30a8e128c3ed4c79890e122c63c4bbd89162ef2b31c38b03754aeeb31855d257520a61da84d88f8f1f1c8068828acdb41d426b566b82ca481ab34c1652aad599e2a89665890e15d2b31c63b0aba1b22b30c26104e218121e4d15d216a0f240165339849a4ce2b2fc165172d59760b28abcacb703e409e56598d6a0caab2ac5eb2ca9595e0d4927eacab4bfc23284130935594e16382f901e24d22b28c1ff159151f60248047036949e693c881ea373167ca3e91b8ac9f090c841564d83fe1dcc3b3830a85b7043439982daa38b108432691c508f148be40f88191016434c9174779a65604f2199c7790665592e317946ca7ff05949ff8332ac930b1461147db8fb6586441685db10150b6e3ad82daac8f18f4b22c801093244aa91ec3532479590ea5a817aac331a84360882d2c3220aa394c2430c1e1ca2a05c2c10486075c198940b05b94ae61be863d048a4ae2b20c15d06fe4f9c84a563f90161f24294563d8b5a33aab1dc63f08421fcaae0c4252b8158e62fc82868977207c3cc84ba879355041e483b2a6f33fe48159378ac6f45cc89b56358c4207cab19d079248558c630485e8ac5f02040be562d992a12146595627ac4e2f02b15c1c90cf158a60ae832eac4f12145e456258d861d22b11c2e50cf158868159216826f053409b561f86e615923aac57d0c7207fc3aa50b3a1663fcab0ec5370d79586e2ae9136ab0b5614605561990164f7e85b922e8bc71a7c2f146678d46402c33351e18ab2478440045658c7a42522b1d3df0aca158a9efd3df1571585e89d8a24ac2b390c35d8e48a4ef540c1519276a577126483b466b8ee64aea2f1c5e30cd6202c87692bb905a4de22f1c5e32575584e35d8e9aac1f583cb0985670ac232a2b09cce30abe32d2b08c1bd0372021c06252878c7a0dcc9439094ac1f2b3455e855d154d46fe30c91beac1b01d4066809eac170d945d0560984560ac2ad2c57d084a5692abcc6e72af1581e3b99446abb357641a75605867a1812a76c24529da40c2333c6671011570e5ee95c31791580e2b482b6ac030dc45ab55ff88821812570c2ab054e2b82afec1b50d9e06daafdc6cd2b2752d4ac951818a924602afcc35523c942f685e9242abef19042dc55f5854e551a1edc41507b557ce3d687d8abe315a436855ef854e18cc32855ed807a00ec2d355eb86da0e62af4c545226d579e02a802cab2318648c482a30482564441055e58afa18dc21285e8872b0dac1ca55e384de0beaaf0c10d1c59577e12082a32aed57760ae81828f3f1a741b182c50f3d576e8158666abb309341af47298e520cc2aebc1650a5d199e2f18667065557560b3815d1445574e2e0954caba30d3c1a582c706bd573e1b5898e878316441e04c2998520dac5cd55cd880e1bbaae5c17f1b5d572619c8efc8c53166c31455c7871e4762ae2c313072d570e2ab9136ab8318fc2f44ffda056434c7fe55bf809601342df47458c060a122d1c5a31169080610087450e3556f6153839a8e431c840b655bb86d656ea909c371242556ee0ff87e0ab73057c0c05355854e55e2865d18921964d522d1c6210b4556de1c98f08ab6b00c401a84bcab67187c2d147578afa1d5aad8d06f02414496014802b224956be24294aca2f745ec2cc53478d0218349a39006ab5b0594197c365048a0cbaad5d2cb04b956a61b19206a6db4db493355a78afa18dc2f455a58c6e1fcaad1d0d32ab11d8612283650ec1568601583c92a41567e29785e7065d563e318958eab3b179c198559b810205eaaccc3d708bd565e0b29558ab2b1cac0c05341a6821942ac9c28b02f556463a7825cab1f121432654dfa9be5562ac6c1651589562e31987590f5a1f8490d90a88eaf1a3440545af853a1d5c2d755898eb21eb414e864f243707e490d5359848a0a9c9ac832aaa170b24a8555878c8216eaac2c4a3084a14baac1cf311be2065c73b550b8496542aac0c5f10c06)) (q (ReplayFast.packedGroup 6 0x17448cc822f046a346468b8d852e5e5b523c6c0751a521014068803f1a6635bca0a8d1704424c6402987010f1a513c28b818709ba15b2bb8d767079a5dbe35d8538aecf1aec29d510d9a5234ac024804d2ece34248868d26aed73494078976b2edb1344696576ba92201b408f52c9a592026a38fc12b0e3e1e3428c5769880a1462bb3c6730092013428348a5860e2292916c04724595d96142835eaec703bc8525761899a14e2bafc2d3276d5d7622894ceaeb711449fb853aae97011cba557058b0a161cb8257598df250a2b73c5890b0e00dcb735757a98e1c12baac675282a0bd4a13516581d24592ba9c273056502a603f80a896970dbc5a5575186da0d8c54854f98d561b52a19c5850b1253e2906d20d28655d3eb90869aae9b34240c48cf4ae9700e42c48587010e03c401655d586720d6aac6d5d52b1a25baa9dd71b2a754fb69f68d18ae934f4c02a8feaae8f01b40378324ae8b05c41c75743ae86349a9f7c5830b0e4fbaba1cd190b5634ca7f4c1531fd15d062c2858927615cfe11b952eae7b4fdc36a573b8d761b52b9cc2ed27d55026a048d32ae6f05bc0b890a4a72f17f433a939707155cd60d5834cae67519c81c5731a7260f52b97ccf11a36096468b55e78b12161c02e95e6ae5b07c41758286a26b44d467e572b80c201741585729843e088c69b5727876a135ab60c4252d815c96142835c889b11341ea57238b0a161c27c83eeae43133cb8c5127a24e44eaa04d4091a2d5a0eb418592ae3f0b0416c4d599ab23622b8ec22f04155c6e2c185852e2f01a4b8b56cf8b0a161cb675719882a5242a0ac5830b1209b411881f0a61b50546c44d6f9a664c3468d4d3f9a7e16446b7542d81ee50b2b8bc0670ba15c5620c849aa1f3106487c57138c1642e2aecd5d906915c4631085c90b415c3e1299665818a06d293ccf090d763bca873d2790d5d3b3eb878ece9fd30bb419248fb91f6240a70ecfed1c3a11c47f448fb91fa23ec2a288f491f723d4873850d2cca109402680490faa42dc83b87f9093e142c47d50e7a1ce23d28bcd0b70dc243d432d91788f8b1f148c150e79206150428690e70a3a23ec24385750faa42dcb4c88fca1cf240c2a0850d11f2439c47e55bf8c8256fab87cf310b563c6ab86c2a70f0a57ba824c03b20914b7620792dd09f200a41f5570b845a082232fc2410c320dcc31e869f08461f8c41088190bd23fe432f8564a1d70904875511b8d160dbc88d57098c320dcc8468564ae0f18840f19382a30f0124026850a9f9f461c05c4fc7a01644b2729cfc71ca612dc7e755b986d2485aabbd4470dd2540aa6ac10d2b71530e02986ef0f121c14a6183e2a2df0c4ca6a43778c720dda3b7c63d0edd0b6e35084a30d0a0b6a23fc4252d3245bc23f555d894a55729a0c60d0c660a949a095768cd71d743355705881a0fba2d8c68d0b615936347964ca397128c8e551e982ca47a2b60c55f0a5958c62bd9630abb71a8c35788211032576cb60570390321aca35ac6b506615c0687688250d655bfe0709314adfb511cb4b95f4a56f0da43b7c76f2dfa197495b56fda12a195c3b756fb86f64e6ab7cc36723f1477e30991deadef42ec41887cf21da5bd61b492a4a23316fc2dd83ad2a010dde1bb912d03fe446414e56f3846a07c2b78c2cd04a20d3ab77d4590151473e8e7900e8eab09041518754addb434c7fc852d0a56177433086c88b6318dc2d851ff8d7247fc32754e5884a5392b75c685021a0b72944c12128224a22abcc2a72af22092b74c36d25e1539e30b922aa47f0daca73518b86a2557c163923f2316404cab056e7810200b2b72c1b9010e06f2b71c03b00720bda87fd10321fd5b8617994d305f15b7e1558a36adbb3b7490dc6bb1da93e8e245860d2bdd3e067c086bb1f451f86319860b0d5e20843ac82a50fc2486c95856db8a86152c60456d98a86152c65556d7a0b2083ab6ac0430429492e0b3924b0cd214aab69c6690a615b462a48f090d9e3cb2b67c41107d9025e36b80970dbd5b36301845cac13036cb044cad8aa632b2b65c3dd2bed5b2604b8182ad8f0e04b254b5186de0dcc5a854dd84be034c12d51c9a1a6472224cd5e909325372b62c37506de256a9c6c3850702256a7fbd38d105d07ee0fd8ff6a4a30dcc92852538aaa494ab61c55f2c6d4a9686886c50bbe4a92b60c2452b8112f625183bd09793ef67de8f44a6db0ef49b692408fb71a2c3ed56bf8d164aea999c62f21a1408624393331036408284fd09f22f144162ad9104ac6758cc99956bd854e0d94b5dd0cd22755ade25196b6ad73121caf756b78a8a4e42b5ad55920f2468aa6ec63b0aba1b02400c55929ba2002ab9c3712ae55ace318863317095ac641087ad277d5abe7f99371248149162a49244ad5b103c1f750db854e436aa7dc6170cc2195c8b990f4a29f19fc8a7534d8a3a15b2936d26d25c9427e84f95ee98df18bc155934c98cb153434487f698870dcca7d4bf7890e182c2ba881b0d5d2c0625293628de331946218b0118de1bc45fb85510d161b0441886e50aa24dfe2438578a60f07341684c6d857e1a144044c6b8a72117262ec2a70482549a626c68b26fd30f637086b2977312a428e850496032c046324b698626539a580cb69177230f43698c6d0c162c0441087ad2bde121c6214b018c164ccc89d8b01189a) (q (ReplayFast.packedGroup 6 0x23ac46d8ff92a86425c4748661077a46ec42648d9915e244484688d891ef22a445788ad234620647fc951f11452376457876f115222b445391a310323fe446e476f915e1dbc47b88d50cfa5b1a3b7c60b0edd22f645788bd1192423633e964a8edf0df43b748ddadf6228a457d33710323fe445788dd116522be4728c65007200f4a1a88ae91cb182c84648dda1822392457c8af218223723b7c2450edd446e0ff911aa5cb11dc96552d9827206f296ac4a3257543de1b782ab21ee547a967c62f0c9d4b367fc875aa59318bc85451ef807600f48f7510fa01e443c802510180824402963c50d0aed4a660bd81b4a52f108c8d250fb8af643ea93dd0c52305492e24390c52d313a86252860b26c536b671b8dad02fe3a82872d0e50bce492a8c7c617231d48b60c881891ce946666f7818d1b9945fe33b84d8a26719dc26b510d9d3a49ec73550a58a9e4dea831d3cb0a55417633e860b2c6d395e3058e56a09738e4ae58ea2a0430594a054fe1a2963cba7edc353226516062c0871a9caf152c8104d87920a5a3c4844d8191d25a3c477489b8c22186444d4d7986a244ca6a3c075019a4b24b55477b8af61fcc3a491528e7b1a048bf47398c3e57b22b3c3bd20090f061e085610ace247a1e0c87b0aba22020edc0d304b2076c39e87390ef61bec1e0800b013d014e1d1805328c21e2425a92d907c134de205967e9a6703748254d2581ba1034a1b83ec8b0300bc01f940e821f1604967810e9a270dd41b38b6c99471a94354835a8e83130c33c420384ca474a059c2d51cad02a6afa898e80a3184c9b7404f809e3f842388fda809f11dc2398fd88023342465180a91a6e34540768d251a2a328c2c185891a2633d4067807b1a364a5c3b68d1728661e340588d27074634cc0278051006a3464ba181c100221b643c48741287e02cc1014d379946351c69b8d289a8f328c06880d719ea346c689974b25c934dea5d8d2c9a4b328c01092831a5902a669480d101ae33d468d80a91a3d344e01b85890b0e48b2651ccf11946034c68d4ca39946032c9814ca39a261db4651869a93ff19cc4ff85069a27344c6784ca399e2328c689c0d51a51328e20c80cb093527fe20694008f1b16142c394a48edb106c651474787460f82100c20102511cee38a812c8ddb084c112822704421bb46a7471387fa4372376c5fd0b0617b42c48d372e5a4f721ecc0492ec50ac602280431a8d0856109820b1a69055e6c38d131af103be108823c816302c46928cf501de105c6518697221a34940588cf502ae160c07784170b0a174468e8d1b044634a406b8cfd028e00c42c38583290612d420b83d5008e00f42fd85ed0b1208bc11a8d191a2e361402182151a564fe4231807f005a039c08987110e26437439d905d06065c8c68442158086346c06b8cfd0062143420291990f1a08520abc5870b0603bcbb6948281df443469989ff1a2e08840198047007a16142c48d29080e055cb908d2b0562346c96380d707b21ce4a638d0901de429403f972f27623464baf929887b35d2c68a86fb1a5a160c2c384d128420f64678843100ee50f2158c1570b0e34a415880d519e2160ca108d2c856327fc68b94331a32036c0ab97211a5634cc6948407044200cc023803d0b12161c1588cf100fe00b407380ef1a12051498d830326063472158cd19008634cc69484071a2e088401985830b0e418c3768747056234743b680931a3234cc11085fb0b0617b423184d1276a5094ba192cd1a110ac604985fd046e36047f493a10561418eb908d2b0296051468e8d09046e418c6c083cd284936062c185870edb5db41ec41579a6634a42038cfd1b0233c406a8d6f0eda051c0a48d1d02ae34aa3b6c9ff1a2e50cc68c80431a660884019803d0b06161c37586f90e1a4ff468a876d27de4b529fed4331a32036c02385890b0e021ca16802d1a12039c98d830728a2348a9f7c4b508620f62972c6730cea0404b548d1e9b03513ca3749ffa21a27fc6c097551add4b1e286869a9b035d3c4ffd3dd05d6347a3dec2f127f91e362c1858904aa5bccb9740b19a4a1e3405889fe8e1f0c0c6c0444d82824b1a1fdc5512c1d02c62c29075007a160c2c38d2708e211dc6948d3108264fbc226949107aa33c425a843129121bec38787bd25ca5c8469583fb0162342427281450a2d02c6058804901de456c0d29226a5cb12d43398cfd09aa4b94684944d1a2a4b540a386991a39513e22b8d2ca2030504b4a49ff8f1a349469685830b0e27f44ff85c1082e43cc6888a0093ff16144ff858313fa170c6994d738d9e15c23c6cd250f1a35cc696844d0b06161c9fc942108ae46641ea80691a3e02bc1398d6e9ae7160c2c38cf1226a5c846968d1f09a25ce4a41869a889b160c2c384130899327e64f91009a2319ec30896829a1f344468784df09c63432687cd7309ce343a3c6c78d1a4a19cc2c28d31221a34a483a84731a4e34b49fc8d2b2832140c26f8ca0a82b012407b96e68f1b34943c6910da7de34b2651c5830b0a42023c6cd250f1a4fe4696478d9a5234acbb5910d1a4a19cc2c290751a4e11c43c696e701ee141c68484e519464664ba197410d35466633985830b0e105cb9894828f1b161469290751a4e34acbb58d1f1a5a5dc4a4884b519e234a42028cfd02920344018878d19fa00c42c185852102) (ReplayFast.packedGroup 6 0xa8c00a89190e72253433d80370d5d005602780390076408c21a801310d600641a8889f1176577c3a7882124b9004e02780390076408c1a88013002a0aac4454015854e004e02f8299009e017401c803b20460d4400c806100c6004c41a8839219e4fc2009c04f007200ec81183512e560054009817511850a661c38061002e0824009805d018a013c01c803b20460d44b9582991dae11ee6ee829b1d7d0a6602780390076408c1a882c72dc60c4400c888b0fc600de41286e7073d00664488299122a013c00c80390076408c1a8889d10ca026445c82a308f600dc6cf40198b46224448488ef00c2005c10488b9086a254c1bb89512b0e172400c45a391220a9c45c447b809e5cac01e91f100310a6639c8019912222e4153805d00c20ae4448843512a6252c00b806100c60a642e88641274e224402e8039003200f4031892907d650d4498849b128a121c7c88e47096e1a547cd4299912223bc0308017041222e421a89532b0e25442e181ff1ebd013e448801700c22284027847b0b820a6448a88ad1296170c46789508533013c2d1890f1152182c14c921510421eb4af784871225168e23d85c1053222b42d1889b0c36222c44a921510421eb4b5c88988c370a6433f861b115618c4a2a84871165186e23d85c1115a0a64319867f28aa538c4928487128111ee23d804f0532224424b89150b46227488f87391295168e02e80610572224444b890a892f5ac490a447b809e0a6444888b9115622a433f863126b6222c44b835b10990a3648385c31209013e02788ab0c66224449486170532485415388210f5a19442458920809f0a343188299112222e433f8485009e5154445404f851a121431888911172185c210805d00c610c424b88a10532005c01d8061009e15042d194e710421eac3d684790c9a0f742e0847b2bee083445b85ab1e65168e14c8039007600f47a68e5b05aa3ec434b88a1007a005c0308fe3119e005c00c803d00c2018c10683ed116e3db42d58fd8809f2284027828d090a18c444888b90c2e0a6400b806129ce20843d6864d0b82233a23dc03b007a17042c885a2809f0a342428631112222e430b82990cfe01740318431092e004c0628017003200f4030820d07da22dc027847b0c7e11dc30d8f708c7f0a342428631112222e430b82990cfe01740318431092e004c0628df90c371abc2d5935088f7224445c86170cfe00ec7a786af10421eb48f7864d0b2222d2146c28d090a0a9430d824100ba018423d82b50c7e10840318431092e355c6aa90010ffa1942146c47b11220a3444e447b80ba018c21884970026031400b803b00c21214146847b1be6082479982b905263cea23dc47b00ba00e403082b9054e391a23dc29900ba018416a847b05720a9c7bb447b88f6224402e806105720a9c8f7894b0d2e16447d0447b80ba00f403082b9054e3e42146c60d05321a7433f86af090a183431f842100ba018c21884971142004c062801700c2208440c87ab0f5a194432685c1118e11ec67d83dd2c7657dc146820d1bf1231e242860d002e018414782932c7608246a448a191221b5223ac1951cc90a6645082a700ba018415c863311222344305869d086a234c01c8013003200f403180c5118e233424d84872bde38046aa87fd0dc2493c464943511960fac2a58f951f3e11d4367900105323e1a485c35b2af923de252852e91b70d8cb2648d985560a9c44548cf8412561a1bbc24506ed22463698890918700e401b9130915f1a0c92440b381663eaa448c03b115e224445ec8bd1d6522be21a88bb113e5cac15196dc912310d444888d911a5224621a805d117600e401d806105720a9c8558e2912160b54a7b446fad1a41f4af4404f809e385470b846f1c251dee30a877a911f109484295e8886b22bc31e8373054e10d412286ada57e0e6a21ac8af054e0dcc02e80610572236c31e86ad0d7e00ec01e84351fb623646c388930716235479c8f85218216447fb443580ba018415c843511ee55f221ac435115e0a9c31e888f288a224221ac60f115e0904153805d00c20ae446d863d0d3e00dc01d803d11ee3cdc6db8f7f1aa2233c0eb85912a32107c21a88c30c46486c23248cf91b65a3c35688cf2a0a360247bc8af054e017403082b911b623ae35d8edc91d318241b9863d21be427485f48dd807600f4af685a50c0e544a46dc6bf0da922c60b288b0915f22bc35688b90c5e236444588dd06a6236a46ec6ad117222bc46c888b0c5e00e401d902311b7228cb2788a691b301740308357057255f245ec6bb1d7122be45086ad11725a3c45a805d0076018415c88af1116075c1558f370d763cf2457c05d00c20ae435688b90c5e00dc01d862521560a14453823f2106228a456c03b007a56ca426c6270c1600dc01d803d05025604150846109021dbea5486b08d5b1ab4457884d117a1dbc45388a306f6592a3b7c76f0d5b22bc42688bd112e22b435696c7112122f633e867b0e7224ba356c8ad054a0904426860b0c5e00dc01e96c706e64624a2a86ad1042120447593252b1122b64268897115e18bc45688a3111619f4345836f237d225e02e803700760184313824d05720a12426c8f706e62374457884d1af20b1cb718311117a19f446d90f7112d22f6317946d21962242426c8d9117a19fc457860b00761ac4356964b1032))))) (q (q (q (ReplayFast.packedGroup 6 0x206e2bc881b0d6548be33c84d3076a02c2907d35f0f9547ee2a1924aa3df525cb7d51d7adc201ac11992f505e947560328324a3970b3c0b78348a38b15240af90c50a594706515848b13e545f62518423077a4904b57917d0fce15cc3d18438a2fb0ef48be9240a37f09049a047d78f321f5a219c62f04860aac1b486c321864af43fd8432a36b0dbc34582c51172536cb8151af84864ada8d1c06d23f54686306848b2d11462e16090faa2e7092ca4a516d85da4eda8b0c41707560f5a8afc1b1244d457611b82330501456e17982c9041144e6a2c94228e3f051438f512f86de44bc863509f8c62121c84f45db8bba176cb1f51238ac214aa813c5830cf13fee878854723811ca615393bf2ba60e5a38ccffb204d08063e587cf21da1ca2003c2170e321c1405b80070012080288fc155099e51ea88cc38b0371444e1be927c8bc31a2c87890bb0a8e1a7c25185290bba17843648c6d105543e627a856aa1e320c486fc5472665433e334832ca187090c31782ab2c4a549a85fcd3728820f6c28150b586ca576a390c7210e0542be1228633054e182cac4877510425a1432e86b0a15b584c75150a786ca423280fd01f28ed428e1cd9115100d427e2ba95f30c99423630582a7219a1aca842c36d073541f61529546a0f310ac1d95021823a009c0f74e418c3e1aa4302909b04a654ac0164e3f805e00cc01a80311c82364422b8e3ea02b175c294500984660c927fbc36526b13eae0178035084618348d78faa9fc71b0c3a488c69fbb0dbc95d4fdb8b5a429c8514fd9806600d434185989f6319a41984fab894656d27cfc2dd2272097a7cdc6b320f25a627c3c621049a0d44aaf81ed231655427c2c0f1035205ca3d4c20f042201bc01583ec87b31a341ef86370aae109425287a908f1004e00983d89eff004c87c4f6d80265cda1e4c01307913da6009923c9e9f004caa04f4d8026405279ec0132a1d3cee00994b09e67004c92b4e8f8026402272dc0132679387600991d69c37004c8ea4e1780264cfa70ac0132465384e009929a9c1f004c9304dfb802645726fcc013215d37ce009915e9027004c4094db7802645826c3c01322b5360600990ac9af3004c8784d77802642d26abc013218520560098814805b004c0164071802601c26aac6a902ed352631e880099f7096449748298ce620a405848098af61a0c15f8808987b19cc3378778941b19041064953828604a24a8c54326a5253630b909e8bab1a742ea49058c6624124a5c6a12395251634190209283055497a447f8aae11fa498c6772a5924be01996d4925319f4b6148018d122002492c67d2c6d248633e96b691ab182446a48d391a602c2261c66f098520e624288389233106c6bb43fb8d7e0fea48ac36f2ea1244e2fb9118897b1a0425e49118c265a6a487c61326d9242e309954e8e8f0fdc3a3452f858e14ba484c62f2d65241e06696aa8e531a8c39449058c1e4dca477c69d241d23762fb965491b31a8491748d58c5a437a469c103141923463189672919f1a0c89148cd8d0a49ca465c6832815232635095c0918f183c9bb48c382be55ca45dd5b71db922e61b79510886f00d4a30401786c659aa005c60d2b5d001617896a6800710dc00286fb013a000c0058016916f16741d584c5290522d60cb814101d2139c05c941691671b8480582c12456176419548b186aa527a456c6852509228e25488a2915712a428e84d49153065473748a786a6527a451c04d00921474283489d89ca386a1e0c57107822272450ce8f08e23a4a1e0c3c11e59227e02680471e4637bc2388f1a913b15c44a4893f1256151402680471c3907067f99371200d043e0e0810e91370d741af833b05ed2266232846308261e5606e849a8e830fecb07854515890f860aa874125e902e638387950172002c1f0489781d24cc244ac3a307ee0f0a449c02f019a1b7a448c4a92225222e2aa916d266521ae1ff84071fb92196018802f1b1d130e0aa84c325e9213625285572721210631887ad0f5612148e24839884218c423c4835852a0a4c7b447399c0a37ec1488e0e8c7f12b40ba461b8c1e0904152825a8b470c9c66781d70b461d6c8158bef242d168e6678683255a305a014c025005205ea297c35105e510d6313824f014a0a121bdc08702f50a665668a7b06f62a2a146c14f2d49018e019927080c30b2c17c405f828a04aa02ec48b090a3102027c77721da42ec412852f0bae1aca01ec281050e071c0f9403bacd643bcaab403985fe445a01bce1905363dba00cc67d22e654ca00bc035086e0ffc8d040158bd617e414440138026013c01d803d002a229c4518017116a16948f888d9111644842e48775116e1eb431688dc802f004c00a88a711460b1400b80190c2219ec8da88b11081005e0098015114e0d8c4514015802a0a9c1b28019048a182c01c86b2802b00540098019009e00f444988d523e20a9c1b596bb12090056009801506ca0dac46a4015802a00644508013002e018401b89050cf60824319935b0b82561c1464039809e2064412902b0dce0cac1cb82bd06225b8a01bc24100321864027803721961abc18888192dc640ac15e832a806f006430c865d2e025a1200ac2a30032186431988dd187a1ff2009c019009e10d402f805d007200ec0308063058e408cb7183510622004c45d889f0c32) (ReplayFast.packedGroup 6 0x1beca3b848301393b460d692269bcb0ba433c4dd9808600fc6ed4219808a010c76342178432376411282171ec9376610c8f5504363dea10cc219044e088c7af4da98436089c7604da79da208647784c3da76630f26cec2272b9936660d285029b1f48740164931859e24c2527c4a31ff5282e415815f216e448a4f7c9591bc23a6c0c48e68933b44a47164971a21a063c0c58dcc800f0a4c00348b588ee22d242fc85f245a466242fcdd71cbe065c75247b5932204345274053819601940348d9d1b1636c46d488651b3e363c6cc8da700860fdc23b82170282014a3cec07700ea375a0edcddd1bb237c46ed81db1bc919c6936809a8b2f073c6fd400387fe000a187c487218907f60fe879d03a202a4187859710621b943ce81fd0ce219d433b946503a202a416487b52de61a6c28685db1306599c4bd47b58b2e1e7441886e5105642dc41787ad03fa0b940e880a9293e1ed429985db0c5e19c433a867728ca260c4be89810946151c29485d710be193c2e092c70d35217e15389708f6b18bc3da89791306122c326842313011ed60e885da8b2f07f43ce81d101525bec187c62f12ea090c7f141fd8f3a4ff40fe89c9061e20ac86f89c6861f07f40f689cb0c124ff40e8879d139219c433a867728ca1ed418786570b2a170434d89c10a1a154424392ac861f1ed40f681fd13961e749fe9097105e20c43d686e50b2d07f63ce868b27fa02a40f694432df620bc415883122221eb43728597144a07f44f7860d091657bc4ce41fd90be0af434596fb105a1d9c187882b201642dc41787ad0eb218bc2998a0b143e128c24c854724323fec294816b02d2179c2eb8427133a0a9caf7907b294607f42488fce8b2f1e74a2186710cea19dca3282bd0af6165c299933b143a4704504533b8c12074499d88af2bea265299dc2bd0b821a6c28696670af627d44fc91c18d02548a2cbc1d10f3a19c433a867728ca165c4f691c10b821a6c286966713c9470630485952bea1d2a2cbc6090f3a18bc9fe81d1288619c433a867728ca0ba429b91c1143a108c8d28a130a3a50d434d83b50b82165a8e0d33b0916170434d850d0a3a4ab42a68a338a8e28423cec79d0da627423cec1d101521e7436985db13111e763ce86d3238227cc0f68a2f0c1215ec0548a230846268c374c6a3048a1ba23cec6d31456510c2998a0f144607b4517860901521a8c4d1824514651ba631995172bdd176e12191210dd2231a2b2c5db2c3102a6163879d13c226f49fe86770cea19c44ee86d313c6159441787ad281602a42e0869b28ca42444ef8609131e5ae44ea40a9858e4ff44de8565105642dc41787ad0f3a2784964933b12ee274c1ab938513b6275c2a384a30a52175c054540b858e4ff44de89dd0f3a278436989e30aca20c4372850d13b6151c2bb5401878e00b22b2c68b0aca263a3cec2c713ba27544c7860b090e57bc3fe879d0dc21f8c927913b12ee275c4ef91f120260ed4a5689d2a7fb0b1c9fc95cf137943862438631084a11e487086b0a7f30d8c1b2898c939b27044e489c5138e273424383d8a7e3104c24e53ef827206d29eac68913894f2e1b3836312b54836171904c89d312942749698855f0abc90653a785562b6a404c547218e1a2c404882a8c9b18343d687a108725a1c32652658d0a49929bdcd7721354dde252855b0a554b2e12e92cb053d488e91190c0a6e703c494050018d42122c21186510ffa42dcb3e90009eff011c7bf5371846209b415d471f81da101438f53298cee134a96fc149029638aa3c4c4c70a711bfe01892de87c714040da43a387ee0e8c238932907c61e2437f536f87d64e0425584d6a1470d94851422fa2d208bc8ad511d83ae454c88e9240a6db1a444e850298a1e31942a69028a607008c981535f839608329accac91962157c66f53539bd23b241498ed8a6a3563454853419426156450e533f82fe38ba99ec0db00e1471e14591c695772aec4b3965d15152aee55d93d513b92aee0ae81671439158e55d8563159a336c2ad8ce2a637147425493b7231a5b3c283530380420b42519ca030c62121c2a295e9084a1f2cb1895a70f5628bc519847907ba470a95fc04b045e01c295dd24502be56543e752b78d021f6a956d02926654a6e0e481f496630b045985285851619e48e3d1c702f549f631986310c5a2e02939d4351a6e2242881d1030a8e15345ea510397ba15645eb500597d22f8c2a18bda9f9312145be4e5593da12144fd48af8d02165225bcfc91caa12dc7e847e5915e1f948024c3b8b222b8a61ac4871355017602e8c3b090e30d251cca3915fa057c4bb4ac58c5e4a5a2d1cbd31636168c6274abb957615542a7854919ad2aee8818ac50a862aea938d3d72c1631a2926c5c92499440e2a8854d15452ece8818bb29d6b3b9475a82d51c5d49860b28ffaa4af19dc16881330a0d0fee1fd85470aaa2a927d8d46728d605ea64fc06f00d6149a5d9cc9f21fe338a598cbb3057e2fca4a2c10d12892ca680590b702ca53ac29585e71f612c8e163835329352c462eb865b0a512b8e5948b2316222cc42a38c4315c5492e2aa93329e8b3d147d382d51c9d49269d481f0a47b0b240f85233854e0e72588cb11165148363d687ab090e5a2c156847d08f20ff49064b2f85820caa588cae30da62cbc30586b310421eb4af784871621)) (q (ReplayFast.packedGroup 6 0x148c34a92f31c02117c26092e50711380697984b528c638047968db31e4231e42e1935910be2a4a8ccc28b22970ce4b214bb590521a9c1c380892b2606da01bc69504ea098c753827304da1b4c34c85230da24bcc97f950f2332400c8a5897125e640d47968f09006e2dbc1b58bb4a2974bcc3c583d5206a3cbc7968f09006e452c63c40379cf600dcb008a7a806f00dc982550f90521494353932d2d25539e08e93b700420314afe54e3ab0e530e1f5802b0411324e4f28e7b139931e663c8caf18f2121464953539e5e4d4c77c54b18bda17f414352e182aa41bc97083e0a95b0e1c0ba549b810203c40bd5497837a47640bb54959daa192c77c52098be24822a48c07128d6438c15b817aa90f17acb1c5483870e06f2753c41d287d38f6353959293cb3954245848713c936ce71e8db302fe3a9a74fce9f1c6951ee20783f0a3e7099c8f95477a5d6117a74fce9f02fe36aaa36c151243951860aa918ca8a3085ca0b8d46a89f50ac01483d4874702c4ba18cf51a52349c1d18cf0a8830204a2e533b84d6556c99d543f8d4e561cafb905b20c150ae3138462a847093c9decf3b06b510be22f842f01160394a3353538c963b72962c35b02ee588c0f3953128ba508c03850a3a8e206f27b9d41727113cde76f83931e15390e48a8a7306d22a0a5a1cf371ee60b54721479f854e2d1c59a8b33167a2d0c3cf4fc1969a122c5ab4ad785560a9c56b4fa7974e121c5d64b45968a2cfc59c83d916793d86616848718212ed65498a7a975f02cc5d783631daa192c7e04baf975e121c5da4e8586263a147d383071ec109f613e94868e8b17c43a24f179e2e3c961538b6e9e2f2ef402e90a316dd02ce76a864b01653ba615390a29d9300b46ab83b29bd357cc3284d479bee3bc479293531dd23c5c6f48f491b263b24018814707fa16aca61428f84ae0a3c6a34dc79b8e38b294fcfa91ca20b547a351bd82a251c2881c3711dad3ade75b8e349faf051ca154f499e4637a423b8f16816702cc7a44eb79dd20b5475b4beb97962fac5f083d917b137de0228043007e37da7e9c26d0565365e0188035005e365a7d6d47f25c64b127c8cf531cfd362e1da80b10d4e09b411891bd25d5076e0ed8d8a9ba701146e94da99b52387c0a18e2a9eef2a4c54d4bbdac4e121c5de4f67a5ee54ba7b1c213041e085a79fcf431e7d3d4e94f80d701a636aa700ce4b1c723e447928ee9044e3dda6c8c031006600bc6c84489891238027a0d587277a410278ed4092e5e2b8a746ce8d1f1512268338f1d0912440a746cfd70c963f4a700d0671de23b647008d9e90d70fe44354e879ea63d0273dce7b1f5a3a341818f669cf73d8c74382fd1cf53d8e17f83071ec53b0617f83071d8150f689283eca86f17ccb6651258b0e4492a13c18b1d3550861558a409cef39943258e76a82f3b749f8c64b1e5d08a611493b920e5373e0208dcea777192c780510d854e5b7a73cc0411cf125c688689711bae065472f4ef19de238d27c9c2fd1cc5364e7c98d929cff3c7473f533b876a02c413c827f04d61684a318604a5cb1a9c7ccc3350cf13c7678e8f171cde38d499d8f249e3b192c78e4f9381ae50827a1c225043a088c9518f429f1f3e3c7c983f71f313e3e20183fd1f1d3cfe9518f3ea207032c06993f11b553c7688183f91e39380624080d51c014a6e94d81f5258b162433c52a384264eec10b4f3f843e089c79f4ef19c52192c71e4ed39da6192c77852198066164420183c49f43224c38092c49eef3c54a0b4e79808a010c73c4dcf808600fc6e74f419e8208847dd4f53843e089c7a94e27a84e08c4b15947e9c4b01047bb4dd9809608ac0384dc79dc60b5475940639b8e387c7158e3d1c4a389c6ec8143080e018c3b592e49b8f03446e34f918902392c7398f2f25463bb26cccd990a0d3dde01f8dcc822f00c408b4061a98a018273fce291d7e3b8410d8e008c5309c43144da79e2a37646d386ea9b53051c0a08e669b4f36a46d343c387fe0f0a723ce471f423e447bb92191cfd4cf6023933ca867032c725804700e148661139218a5cb0c0c18f52a3880e089c880448d846208dc17d4489892212342448c76a53f367c06a8ed89e0b37740668d9e9c973c147254a938916121c5494f0581aa03446c54e4b9b5603346f44e45a5d61192700ced91dc239942039100915322a47824dc9808e03640384d93a5464a7c70046559bba39940cb8ede8ca7392c6c98dc925ca39122e9c6550ba6194aa16c2ab054e2b7a20bc417074e34dc2e483eca847021c0724fc98bde17fc2314ad985560a9c56c4f3d8d4e1904a5a8f3c96df2dbc7e48b74a843033c6f45417a20239ba3f5c04d081601c2004c0090fd5503e0728070a58f012c9634dd3807e374aa05d3e909b54ff606780d31b154ece14a8d46a6770ff488052e7a7020fac1d784d8a58f3cec01681c505f149b60a481411ce1223615582a7111948b62c485ed0cea531417b521d8d4e4cb2389c0450e2548662019100a38301640f8519990521b5434d852511561a9ca3a5129a7b64fa420c84d6a2471a6c292851d0271441e1d3802ca20738f48808e769c2f35dc70b50058a9a150c5114fe3a20640127e7c6a70d4a1b52656c54919593d961ff91069ebf17b42fd84608e8f0b9c1f0470988e24b9c38487469eab035436f86ef0e02) (q (ReplayFast.packedGroup 6 0x35dc02c804728660032073c6a706b64b941c383350162085490191630415018e36893c3264900366d48ebd1b4e1c3439b800d00c638d2039c1c9006e132c25f84cd096a1a9c96284310c4e01cc34a86990a46149415886d10226161c2c486750bf602c41f782f708c2079c7bf849b00aa032c0739471041236a46a18fd681cf162489a8d8701ce08346a18df719f9044e35382b106a2189c90e96230cf246643a282c908c208441c4823d01d33dfcafe4073a58a072401b862708621aec26584bf099a12d412a86a70d2a1a641ad8523277209341428fad2546077c8a080e925ca57541c383350bf602c489a920322c600446d481011d9210dc0398d071a1a19c467940e98da24bdc992400d8226003407481d91cc1204e77890671b52069c1088da71a8e1c349938e76856317ac2fc85f52c460a1201ccda91da639dc02080e921ba1c4438d811300723ad20e4c5230391082e6d480111fad072636580370d76132c25f84cd096a1a9ca3d81c925ee126c24a93c300aa032c06e843108821a5434c83b310264b64058820b1a860ac4786944d1b523f5e21b8d269e1b361c073913519fb3c3468e8fd719f944d689a8cf0a5b319e48f984351e75204e1ad88132135072636780370d76132c25f86a7258a189c230856d0bf610b421586790392350479d8d7906b5072625f85fb0cf210b4301862709960a1434a962303924ee4a3f914100ce35dc062932b051606d2962d767006d4a661f082e728c11e7e153879f167e129459e517f84724cf2874c2fb1b8e217c4ac40ef84e609e40774fbd8e8e3bf2746c9a5136a262c4d390e913711c3e7168e691dc61c3c7614e0192da25ac4ac89690b86125a6c5ce731e12062c7514835906a1ce2244ce731d823c22217c95f0916259a029c291052a376a01bc0530d2a505c21786cf00a61a5401b9177092a1a649c4442f80a61a5401b93b9270257dc8bb8495263e07a42c186a725d6130426792250d3210bc6ad935f28a110be77e869522ee12542c186d30d320d6c972833b038b3a3453e93871f39014e34a8037244a4ee498f8d8b1df900de02986cb0d9e00dc36985250d32148c34a86a71c0207142678488838b1254313852525ee3dfc291849b00aa1a9c414842f038a10fc97583c72136508c30241c5a5ce1254313849b0196015498584d908ca12b43a28d770ada07840e2818725465324753cdf71cf736a46cb8f091e1a1bbc3828edd07260a9c6d089071bbd391605280a72919380602986cf006e1a645dac6951ee529fe38d803884f70bdc9824053806e149429186a700a6133c244827a8f3b0bc41424489892a4c2c313848908ca17ec3a3427b806e09ec34a935289130a04a5892e084f7149402986a71a5a1d1a029c0370a461a9c414805304f610be97b849b092a4c2c02a8627050248241438465038e4bac1e381f30596396a1ecc6a7238e57f213dc695006e014c9a94261a5fa2df45c88b9d07b22e5a029c82904c21b3434a8523006e1a9c029826b2612099e76e8bb51e5d014e13086cd105200dc36985250d32148c34a86a70912099c13d860500a6588c0f381e1095612b4260842f0936125402a8d7680a720a490e8da925ce12d435395d520e6450410b93bd14fe4bdc24d8f7f092a10c40658d971cf2014c7868f110f3a4c4c3754a7f88be29fa244c5251052098490e852325ce00dc34c8695096a38041a882f705960b248bf84890936125402a8435280112263a2942b289e29f474f84889c031d1441486cd0da61a541ad95d52136324e24a8a7f9e4229f64f28edd0c9636ca130c5230da200dc13094872616356ca5c869525ce57dc292869914fe0bd41659037027206f4a4b8a7c94ff148c368803704c2521c9858d5b29721a5434c907325ce5142130c26104f21b442fb85eb0d2a148c97395f7105200dc36985250d321a9c2868a7f06a2588c0f381e1095a13045068465092a04e49628c931a973b746d98bb58c963c8253fc5f70bd620a43538f7325ee12549718e4484c31b442f585f9006e0a146ad86950a464b9cafb85250d32098417b82cb059204e4108917f25d206f49f48a7d92e20e8a130c6d10bd617e401b82851ab61a5429192e72bee20a436985250d321a9c1ad826109b219e49f492e9059e423c09c863f92e206e41d1cedd1e5e29f43258e7a84c31b442f585f9006e0a146ad85250cee12b41a7808125b218fa01bc5250a461a5412a86a7278600dc9ac8bb514fe09c411892e129ae0984753933d0b124fd46a583a294ff1a5401b9359176a149453f80df04ee35046ad86cb0d9e1a642b68e010cea4f4c17994e69c031a9c8c6906f28b248748ec929894ff1a549ac8bb51c023ef253eca7f0b8629f27dec0370d2a1b3c9ac8bb5099e148c9e185250d4e46348ec86cf08be3c8463c805d16de0d947de422b84564d7a5dac4cf0a464f0c29286a704da09cc3a3845f1769518e8279304a6b300dc36586cf0da61a643538efd1052148c9e1826d04ea098c13986051a824d649ded2eb28c60ea46bc842d27794d668bf84d908be0bdc25594b3260b57641ad4e018bda17f414440379dfa149434a86a704da09d41398037099e1d1c2fd8465176b12546c48d7f1a7e31e23a3c747231900de41480370d9a09d4292921d0d4e098c3028bb520861a54753827323321494414921d0d32) (ReplayFast.packedGroup 6 0x31e220ac4950d4e4a646bf82b31ab10fbe369853b07de3bf21fac29b1eb50fbe36986990d2a0034353835d06be0b1c15983ef06720e1c901853b092a3d4c25a882914fa352c9758e47054e26421f7c6990da600341af835d07de0acc24a86950da217d48f184bf1ee50fbe36986990d2a003436783ef0a763bf41af889b05ca513424a85230d4e20a4973828b25d657dc2b69657206e061c6e78e4b0566085c73d43ef8da614ec1e9427b86ba09ec2fe95d087a7003434a86990da61b3c35388291dfa09ee1ae835f058e5bc4ae891e325d609ec2f98e1d0b3e47021d1c6a7051652b4ac9423da7124eec770403795263ddc2428aa6801b00dc006823c856337847618da31dc639a476a80cd04df0c0c003423d8da6088629c8efc806f00dc0068695044208f4131c419261508f613993f70a724c32115c5851a6234746938d091a325d0c27383031839088601b800d27ee5c642fd85ed044208a629f8d2c844314e4232421582aa4b5a0e4c0411ba5043ea7e817706a207ca039c6cd2c2100de00686a7205a1a543698037051601cc13c826b04fe4b4c08781c90bee1b34b8a82150cf251b419d96112c5d085610585391c89082e20a83ab25b5072635391990da1043e353828b0d9638f4302833b2a6903be3048ce680e703bc313800d205a01cc353803705161b4cb8a810f22961b42087c53925fd03be006902d289203ba039c6cb001a00dc64f8695205a0ae40878627193e40b4353971503924ee403984608393189c35387d10cf20cec71e410f801a40b434c86d30d2a512464f82b90d9e043a089c41d29c657da039c28b0e8a0ec40394037801a1b4c8168037022607242fb86cd0c821b2c6ad9715037608549018d5b001a327c107820a842b09fc635420b801a40b40dd89710d2a1a64139971504f24c7c369853f07450726006902d006e09ac353827f0c0a0724a2c869504e6082c22482668417003481680aa8393110ca244113801a1a5401b8279263e09cc64f8699205a1a9c20a93e9236e4b6c1ed8527267657dc012802b08ae054436686cb018a283431f4037806e003464f902d05725c5436685f70da61a6434a810f0a7250aa087c53f1ee500de006902d2e2a003401b86d3021e14e422f410f801a03be34a8c9f0da640b415c853f04cd039e79f8f431e6a08847bd40459c7236bc7768f211d463c4478c8147008a3d92039d6231f5900de0068c9f0da61a6434a902d0d4e447c20a80370a4e015c039931f25b64ed401595f7041a14e412a80c39c723ae46d78eed1d463b340bf810e80e7189c353826d23e64e0421f83a9088a10b4afb83d7244a078c1ad8d790fea576436780c528a100de20a83db07a64c7c1d491f2801b00dc266800d096a148c34c8525018601cc04081c90862189c22480a701ce161c2fa80b1282a0faca488da90022084c7eb40e78d4e0a2c07781750d9a51c4b08407380e6347c01b800d0d4e132c34a86d3277201cc29d84490c4e1a6426680e70d9a4c8c82a826904ca044a0e5c0b3253d044e17d8dc70f3e3b52073c6a7006e12fc33c800d09961a5436993b900e6030c29d8449014a149434c84cd22524c44945947b1ab60ecc0dd947512e2082c79d80e704de08a49518ed52776351a061c0730da6149434c85230d2a003401b84cb099a12d435386cf0d96030ca2680811b5214ec21886270892029c077867501624fd468283f5280600448f2817702f6061ca358213086e43746b58d071ac229fc68640efa0aa564a061c0731a3e00346ad856d0d321a5435395fd2656448a039c6d30d321a5401b84cd097e003489486a704f201cc06192e90cf20bdc2fa95d50da1030e01b84cd001a12fc894869504d609cc353811301861b34074cd6f2645030e01b800d097e133489486950a461a6429286d300e6044c053827904e64c44368827b0bea356c90e81bb12e2082c038823d039603ba039c26b04e61a9c3658d6f26465d9a031ce291c6638ac7188223086d003601b800d0d2a561cafb86d3083a132c353853b0c4e416c830846125ee5a02006c073006e1a5400684cb099a1a9c29186990a4a1b4c06180e923ee123417d82f503c20b2c99e975504e2448c0e480630d9a5984ac98d772bfa217c105c88510f621fc44081d98c163e6a074c0c30da61a6401b84cb0d2a4ee400684cd097e1a9c9c58e27002a56040e486272136564c0ec40e79b8e217c5368a61148e5af453740c38da6149434c8073006e132c34a93b9001a12fc26686a72962482414094870da251b40e4862721360a1c230824f2b26030c0f380e90711030e25a86a71f5a08a403380e70186217c4ce8e0112ad039e0c380e680e71a5403986cb001a00dc26584bf099a1a9c9dc81c90a661a6410582fb05ea5d54b3081e1059635046bb420b8c4e1a9c9c58e272b02426c71e81d99b8e267474641c9806e044e369853a80e71a9c01b84bf001a52c433c82810996482436586cf0a4a1b4c03991d903ce487429d862708c20a1c71e94cd1efe093c1d995fd12e23cec4428873214e23ea039c6d30d4e00dc25f800d0502132c34a93b924123eb4039862725ee1182073c99d0e1d01ce29d8036801b00dc26584cd1b2e12fc25a82550d4e1aec0e4807304da09d413186950d32148c29297670862018c36680e705a60bdc33a82cb059208ac90e86050882)))) (q (q (ReplayFast.packedGroup 6 0x39cc0c68f2c936f03748c2488988a212523e8c7d11e5921fe1ae835b04f20bda41ac655106d204e251906288ef11dc78c476f8c161dba3fad3fd1e091f4678c84771bd91e7e8f181768e7314ec77e472382e21c3e166802c8ce301741b28b6e8ca74fdc145464980ce0c9231fc96d12ca258c82e89608bab189c135860489cf1a3c33e85d489b35d3468a44cf8c4e0a1a260c62704960a12246c5eb2ce11176b409169050909867ce8261019e386222cc31329dd09861308f9c81e704740799462888709ccaa543f5906a1ce41fa8f8a883b57441ae441589ce12fc2658f5f0cf10fbe8f1946087b33c2473981951bd90f4e230853a866f3b5c0c58e9685634c344a0427b8b862612137c69504cd09867488fb51ede386401cc14304dd003601c86d30a72003211ed7190479003600680390d2a40b464f82bb2e2a099a012c45f004a10b48f6420d858e1c8a059c177133900e635385230a4a083401c84cf099a02cc9858fbd047b17b42fd845c816700e4059820c842f1b3c089cee31de603a61c98ed48167133c26686a700c214947de40618bda17ec2324039801a018407494c10102512c291930b0d321b4c106803901661a543538113042e05ec68f828a842f46f4a41411382ea35bc14540e9801a1a64369820d00720184059869522ee03a497b811303970fbc17a4113801a1a5434c85250da608348bb803900c202cc08980e925ee3dfc10b84cb097e05dc15986a70f3e46f478e81ca842f0acc3538829051605ec01181f105f6076e6e38ad71da903a60068039041a0184089817705661a5401494732bee1a6436980b30a4a12d43538f5301d212fc2658d97264a1b44a3881a71ebe19e40e582d30592204a0e5c6a707b219e2089c20d0072018400686990da602cc34a917708621494353850d23ee46f415981cb097e132c94d821709024bdc7bf844f0882044c107948303b61b341a18f1d0c09076e8fb82b31de608f46e381db0caa0a545a2423d9b8e2fac5338a6303b229a210bc6a7264a1b441a08d6f0cf1072e77e80b38a461a9c1ae835f082a226c19d86d10bd617dc2fa962325d612fc232930b08b9018605980610d2a148c006930b0566045ea4a8f0081670184106869522ee1a6425a800d01660bec17a844320be0fbcac38213091a4bdca3d899d1f2102ce00686950d32083401c806122ee14943538117097e4a6c4ce81cb28da0acc05941cb9a7626dc6b440b3933a02cc94d8ef925ee3dfc0db90e8822f003434a8699041a00e40308525105251b4159899d22ee03a497b8f7f03ee06dc4f7885f16860aac4aa40e98e1e117a065d1970da1018601c8695041a45dc36986990a460034353835d06be09ec19b8335070e1b3415982f72406417c6d49587042e51ec73c80612616512c07482b328a10186a3d82b305a610c425a850d0c7e1204b8a917100aa032c6db849f098212fc0308991054e3e3c42f81170ca501861598f2d1dba36cc1308ae5285a2b84152864923024d8c51d40398d2a08348bb86d30d32148c00686a70d9e1b2c1e9867100723fac98580812982019c02a823d0562132c22d817b004e01840fb8ef9175e072c7d342b1a88220a426c84591c7908f604093a91aae08f42b68f6d26460d1433c423d90524b9c145878e80731a54006820d22ee1a6436986cf0d960f4c338803905f6417c17a83ef091a47dc165837b289a36a40bb8187056100e63388039083a148c33880390d4e08f477e9389089e347c71e479f83ea4a6c011945c847b4ea411e882925ce0a2c77c971500aa1e3c0b8856c8f1f35dca008ec8847b12fc11e928f068d08f633a83451df2113caff4039856600e2073c675238d00e6240944d22ee12d4353823d0e1e117c25f81772536061c0738038847b51348bb84b5275207d438780e70ada061c01ccd9109023d4c11e840700723bc2387c4cb1df919c68bb85230d4e0d7444d833d056619c47f5930b00ce07c42c493231ee519c68bb889b20be085cac3947b06ba0cec1af944d0d4e18fcb8a878f25ee032c0f885890cf24bac2b684bf030e3a9a31fc4e7097e132c7af91e289cf20a4a3b444385ea0b2c891441d9ece3be21e9c3d3097e1a9c00686950d321b4c367827b083a15b42928ef92e2a0374afe92c31a3e19e221fd3a92396363a20ec56d0d9e1b4c34c8695001a1074a2595fd0d4e09ec2928d1f24391076367820d0d4e003434a86990da609ec8bb85250a1a267427384bf099610fc20e82f5091a0fba20ec6cf0ada26743538e27083a34ec99695fd08865824ac3443f8d2a08348bb86990a46003435380b305f60bd482f8675087e561c1f844e78d4e003434a86990da61b3c13d899d09020834291882908be4b9c26092eb056610fa221d5fd2c123a144e6443f8d2a120410691770a4a1a6425a800d0d4e3d4c05982fb07de487482f82131cfd02ce94d80b3083b30d44d943efa47a0bea106c5250d2a0034353849507de546ca2580ad2a960084106841d111206dc42f80371df235bc94c441d8d9e4d349d681b4841b1a5400683ef015a0094a3995f70042008c05780672a96512ca8d84950a4a1a6420e8139036e217c01b820d042e351a20ec00d07de02b4010944b2a361b3c29293ef2699105619c835c87df003434a83ef099a105424a8ef907de133c26686950d4e34b497085a51fc2) (ReplayFast.packedGroup 6 0x412a0bec2a102fa18c43198a4c82fb00dc33840258a3e1b543538d0d00c25aa4012817c89cf1bfc33884e7090e34ec56544e7954a139c556426f8d9e09bc42f44e7954229d42738aaa8dff18b43188aaa8ce3341455a8d05155a2b0c3838aca83d707ac29f8061088634349348fd322ce0acc13a86d50d321a5498f86a70ad20f6c3a38d970ce2022406d80c5267a01cc043821309f20112338c06124d21b54353874703d63f4c1598695263e0f6c2b486990a7e343437f8d072d2613cc67e8f090ce23c8237fc6d50d4e09d412a853f08861b341c3835b05ee0b2cb21904b13ca1bfa2eaccad0baa121c63e46ff9d0e3ed470c8dc51ea23fbc7ef8e5d007e0334201814705aa1bfa0f5cd0d00c21b5434a82b304e614e497f960303d5351e1bb8cb69a8710acacc4d3b957a24945594d138c16428499b4d0d80c210649e14d058c1652a499b4cf38c5e18b456947cd8322378a030c7cd00c132b624585d48bff0b3416483588bdf17bc2ff8460992737341498e62976b200c09580ed1c411c1e2a28d5c832f065c38347cd8d761f325d7c2a706ed11d63a08474955f2abc4fd855f14392abe2a4855313f11d063a08a2b0ac228723a0c5490aaa288a1fdc7412c1e0fec557488b86ea222a001c0d500050a0e90082828e4705bc3914b318d42579253ec2d316612986307907c886718342194a33810e3e124a7c60b2d15224e01f88928b9f050499341e98b9e07a2490c6332b1123ee1a08df8916b152487247558cfe439a31fc36b0ea918063548f328bab32d42428c96897744f41b884ef2ac511d64b2896f0a8e259a1feced708ea3772030c6990a3a018429083fd0daa1a9c69692f487fb1a949fb8940875325844b289670a8a18fa1b8ccfd02ed0ac6b0783fb1959018634a806104cd082e1b5836514e505f636a828b02fa0ce419d90690da107ae22f835d06b650ac912842b2a9107163058920821f0dc468940618a3e4c2c03040c3a8b21752030c51d0d2a147c061820b00c207142c186752e320bdc24d8067021e48b20e2c0610416030c0e2806101863554145820b0d2a1b5413781eb02ee05d48f18339010e13c43fa88b483d74c740bb41c586a605da030c51d038a5c640308494838b412c105849505a6030c28e850d09ba071436a81eb04de27344b1896512da128c3058cf3097509be35382b083d7341430041c58186148428e869509021a9435c86d30ae20ea413791551efe11940e281eb212109be137885f07f90ea635282b18a425a92105c4950562328c28e80c307520a2c93f851d07520ac434a87f504160d6caea8cfd09e613bc27888b5917622d2105c6b90a3a0ea415886950a3e030c24d92f700aa05dca7e8cfd06aa36040f7820b08c90ac665180c305620d6c24a8d050a3a1b541d484312096148426e860120962644b52885f054e253a300c54109ee1b3c4b8863e8563341482584950da6328c061851d07520ac21fec96512ce25bc2a38a92856312042b88b45152609be5a285210a1a0d8413796a510bd09be4b392ad12dd03d60de953101ee00b2061c69904de098c28e80c30d2a0ac41fe930d01e90ac635283fd01861a5415843fd892a147406183fd075203d60aa928d023e03d430044bb8d6619f425d444d8bde17fc23243fd8a3a1a944a083a9ae320182061c51d018508f611a81ce838b55249da84af0a15030e11e83fd07521a54061904b1a0a07145d792ff0da10ea611e80c307fa061c26e81ad07521b5434a86cd056e0d6c169904b1a0a505c72e844d1d210ea6061823d07fa0ea242bc35507150ea68258d050da62d1434a8a7c847b030c0d98d051769030e1fe904b030e341c061823d036e28cc27981330da61a946c38d0d0cf108f606186b907fa341c2b486951926412c2a085210a3e13dc27786a51a7608f422f846320d20ea419a954925b60b941ac8a6111f62154437885d10ae216cb7b95e89a771a9424d80551b6e343619a838a81870ff4683904b030e1b5434a86a70ad257f436682b7146613cc27c813306b60d74afb8d8704aa40fcb11908f0185341e0da84f703751ea66f68e391ce636bc80f88028b6b16d43d443fd87fa1a546828d068ca71a941aa86529a0f069c7b94d0581ba5c521fec3fd0a3a0852207c40f07d9194e329817a87fb09bc28e83fc99fb1aa491c4cf3889a39ca63cc339071530d6354833b1eda19e21fec4dd07fa515c24a84192616061c76e84311c7236bc6f687071ce53076313874508c9253e6dd8e831c0a3924a44894f10051c1e383880297d72b84573854728590ff634a849508621064985818709ba419c71c8daf1bda3bb476e8f2f028e00fc38388031ce6068c27c8f091e321f4414a83fd1f411c1e38b871b0df21c1cb0682a5120d2ebe5498b45968a2ebc501854713f12ebe2a2855114452d1651589fb0aba287245ace891c1239347dd8fb31f720ff445a4b43a7ee1a9414580811fd60d540bd460185e24a648f185ef0c025c922eac5d520712b7613c903d00ce07c2549cf371ddd29fe84b909d259d29f67988edf0c963c8a533c2a705562b72519c049036e20da168c2d11456401450d42d1a682401451941fd85f607f417a4283a2d2084416482f2839b51a416881cd050507a60f4931e94c34c7c0f48279281d283699a865093df18243078ae284f709ec57149cd9d46)) (q (ReplayFast.packedGroup 6 0x1566416882b27be252a275c4eb17ae306c3179445054e2e42275c4eb0bb615647f18c431681156631787730ab21294895882f105a1d3c3d687990eba202ca8282ab215230542e09265234a0ed42f3923122a630aa405cb1724ea2bda2edc4eb0c5e1a24763880b1fc62bac360882f0f5a4b242e085db1759202e27587730c5e1a2457094451e622bdc5ab912b0c1e09041b9882f14fe1d3c2e0915322ee30aa3b9c62f158a541460192970ab33bbc59044eb8c5e1a2436a803b06aa09343b984eb0ab21294b2291a502b610941a682bd2c32202c3428bc8901718bca7a477380761b541aa862f270a3cc48d2842318062f04a788b748eaf170445745d78f961f243f890fb19ce45dc8e685c12c7913ae3178f30865b0c4c16d403b865a31a401d8c4b18a6128434488ff120218bc6ae8c590d8242cc417882d106646943ac87ad0f6e1b9c2f385d7084a2d9c93882a72bde57d414e94a3073a101c10d80d109d6124a1bbd51f259a49d2196c03b065a3b1c36a8377165a0aac9e08c2e86ef333466d929d0eae0d5c617869106ed1d5e6668cdb253a2fa4342875717410cb619683691da50cb6344836906591d5e16086a329ee511c42083110ee618243ab8ce926ca33b21bbcc2f06c60b143518ba1071619c41538ff71ac61dcc1bb8311101633b4340936519d12106a7b95d32df9163e3068840807700ec6ae858e8bb7553487b458f98d2310c5b3403b8daa1a8c7638f5319b630bc162869106c63d6c72f8ce32b5212943ba87730eee00ec3d690bb192e4e14299934f06ae33a4596857b0bb6202c47b858f0bba42a27adcf53185e0d8c5f483131cbe4bea7a9ce0527ae0cb2769ce051836334c84b900d002d0cb631790951056402c769832d02ca5922196d2b92cbe0cb27a8cb7d225a302a407c67d101d2f9633f867b17c933be67781d919693d2e670855719653d0e5fa836b16cd3b1e0068ec69e7f482c00b4ed3865e3b4a79bc6850ccd3cd615e86709b775a7c1598dba900f1a44162880a87df1aa41f7426f86fa09bc4034f33a0961aec4ce4f31972e2f74a788c229e3b0d549454f1786c23c469998f0d90661b9cabf4f0586d24f9c8684ec78ad63b1a777d50518453b8685d8823266d3b4ead48b569d8f003476386d49d973a7499f8da49c570d6c1ae82c903c20bda6d0ce2b1b4205fc74c4ec986722a4a763cbb31d7b3cb4754c6bb1dfd38ce1688e329d4f578c4ce4251a14606ea0e7c251059a073a3abc57d10161d5c3438cda9d2319dc73c4e8d91720c4c97c4e89807e3e8201cc0cf0071393e14a829b1eb936f67548e4f02fe36f272fcce302ca31a23ced4630f3a1072719ca2b1886266a0c6ce9b031a39a20c5c18b1e1506667198e9d0332397a0c8cde103223a6a743ce671cca0e4c7354e83a4da38da73fc6732e4e02c273dc0b1076a3d7a105c20b14960d8c5244e799c3a0d3a73bd4b11bca0a026cac031005e3652738c6750ce648ba324c06f07d51276ba391a30c921272731c23303dd01b603694bc9cc354bcb9f8e5d84721a6a72cc583051539360c78ea2821f043c7214e49aa723c1a723c6bd0da939167e793229c6706340c98e6a81d303a47714dc99df215cc77f4129828a4cc409483071d8d254e17f895283bf092c6e492bf03be073a477c60b11dd38660a28e189c63038471894ce9c33052c7334deb9c323b6c6f58eeb1ce200e47654e31a3a6114a0c5cea5031639d2713c1cd0cf13886344868b1389119e305860f130d08f611e84669c333b6c0678dea9c13050c7384e058d121a2c60d4e0185560acc76e4ac596422c7c5628b0882f30da40bc4df9aa0a27226fbc4a51ff5374e4be89c32a0a26b2333c2c10ccd3716121862f0d5b0aac3564db78d46462a6d9c62f2c89369eb8b93149b2309647594d8f8c1618bc8d74d878c3246ba27cc32309f135fe7938f2d0ae63c826b7c24b005935ae0f096e0912749a48c947218e02224a03dc07b254203b43904d61aabe06ac8ec4d5d98a231a26acce591f5e0b547a54d3d8162486421b8d3c8bdf17bc99295929a973c246f6829b1d99350e052878e9a77325c04c8b2c9a1b38ec6d8817f1d4922ee45d8eec8acb151c2518564995b3a8c0c88dec98fb3b740698dae98d743b4a4c4b1186ea3c2a30bd0b70dc22aaa241c6170906206a555c6b316221ac2407c67f17a11d1e3458fdc8dff06f419c81b68ce30d94b4244f9864201c227bcff9101d13ce189912e89772ca41b484ba89df0dbc2f044bb9056437a1edc10d257509be8069112845307442d04025804a4fdc012851d1a1a08a405883b50bf617b4635406186e60d944f140258a3a00941378d0d07b601841ab83550975139e2ea836900b912ee78b8f2080c30acc0304443968a3fb21edcd0d00c2009434a851f0c463f4c159931f04e607aa1d4cf4f0c8509be35d802483d7350c23140258a3a00920bec42d018901166518f9906b5009603081eb0a1a14e436a86950d4e14843a380250a8213bc27b84f50d9641a41b895f7057a011480184ba808b14e415083a909ce412c30396ee804b1b5435385210e8e1a5434c853900c207ac686850d004a110c0be8fd30566400c6c88e87263e558c1ed84f309f20dc402240258daa1a9c29087470a7201840f58d0d0dfe0094368900304de19c41d446ffaea64bfa338d1f52ea6) (q (ReplayFast.packedGroup 6 0x302446f88e1055d1ede1b1831325f51dce456850f0fad1cee39d87b88ed3121c2458c728e533fb435d8fcc8e0b121c81446b58a8a1a363058647890e206a1bec37d18d65a1231fc5c1129d175e24385cd892a14ec7f645b1ae8e1a6a1e7c5cd079d163e3138e45050d078e12581e32469144682583391e1113b61b9836f16a912ce2599169075e16f223fc63b02ca10942ae847e883f4d9c3288093083e5a42275d6972bdd03ee07d83b089d30dcc5a5447fadee5b4c782446d8eea19c2231c04f002d07b61b487ad0eb2091415395ef2cde11b4a5141d983da5c4201dc03b0da601f450e89fb1426076451443cb86ca42ba182d02109b50b6e66f8c23104e2e5a16bc7ff2be901f601d86d300f90a5e867959e84bb3d44620421b8c3e1dca03ec6b505ae061c12e82db19b2250c6708ccb25520f2c6598ceb0c6244dc212868d07be1f2c3e484e908fe1eac3f887b70a2211e446885b10b5a13b4323821b298e2cc4382807d052e02da16dc6b505ae097401d8539070e3b1c3058463058e476418284eb266e23dc4928821181632c458787592b760b6a275c60b070e150415b85f915c20acc16d933711ee0d3c7c5881902b60dac8699584860b1a746698cbf1952337c6118b21094219f492786310afa1a349ad882110321ccc2e087f10d3616c418883052195118e305880f0d5e207c40c875d21a62104231860b11ee49d460d884d1815118e65f92751845097601d8539070e161432093110a8209746708ccb196618c489b87cb0f921eb42c7875d192a202c16391d923c62cac30782ab215219442e084812bee4e041d79437096605bc1a7425d80760e1c98885410b0a14e430584eb058e47648f1933711ee208440c867d0e9e434c2eb92431fe644dc7ff815b18ee2c3c2f3841f0bba0d3c155945504ba17cc240809308c5175e01d83870c824cdc41087ad0cfa4c442a085850a721a9c7638ca9164218c42c790a928aa323c2e084810d3657dca699381075e394ca1b84b302de1072275c80f0d5e1da447b881f10321d748699275184644dc60542d78d6a00ec1c382d719c230b465986a1084a13ac67585d717ce4764595860f0c7e2e7a2ebccb319b20f7c3488ce10d4212941e582bf20ee1f2c2eb87ab10723252275c03b185a251c1c385850c8213ac16391d923c62cac73c815b0fda1f2c3948b9e89d700ec3208cd9185a1a4467086a1094a32cc1e58be7057e41dc3e585d70b1e325216bc6b51d8e0b5c01d838709d64764163860b0c8256fc98890410a82127c73c815b05b64cdc410881921a614ac6118b210e530dacac544eb9d8e1ca416bc2d70c1613ac16d45db862648fa275c2a70c164cdc6828821104a1eb437395f50b8213ac34d8311072e0dac2ed472980763b1c30582db0e5217042e4849717ca1da2394c69b2bee561cba3822d298513ae2e08ca919be12142e184ea8d6b1ad46338ce102ca30b400b877721761fb2077c0ef12411ad676386b50c161acc41088250f5a1b9c5b38f430e51040608c81008d6b182c35a836505b51ad630586b5058a429c5ab46b58d662064869902b0d6a201432d93fe91ef32e465f8f9b193521065eb95c317a1205618987548fdb0f2c42046b5900a05943f686b51722179c47b4805972e44b461147ed848a44b435a816518451da65eb8bdd109a2f223abc62704fa11823a8c60b0cfe21322edcc1b1f36302a275ccdd22ee323a1e5cf4b19b10b6e5c88b971f362df216bc6330c5a2e7201dce33007613ac1e582db06a62e8415382d72abe0cb61598ed485af13ac01d82db07960d4c5d082d7270a18cc1538cdb253a333467189491d8e056c0b781712ca607441968b2d05663e0430d87490ea2434c402852b2152138c2e08e7d1e9a068c9d492ae865b07445d08ce32e7a25247c381e103ce33a40168209185e182434087ed19da2ecc8f1852b075e1f2c2de91110ead0b6e275803b05ae0f2c2ed8cdb065a338c5968be905561da4666810d056630bc34882bf06260b6c67f93eb1a991da659682ab17d230bc34882bf06262e84120836b24ee18cc3b48ce903fe45dc2e48cec865b2fa41aa824d270a0d346718ccd251230bc15e810d1a021a4419645db89d600ec66d82d70796176c59682ab17d220546669411021a0accb0a481589d600ec66d82d70796176c59682ab270a14cc19c8ba105663e2c1b58c2e8bb7338c5f48355270a3334a088c2f021a340434882bf06590f2e2758cdb19de338a16bc6d5007613ac7638cdb05ae2cb41558d3b192e338c21186a107961aec6dd43cb965a0aac5d082b31aa2241216bcce3094a5cf44a483550c4a1af461785370d220b5c5f482c72abe20540b881e10bb50b5e6178ce3192e183418982d725160d845d082a7072e1e043d685d52bdd0b5e1268c2f057e1a8464b894902b605bc0b895512aae07443e4875d21f60b5c67481032e0e355c01683cb09ad22be33f918e90833364670955d1965202e5f38c2d24ea332a3b9c3d12a4113ae01d86d509d60d4c3b982b315c23b523b9c03b0daa13ac1a9862f27ee18948ec8f872abe510c1b0815b02de05c47029097105e20ac88890b70ee64e14b2981d103c245a4405893d172e337465f802d0c1223a44578cdf0b8216f41d791e28ee7557c0ad824d0a6e50bc0f0877310175914a728ca08ee724f42edcd5723c5) (ReplayFast.packedGroup 6 0x450c2208f1528fe06fc12a845d017906f60d28001030e3bec77e8e691c5a14e425a85cf0e161c5444b936f1ded05e60b086d30d9e1b2ca3e80631a3e058436986cb0d9e51f403186a7265e16042ef4151892a14ec5de8f2081e742dc370852b266e2f8201ecd8d1b8637046da8dbf01a20812000c1610da605e4000803d016e0e1c1ad8220816f0584369803b0d4e1b442f585f70bea120c0798150807b058400086d3007605e4353812906c21b341c3835b1a3e00f40de87291b8e3b5405b86271dfa564c2c78269133906f61ad8d1f231a518483792691dfa3bec76a84c71b9202dc33c844f039900f61ad8eff0d321a5c4498efd1df645dc76a8573016e3be4228915d007904a60b086a70da24c44a9885eb0bea0864145848302a2021c1bd94390f1e0b34094415184a206f40a8926900da392454985732711120e997961107d7019c8ea421982c21a9c0dd81b91ab64edc997932d1d9636849348393226104a62fa85f71ab652dc44c9143264903ce6ad8539113102de57292151032209481586e7204a120c9e382ab15dd00f6313803c80c70d6c1af95d92de219d4167937a8003058436786cb0da605e435383eb000214e477e8d2d06be426c215876902de0cec955400187d6058436786cb02f2018c68f91cb2752000408982b31a824dea000c1610d9e0fac8e58ef31a3e05e421886a7030e1a6434b8893265e464477d8f011daa39a471685df028a10241128041006206a46f08295019e1bac86e86df0e7e1c6c3808897016e3bdc00093811de9018e1f581610d9e1b2c369817906be086403180f324d2055434d93d1213622ec3b484c719f9018e10c83eb02c21b3c36980630b0619d43398d85228230d4aec406384320fac0b086d306be09340bc86270d9e1b2c01d86a7030e426c3b4833b0352069467e806325e6459cb77826d082a416c75b8eb50d3617042438129169e125c7b0412986260dac7338ee726023baa031c063089222ea031ce871b523894215862704aa12d421888650fea0a1445d91690882111425f8913271237ac1f9840500c6041409487150bc904a609488971e0508660b086cf0da608640a980f284330584449974707d61b4c1af824d02f2189c34b943f22ee1a6436786cb007610c435381871cfe426c99787690ee606a410c47739cfe112437bd55b09b50866ba383f1240209541428233064a07cc09f806d037e3cac05ec7f510ca086477887730bca1c5405e836b054e445c73245e58fea1bdc36f82ad1b3e58346ee40bd8e021cd405e8df11bce37342f28dda817b241c05e84871b551dce10c8ed71b4a378c89f82a720a63e823b4d47d1af257621f5c1610da60d6c1f582208e53371ca6b8231133a4c5cac9963503dd16060a9918c87d70584369835b1a3e1b3c35383eb231a49a40a9811287d70584369835b1a3e1b3c36583eb0226371c15994d704e238f44ce43eb82c21b4c1ad8e2d0212041468f86cb02f21a9c0c386990d2e5d1c77d91771e0210249978e690bbe00a4ac981a9250a0fac3138de128823bdc15993991b464cc482885808bbf26746ad95fc8baf12ec289c4811afe1aec77f85731df512ee79086bb1df105e60b086d3007605e428985410976322c3b48ca50c1a18c43f682a7172512ee01d81790a76125425d84871e41144e29d84950a2633543b48ca50a8a3fb2289d6d90bae12ee655826f18f507ee1ad8efc82f300ec90a88250dce208c37284bb0ed215e40bc81fa897700ec90a88230dca19fc29d8495097615042bc8487091631d45fe84a5057e1a4446c44bb8976144a0bcc17925f9144e7968eed06265b6a25dc6991afd07ee0fd8c070a8a3062241ca7d17e65a145aa4427854e55d20b0c1610da907ee6008c070906307a0b1c5470975058603e816102c62f6c5f191fb179905e6189836b0731058e0b090ff02c2058c5ca82a718420c4c1cf87830dca15e42438ca682c705840bc81fb0a86058a137c543091649ea0fdcb9b19221834245826e82f305840bc81fb0a8647ec2b585df170a4e1429982a706aa4dd20fdc16121fe07ea137cc292e1907ee0b08b9b054e05e43b98cc5270a0d54159856b1dbd058e2ea872882c309bc7f1816118862cf20b0c26f1fc605e43178c65105e20c43ac86e50fae36cc8d292970aee15e40b181610bce109c28985150922201446288c1166e0dcc153829d03f62e92402cc6510621b942bb850f10661b9c402836f18860e6c59d8ad706aa4e12402cc43166509be13788050a8e2e3c317880a90730aac30787ec901f122c3f6480b854e511460c480584de13cc6218b5284df319441886e50a9a310c2798579090e2d3a0bcc17904de2f6c62b8cd702ca2012137c1790c5e09bc5d88fe317aa2ca441586c684df05e44058c5104dd13de24385790faa1f4c85b84f6901718bc0bc82c11dd22e3c2a381651e0920163db8c2084df13cc5f8417984de05e45dd8be302ca4fec3e790ed2b5a2d220bccfe3100a05e46218b34900b3f8c3ebcc43167d1ca624a856b0e5109be13787d718c247ec62347ed9bd215e23ebcee9173647ec5c245dfa1fe1dcc66282afa3f63272137c54d09e609bc2a68c4318ca20ac85b8b652d322fb2137c54d09e61a24160836904de1b14a6d937910561df4805839b073249ac195831d0bbe179c344854d06d21b144178179030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367486e86fb0e36027c0968d9a876341bc713417f9b46364476a40ab81ba4d12041ceab1ca205fc6e04007800e011436a8083015503a671a8e6f1e1e200c78f80e90e2d0dee7d3837b090e2f345e38bc506de293a041c0450daa1aec04181ab000e1adc1d8844100da4bdc2258ef3064a3b8c1c98ed5273e4f14b8a869a8763011436a938503563bcc77c8fa706de0dec129c4871799020e00380450daa02ac0418007008a1b5435d86a5270a0814799845708a2094a1bdc37b17d1094e02280010daa1a9410281b10366061c129437b97922f445ee84a30e8d094e26e8e2d1cd23be477a811702822ed427a87171df603a638686f48107001c02286d50d761a940418205270a02ae5de84950975020e02280010daa1aec0748537010602aa074c0450daa1aec074845708a2094a14dc68b0931094e6ad800109ba061c0da85011df2045e74d8de11dea1c2477b40e9808a3ccc36a40078002011436a86b70d761a9408b8537040a03a40d981b103563ccc22b845104a64e5c13280450daa1a941028431030e0a6c0034265a6420acc838908704ca05440488239069a190c16783b0800f3b8c1898da91b26371c8b4800685374c8402286d50d321a5c4498e2d233e364c936810d05360934a84945f06990a6e44993992e16373c76a8eaf1dea3acc90c8f0084a7045c02286d50d4a081414d80e8840b4fac091928d27c656c2074c04500021b5435d82052396045c29b86b704a606a40d2817101d2115c224837a830b04340c288cc876730541b78ccc86f74ea436a837b0566421c9fb90550fba08e432183b19e9e16f21bdc6d507624ea41d993f72bf2542405390550cee45a41bd864321f21a542de43b3aa4207d46e343b18d2e224c2cf83eb207257e4a2f950881d3472c9d480e91de50dee34d81592092141a074c37b01d20acc979824d29fe07a415c8055005a35dc92343a1a7ee018a1bdc1870d321a5c4498f011daa08947168de11b463bec9368295120e10243904253808a000436a86bb23964ea41a583490c06094c33b8f3328fa115c6ad802d07c60eca134c36909d1081608b80450daa1aec0228e2d021a2fbc779413f80520fb420690750bde1e3473d41178002011436a86b70d761a942a0818709524e1428e88a3040a06cc0d881ab0a0e045c14d8e15059e4e5c8c8811d0d36019409f92690b6a0944aaa806304d245642798ae6853701141c54269892a364c00342518b66190a003cde11cd23b0c0038ed4822f0004022851d095208140d8850703561b5435d9385286a3ccc20b8d372122535c24a8116840b000402286d50d764e14451851d095212d426e8187040a383c9d491cb01064edc2689191023a141c34d8065027e521412881710e463d3c1d093cf0b1612547428efb1df2101428b87b90f761c5439f812d07863a2a128d70f0695020e8e59385286a020c11dc51d095236640b8860081073c740418f32840b0004022851d0daa12a435280ab276e141c102869b26365b3c33c8065250a4c0ca0342058d2e4644102858520dd02ae00084a90d4a449428e86bb270a1adca1a8e7f22864a1498180ab0d36105c9d59257270602b479940ab8d6e5d1c79990f3015608ec8ea42218a8a4382101c4a92cda140a0fdcde11de60a6c76140458da60112097d3b7279a1412090c12302424a3409741bd87263bb2022c0010ad21a9c02281bd02b6080c024813103460684a6c86d10bf217d411081fb02e20944012835f067609a4b548279117648042cb867884d30d7c2fc85eb1bda09a41bd92f311750dee79692ff1afe3c84b1684731952326cb5a8c7684d3224c9f0832484a33bf4110c0450a710866208943c840b449434d974707d9080e02281bd000214e410195d51df9080e2b494d92c2201a477e8025229106f600085690a7206f49db8efd20960d6c6ad8387037506f6000856903720e1c0fd4045800215a42548bb90a3a224409993b709aa39fc07994350c825364b0181a3008a3d044ce8457082d05869d4931682532ee49db80f3a86a41d444840b788221a6a031c24d0c4a521c904860480030584369807d00020584079835b070e02dc03186d10c56080c5de81290b9903ce39c80b782c203cc1ad8387016d04a697e82a71a0902de031807d025202da079c0f31dfa14e403e80631dfe347c0b086a7001a3bec2b98ef9089e04a41c395fa81e7018c0b0807d1dfe347c3538efd0a7204a41c386cd001a3bec2b98ef90882113c2288605133a131c83793070cf102f6268846080c705842a0807d00021b4c1018063177a182c40d4063800201f40b086d3017a1b3c3658541037a0d6c03181a501e6348c68e8f6d1a120bfc45f40f386b6056c1018cfd093e03cc3ea87fd0aee15e4286869b0b82121c9df8b3880c751f4031420397b22f848fd8bca837b02f40b086cf00fa044c00086cb0d4e3bcc77e8d1f1dc605440de81a51cd20bfc5d48bab23f62e9a0dec1610d4e26740bcd2692319054606f8203264502f60b080010da60544ba3869902c21b4c3658179209a06f41ad835f02de02f429c8d2d19fa0ec484d40bd82c25d1c0bc807d0d961b3c3698699209a06f41ad833d0d2e0d7c313943f07e20cec0d281a902b60c4400085410d4e061c73f8cfd2136127c3b980f30efe1f541cf857905420a141198325027e505c84d86270862) (ReplayFast.packedGroup 6 0x4b4483640398cea22ec133887f1ab600e4a4d95fc807305dc26c820b1abe342c6a28d53007233e2133c0b1076a17ec2f683d284cb34740a18d0880bf1c6c02f4251a9964bd211ec20b1d9502f629d85390c4e02f20f4c1e905fe3e4a0f4c1e91cd508ee53d836b14a908de19b8e6483133a646ef81891ccd086633b845509ad07de2278441008507be77994271cd107ae77281e986063b120efce191c123baa0edc53b1a8614e20dec0250019069e82b83ec830b20a437b417d8042464426b41799be60d3a0acc43f02e200b2097d71120e904b6b9a834682431a2c96a4117884a0062074c3d109ad038e27d821881bf037c07140c3818604ba071c1512aa90386223956881b3038489c40c5a76e2ee409040c389520482053cbb90a71023e254850680d3372477d40458ae636b2021c6a92c09001e135827f0c09000600380010086011477e8025276e27fc0368ca32319011600380011dfa00940218007008a412c070930b268a16c2022c0071dfa000402286d50d4a010c0128069276e50444ff84a919fa4a12034c001008a009436a86b90d4a010c003806906b2029c9fb808d011e0204a5a9317092a237423280e3050a0efc1f5869a80d3000401283552a7e39842888edd037a5d1c1f5849a8087010c0038efc808701a4003804500021b54352802500e2010c79982051ce205e2021c001008a009436a86a5000e010c10284a9114639c406c922e8087011463c800100d2010c0228007115600940388f211e1208dc34b86d50d725d1c1f59371057642441aa81eb09cd010e0228c79000201a40128071000e3c8478480c3034a06a40038043000213740c384870f51010e00084dd030e010c7768f271ce65da417f873a8187001c0228001004a3c244558f2102b635fc1d98e39021a0dea038c2730f863974b4e4069800e3bf4000802500d2001c00080c50952134c1da80b100e24644651906e80e3031400380010952134c1da80b100d24edc28390751146030c022869b26ca105c2e58fc920de19e497180710daa17fc35c952481b330d48e340c580d2328c10240698002009406180071dba3c84034869727e101a682580691afe06ac45d4069a09601a40d388ba8187001c77e8001004a001c022800119461b5435c80c5276e08142548e7109a6141c8c6840b074e41d4032815326ca1a6c1ea85b3088e030a062c007018a1a5c13340c5818a001c34d8edd1dda088c0218f21000213740c380d91afe22ec0d981b11c4a38e47938e730062534438a8bb481b3000403480472896036403f88bb036606b42828e130a12056433b841103bd01a600084dd00d103160038045018a1b5472386250c46546a062c081000e011436a80a706722d0c1f588ba80d3010c6c98eed1c723c8476e8f271bda088c018840500d1029e3298358814737b47668e731dda00e476e40a18ae63b6a04fd26d1d06051470f4069807e1efa021d2df008500f683a803d08c201a48ab40718e8a189c21a84c1220e1182031c211041e008c03380c4807b05f423040078002001c01e80630a6e12a45dc8891025e04cc0989435013e1aec03880ad015e552c011806707d607bc0ed409f807a14ea038c3a71a6e50740f497070fd602840164063800200f400380450daa14dc35284a9177214740978133286a39fc799823b2509010e77581471c6d00f60008007008a1b54352803d0892115c05180810d76356c021806327ee029c84d8643013e0d0433c80e90d2a13c42de804b0fba01c2074c0450daa1a9403193f70002001c051803d0102356c02186bb08ae112484d8643013e0d0433c849f03460d84a5d8093270a04840ad84dd030e04b408b837b01d1045e08b86d480e3148428f8070825b14242d9869a822f0c4434c85d709320afc0c28ccd197e5afc64d40f5a2ce49a46ec409f82de54c49d480f51bf63d3c83c4063808a028c003803d0102000436a86a50d6e356c021816f08ae52ec35d93850242056c7f5806707d6579c03183432646190c04f81f71b8e0dec77c409f8b92167a031c16f0102579c02a8d5b08ae4ea470780f51bf60d1483c83a92645010e0149317071603d201ec045000e000436a86bb270a048405186a50d6e3bfc0ad843109ba09449fb828b04ca05c4031824d1126459c9799269274212ec118916906f64cf415c943300aa3654771831d06260c6c01e80430056078c1eb9325022e1a542dd4043879253fa01ec6bb0086365425d824d27ee095421881870c86426c9bd84451af2455c0df93a903c608f401e886b03463c0498c809f0e2a01d40968dd084cb0a2c98b9593250a05ec1c585f90c865b94a7f84ff238509461598beb1da9045e2eb83e281470114b9d83f10146000400393850242267422884bb08ae356c0db92dd000213740c381168147000400383f1270a04844ce84510976115c3528431008a137424984972642356c0db81bb009204cc0988e150cea41ac19f82652646364c32182510b6e0f9c7a7869b014a028ca338e63042638fc1f1449780020fc40039385024226740228496893330546178c0b1846157425b44979ab6598a249c001000e4e14090899d08a2175a1f8c0450da90f8e02183f107c6120e71681491df50fc620283ff1f89010e021803f1be90f8e3df84931fa211cc70543c39f26399a04fcda91b2a12ec7718407044e)) (q (ReplayFast.packedGroup 6 0x38c22aec00325310dc600183708a7f000c67e452780061e7a290c00326590e8e00183a284fb000c13e4501800647ca27fc0032b2513ee00192e089eb000c71e44f180065182274c0031e79139e0018c3c89b3000c9bd44c38006475a260c0031c8112ee001903e896f000c26143e180060f8224cc0031281125e00196e08927000cb52447d800652d2060c003018111ce00194ca8113000c04444538006478a224c00328b1111e001918c8517000c145443f8006519220ec00325e91066001938e8817000c99543ff80064c8a1fbc00320850fc6001845287cf000c47d43e38006450a1ebc00320dd0f56001909a87a7000c83443c9800641521dfc0030c090df6001867886f7057cb60434fa182271a1a2d579266d05e61638178866f3ff4627431f8842002c242879b0f4a11f218ec37326ad080e988820282ab0554779431b82be55ec62f428d88125d5a0acd3a902b10a160b282968187030c8a3427782be45d4b60426782be4d42132c15f26ed098e0018153234e19e2115c0030d52478c8c64213a58e542a0edd56d1e5105560aa8efe8333425c9cd93d483175ba460b417d8332062a0abc00329a505560cd8de0823304640aa81930336375a0aac1191d4a063c6f741199e161f3474e40f184ee552a070c0030519035e31e837c817b155458840218c660082042c08501c102c684c94fb0fed01fe01f8f5480e71a8440440718c1a400201cc68122f900d6365807280430d9483d40038006347a008cc9f0575000e6968003004a0034b9d40039a5a347c078869b007202c42c18585000624643b683d50426369c0aa84312ede12d421b878d1a4d000e07886bb068a1a6c2fd80032a7601c405e400381e21aec1a2869b0f7a00e400880b1076a17ec2f6807f0042118429f84b519e2000c694402181e20d1435d811906be0b4c34d87bd00fe035c0108039016200d4a258157283233d401f90dd0ed6347468d831f0726348cb8e915f27d9055e08c801113060aac68d4119868a03c434d87bd01ae008401c825502320b4c68b892f2e3a346208cc02101ae0d14078869b0f7a01fc2c28587276e34ac68480412ede12d418d84dd09ca520469340f1823203c43368e712e72359a08cc0f102ae347cbad815305da1aec8c9811882af34b4078941b002202c41da85830d2e502451294191a3e1aec1e441559a36034c67841378ada0e1c2b541198bfa17b49ee976481e334b434b8e7f00225dbc07840d79a52035c68d40f19aca35a44698d0280ff0c74b94821d1a7100e619b8d2a804302c41ff84011af5004e1b789c28023347c009802102aa01fc20c80250a4e00e408c8139016216142c38013004a5ab4010815500fe106429384cd01e235d41fb803905e20bb41da85fb0bda119425a80350022500c13286951ae2362437681370dd61cfc44a413781620ed469f40f18026098c03f40219a3e34b401080f11a6244d42c2858700260094b5685f50cea1a6434a813700020bdcb9e86d1034645a41154137a3ea1b442b140f18d76008489a8013289a00442c28587004a5ab405886750a7614e421884b50d321a5413280f100020bdcbaa8f631fad03c6006856e804316142c38013004a5ab403f858925065d7400d802127ee076a03fc07f002634b49fb976080ff004c03f834f01e2000400986750b06162409b80810d320bd456e82f6826f03c400980010cea160c2c48d1f0d320bdc13c8add289607c4010806b193e04e441495fd2e7503c6009807f002603c4698800d0ac503c6009856d00ff009468f4039a79a34b2009c01306f634b468f86bb0a7639ec01c82670d3500e62fe85ed02a6506c1768284802700e41bd86730cda004c9e9941500b601348c382ff1a1e39c449c93db2831004e01c837b00261a6c03f83d51a5901fe339941900fe03c403e407f8ce601fc09b80f1ad9e140a03fd4190ce616142c385052902343c960885f1571004e696975b0d2e03c41bd941b007202c41da86730b0650640ab807d0a0a004c03f8d29281233d46988473195d055e2fe8675077d03c6696867300720dec05883b50b0e45b4b9c82ed0a0a05f4000928328323fa4960864910be343c55c403986f619d401c83d302ae1a6c0788d2d27ee14ec73d891927a208d4179904e81e3055c34d80f104cf106cb8d849a81e3055c34d837b00720f4c07880b1076a17ec33685ed08c25d9c73893d1023d055e1bd80392e9602c433685850b12506cab0904d28b612d473893b119ee1a5c69a8d2b04ce10041eb81a5002227fc18d970500fa055c28a8d3d086214ec369856a87af02c420080f1244e082c00886cf07ad099e1bd803907a619b4ab082671ce10f5e913856f09ba0c6e05880350636498a1e9c0f1281a5d249408d61293500e61e980391a5a347c35d869b06f617f433a85ed07ae1db49e886d50d9e1e721ebc039069f34b4133cd1f0d76099a01ccd2d27ee347c1e9869b07aa0d3c01c43d588a25bfa1a7c3d30d360dec2fe8589000214e408c86d50d9e4f9420e96cf03b500e61e9869b06f617f433a86d50d9e01c41a7971d244e00e21e9c3d31a590a161af919305090f4e9fb837b1a3e0f260a9867505da518c367973a877f0d3455d8d14876715342a8891c86f734b41a2ce7f2ede347a19bc14b1a390c76b948d4e8637051468442ff803a015c08f420b82ee) (ReplayFast.packedGroup 6 0x259a174c59d05d2161c23991608e0f101498c470385ce0df237bc0010b6d1bd627185730e3d13b62768c288cd3089c38946618516566a1fdc8a11ba90ac615883fa854b090415289208667059493090f10cc219a485d94eb0bce177419946dd9ed23854310c3610c411b2630c89248cf3572489e438395622f3c1c18c128ceb15840ce46738de205940b3896a8ce334348fa8efe8c73009434d45f588fa05d22d7c63903fe16ba181ce931f6e0c0c7b84151881643f2078c06d0be9037e06f815101e1197e30c91892956096a32cc04922a114c625484ba894f0e1c0008f6900f90e161c08ccd0da60ca65c483291896332c2538b17070a47645e88531156655e490a4531894e2c5c1948c4b070a476433944a784aa0acc5c482a30702333429885410c9a4114253464d8ad200ea298c381199a332c5c4824125220e149888c9b199232fcad086b2894f2e248818ab2870b332c5c48381199a0ca46258387068a2aca1c0c38515660e04339447f8546197cad543818652312c16394e1070a2acc5c4863d125a00ec2538ccb182a0d4c34583810d9232fc41590b71c2a056c229849f08fe14c2253c38515660ca46258c150d1628240008b89094e2c5c7c38cc70cf64a1a253cb89182a1a2cb844385870a2822236c8a7255e2c8a1c2ccbf0ac2057c5c483852dda1df49aa432b893e114a194c329199a3054a8f882b2016282400b8cbe86533054162832b17a2129c3698ccb08da44ec66392250651129e2e08b89182a4a44afa8fc70ff911fe2128c9a88db2064815867117110cae2368c9b06562aca236c2d30ce50cae1958777217632fc0b396c086575be45044329962e090c948970129d10b6e12290b50cb21974464846c816319d42a080b105b60da4317864d144a18bc1b4864d266620ac80590b708fe0ca432d865d065614a2194c6090af618bc25389fb06d24ccc41786a3084a17a41b49333105642dc50484a30a621bb419444a78d4a18242bd8369266620ac805882f08320af4195966f094d11fe1b4933310561b8433c86b108fe32ca33cc65b0cba19ecb3a925485b719d41b48541266620bc0588cdd0af632a430481ed172d02c60588369266620bc41986e705b6000450e42db8fe20da4abf8b2103b248942e082da816318bc33c836901621936868882b216e402c14240b1816218bc4fd842506d24ccc417882b216e1934b0d8a088c9b1a94254851d0832193426a82e7293d02c63178a2913f6361c058860b124a260c4f69013141119e6000867913661b743178fe7266620bc415900b165e179c37b86f514111bde352851d0c9a4bb445591ad0b560f5c8c883d1082e1a6a326c53313da395432646f589463cdc376c68b13911b761b49333105622cc51446798c5e19e45e48aeb084a0da4121860f257919e61b493331056402cadc898288f7183c155874f0f5a11ea33ac5690a8230bc65a8ce3084a338c1938a2b1cbe3cfa339c001141111fe23f8a288657179c19545758aea1f643ea87ad216e4054af745fba0b217ea310c15b149d0e0e33f86b107062094373902483030604646867916e5060664489e9030200043108b050cea19cc61c86a9058e557c0ad8c871ff6127c1be46738ce6322233ac36106d219d2310cc890c421b7486f8c868dbb20cc373957f0c430dbc60045139e1a492a156c3750e32494a0c0ca9706ea3224925882b0dc24cdc6458c89152e15541ba924b10621b942bb850d11161afc2b78512828f0dd492588330dce20c4397882b0e4e402c4458487091e15540ae96292bba18841cc819f03020ab40a38e888cf31b4c64586ab0a7619e436e86ed068a2a5a376c3871e111b7661c8b73048a300481886d9a0561df4213467986d6300233ad1d9187119ce600868b13d2321c2a381650ee2005a336c1e10bd916de4cc84a7894e264a2d5c4a90a3a22ac1be850705ce4eda253c0bf1346266c2a384f684d30d9c74e4115890e1c1a05fc0bf0da616da05fc269017e264c4cd8569090e53644cf898d131e1d2c1b189990a8a3f5497b820f1ed61b4c4d087c704421ff42d5894e817f26644cd80bf0a8a264a05fc99904d20d842b48187131e2634162899b0e96210c41f86d313421f1c30587650d62596490288190bce091c124816921a63ffc2948995093e1984253889117721b7436c83dd097604940d687110e0608841868115017e262c70682e71b9509a64c793cb13220e244cc817704d23a72329c60b12a11926245848718e918861cd877f0efa402c7fc92a48c0b0b8c263837c8c0319dc26382f4849f4c3c12745fba2d2456a23dc8c703a247fa238c66f09a909a60b2816712ad093e13485fa81a3093c6b7405380a611ea05cc0d108e202e2133d58d13c6099c63045ff863a278c1b189d08bfb0a2c0ba45fb96ba0d8c5b645c98b9218848dc45f5a03a1034a529065229117be1598ede8bdb37ec22945e5854e4e9a2e6c15f2ab21f3c3958ff50b99177e0ad92928b9f299451e950514ed1736a6a8aec8b6f26844cb898f0e962634ad289988b6b0a9c5c145b18952140a0fbc15f02ca2a3a001c00303ed036600180d884a3000c12840438006010a1d8c00307610546001815081bf000c06f40078006001a2cbc003265d0fbe00183ee8b1f000c3ab4589800639122c3c0031bc9161600187788b07000c6b545818006))) (q (q (ReplayFast.packedGroup 6 0x486090893f23de238a090c201070a252409088e68403007c3938333058a204c49b4115803a006c023804902f604542b481b6822b007400d801f02f656fc35f88a305fe1cfc39480931106220443c887d0c5a059425181150a82167c83b8487084a080477c8e231d5a21c4086853906ae1ae208ac6590e16143408a474b8ad2520a3a3c4c708a51cfe02a805b09351ca6394818721c6061c0238049071e25c2394c01b003a061c0ba804700921ca436789708e53061c02380490e510f861f082f48e77228c8c382ff0cee0bd239cc04d00923c6c73a8f29113e442a1d9c01f07661cae03e80928e4f007c46b88f30666238a391c35506991c863178a0c8e17011c02481b710be21ea361c68923c11b06309870a8b3f15a443d439d890e24f2179c6c30ff64b220c4c89d1fc9007e00f884f0d821cac433805700aa013402c805b0da621bca8f862f105a1d9c0c4884905e645048e1886322362112179c05500b20e2c15c90aa83130624179872b10ce015c00e81fd023e4e14451885310b64a5c42c42f3803e213c395886700ae01340258059064a1b4c4378697244a16f443088630b86488c422401f909e1c8c437868b107a062436083612a3e0aac3079505106629fc42586e70b821674054839d0e56219c02b801d003e01640fe82f3023e07c4a4f861d09a2167a0c4c1890e422144360872b10ce015c02a805900b6213c393883d06ae2124189838b2b7e218c46d85b68e4f213c0c4872110a244843ba90ed0eb220cc39395bf10c656ec2db4727909e547c43747218d821cac433805700aa016402d838706aa0d4c437884f107a541442441898d82007400d903b106e1c8402a805b00ae016442480470092213c192831303111c86360872b10ce0d4c391838c8d831c9c41b8055009a016402d953128fa056c42d86c110de56fc2b4886309360ae442e885910aa1c7c39046c18a82215431d94e5217620c4360868b109d1c9e02380490e4e25c2395c72329f11ca6871885e8e4f061c8714723ab7e218c2db82a70e4621445d7884e8e47015402c82b9008e012439183870d9e20d2391c05510ba56fc431804d008e012402d83fd106e520c2b4885509362164390c48707be3e52387c6312cf51ae63698a7082e703f438781728d6f1adc35c8efc8e3f0a9c2db404f86c60b1400b8165009d1b6636c912c8e333cec1be45afa19a4cda141d22506ba0acc1418f5685af1a3c15388270b5e1fbc2ec82d68e2f529c3cb88d48e271a6c1cec311073913ae306848b09d6511a386c4870c6220e232fc60d0cbd1c2e251842323611c268ee91048cbf18cc153880e8b0f059c2a49033116a42ec4118810809f46cc32d804e883f18bc30782ab04861b0c86187fb083d0ebe25485048247291453886a50556048c56881d726fa2b4c2c38ed51d6241cc9cc929b26d616f41d7863928e61a6a2c3d08b1179048e091862b249a33ca091ca450556024c2c3865f02451bb61898a82824729c44b793851daa2adc7f8810d024638b232fca4514ba090423d87812a5255fa2c3ca4512de2a7c24591bf14b913ee91384f10a091036206930a88d320bc3d695ef0b6d0f9e1c68e4324f10a663698570824b1a9420c40b181620e143698a2b143a128c4e4874713f502c64fd86d3145616dc4e490c1105e1eb4058938521b627b2058c0b10da628aa058c3e713ba02c44c182430da628ac3179083139102c64ee81250d76510c369803b016226cc1608a1d14560da406288ab070a128c34286ed0bc504960928a1d01261b4c51584690d760dfc4ee8b23053111a6049874114560dd4999882b216e28742349385070a44dc4fd446981261d045158a1d08d22aec94a89c9136654144c1846b871e3c72234c09306ea27b42119333105642dc2964125943a024c0ad86d314561d041ba9333105642dc2348125205e27b2092d385024911a60bb83e786a60a661aa89b31bf2260a11dc3532a0e18948ec955f21c60f9a049c299157a29ec04989670da61b3c5659337103240ac00b8a8b08d229ac8ec942104764332234ca7b05321b4c56585db14a90c3628e800c853329ec566862f189a0dbc415900b05322a2c55d920685332954566862f14f60a9c234838f288a161a092d2430709024e0498a41053211ac1aa8abd14f6259c3698acd0c5e0dbc345951f105a1d743b395c714d649d41868385024a4e145dc8a9b252e2ae2235ca7b05321aa40498a411596182c3598821104a1eb43738a5504760a9c9df85db072e17045358311058e0d4417991f709f61a6a14cca8b08d62b3414c8abb23de29ea235ca8b14f6259c369846b103240ac00b8abc8127024c545824314f640c487688251066547c56686d308d74cdc56544698556095415986d5159a29541b99505071e29ac1a98f7c8127024c566860f055629ec34590f72a0a0dbc234831114d629fc1a984530b8247dc25b869a88d32b2c152c8e52a3d024e04986d31595024e4b3860f0556095434e8a550566090431982a5070a19f4937876f2b22197c95888210902024c04c81d10b821d6454d870926221b445538ac90bd64c94ad384690b424ed42358f968e1318cc1b086cd0fc24224b288a7a854b259c307933710421d3c3d6861b277e577c0e88a9b20222b1c2e18ac90c824c441b082a48b3b0da4abf45879482476453544738076) (ReplayFast.packedGroup 6 0x320c2b2c3550c4a5872253c4f9094e3212152cbff09f20a9464244f9870a2dc415386330da6320c3058c71090e10cc2a287ec89b3000416844a7aa3e2ffa179c62f05e5051e1c289e7028e2a5427c800083db0da42e081ed19021a1c31a85c3212e31fc41986e72afe2c0c91284a713cd07b626c8c7f0c1215ec0f68b7089f314dca2141ed97fe5bec41781ed18e113662e084d9190618748dc44d99b1e172458144a7977e0b040009641152910ce26c8cc508660a9c5c34433855a31241b4839b08661df21c1c36904861ab2156c4a7170e0ab4153832c855b281c15684d9198a2e1c1a9835119862c54b84868b18250ab626c8cc5170e0004558838319860d5458a82ad070913666098b8706d60a9c36985af1985130616083690cd65c7a253cc13094e13043698cc2847747641c3823a898313048ec8361211a2e1a260cbcf25de130450344a7998a304ca8f88330dce281c25384c1979e000418995eb1561129e6628b871f0e330434583852c3e20bc3d68609054e1c3c64c44339172304a217d53702e9107e76f80d31b610fee1d9841f12da0f044b783fb10323fe4863895a883f16dc20f8959078225bc1d9842f12ba035e16080d6885f0f044b785b70c7a107c4ac842f02b611ac219442f878225bc2db8093271a10bc4b18a4f12c910be1e0896f0b6e18f41d9938d21a220bc3d6841f12b210bc219c955054651144ad442f81260f044b785b70c7a0d549c2895f054e59e220fc093083e25541ab83c112de1a7c317842f12ba50c42db8245054e256c345951f058a20bc3ac87ad053a59e40ff895f12d64e140ec896312ca25a43408564885f0f0420f95c712a9107e0498255078225bc20f895f0c5e0aacb3c87fb1ff2547c4ad441f92aa107c1e0896f015218bcb27895a883f2554311842f0a66107a217c955085e10cc4b1809312ba0f044b789650fb6256a219c3c112de0d4c9c2809312c62594b6283c112de177c527442f8c1e195c32d83c112de18bc1558433083e10bc299896312ca11d434091c90fee25a43a487fb105642a485b85c10a5216842f3935c885f0aac32b83c112de10bc23a872088670aac1e0896f0c5e195c2f9862312be10cc4ae835320da0d849a5441f878225bc8f5895d083e10cc4af43fb87f649744af43fb8fc644ec4aa896907f6404c927896287f748544ac43c192c2024c1e089550da625b415586310797121c68243a388fa0e8a1e0c0930da625b41e083cb1f0e25a489d88210f5a18442db82a70e1e25821e5c6d312da25644ad83c38bb616da1e0c5b712ba1b4c853896c87672584049854512c905ce91380f28037006c0b9439d80361c62199c01b0db90c0e00d84a681a3006c06842ff803617b2175c01b0cd9056600d815882f3006c0bc42bb80363a4215ac01b09f10a6e00d9524852f006c3c7422980361362108c01b1c2d080600d84c083d7006c7b441dd80363cea0dfc01b1d1d062600d8e5a8243006c70e41158036386a066c01b1c29028600d8e0e80c7006c6fd405b803637ca02cc01b1b01015e00d8d7880ab006c6bb404d8036355a016c01b0059012e0258ec103d5012e1e18e6a808f1a9c20c8538807f179c8ca401f82ca182c359881921a640ac14b4017802e1b4c000801f070e47641598001070e476493e82d315b200fc0238b831702344c2e085c30da22dfc2f585f90b4241b417581bd0d35011e1b58c0f18222bc430586b30482344c41085c10b861d3c3688c0d245217ac114403f95b2011c5c18c11007e32da023cad90b5d00fe38b81ff05ae3d642e385c500c645a41089201041e37fc79c8023037e3dd4033803f0066077418c90390e6e36e406686ea803f1b4c00f8c4517da2d7c153836b0b5d007e3698017008e007c024c36506c62d3a023cb830b6a351c608401fa11a2d3c0278b7a802f4c441c383610c821b4c00f8049008e1b6400b8b7a80932d3c1e58c10808f43b481588250efa0e6c99b85b4803f31148468b5e803b3b7c0508ed88037011c36987290036007c49d83b300361cfc00e889f1239007e00f892b0e52006c1d9804900360162024c04d003a012c34a85bd1d9e249a00fc01f00361ca43958055003a006c39f8729003e013402580490e56121c02b8fe50d321a541ef83030b7a23b2023c01f00361ca439586d5008e013439f801d0036016c48e84871e91016e02d85430a96247a02dc01b001a016639f801d0e71015e00e873f009a011c024848703120fea02ac01b0e520ecc49d854b1255007600e801b0ad50076367801d003e000402b80550096011c024805900b657f47d891d9056a223476b80531d7e2294732401d8ada006e00f80470092045400d8001003a048432c86ff0d321cea090c01f00023584446805500b20aec76e973b1da9007600d8115008e01243a5401b822a007c45182ff0e52015c02a804b003a006c02c805b10fa05d444084a3024256fc441887310ee15f434781ff1d2a5ccc369955f110a23bc43a41218e521cfc02a8059078214e443982b9054e486a08ac72900ae015402c805b022a048444388790e52024c00f81631101048608a88a3003a006c023804902f606d40db83610a82048400f8923125623d4199891e82430d8400f873f024208040b2839d1df25cec7904201921a240c47e88d7053623e2090c121121a240c47e8a4f11f1)) (q (ReplayFast.packedGroup 6 0xa943ef81072482283cb3490ef23d1041e3ad82c1190a5bac4f9409d854a40ac8f489f3054a40ac8f480510af61a8421186130fe6283c1de92410fce1e8c32284388133014415286830b1615ec35080990b46128c0c1891b122e2c2c61f861503ae0b041218945031607048a994dd04be08940838115013a042c37d82dd11961d0c3af875b02d2444481587330b32485c1dc86db0de60c24148820683830b040eb84a30d061d343a4875d1b6e40ac16c921706023012083c94504860b040eb861509461a0c37786df0df61cd40e0810704ae097c3a687490f221d746db902b05b20cc490b816b060255dc103859903860ee436b42078b52081a12bc945022a02720e0c2430582075c30a868311963e7c0b5809c8317128c20484030b3d045603b84290229060e2c580990b460a940c18b2d08de2c4a0c1c61303ae00e414e8c6882db0ef430984230d061abcb5a8821103e44443d08799248210f4a57814903aa01dc20380d52211026615286830132283c4f9898903ae159c3f487632aa5026600082a502da060c58d8013156e0264668815f239d060e00086e30b9a2912028c051054a27cc000816d953e321404ac10d2576325a028c2a50d0615ec3508423012a128c7d583bd12220704803873d0fbe1f9c86987b12ab212f49328077020e01442ad84df09c20e9439982c1058621b40b64051812a0144152409787ca15fa028c6a10946244439e86830846014406a848b080a401c3ef90d32ab21f9c3d884bd02920ef4932810700ee12147d5857b0a321ee43dd87930df2026c04b8733057e0b0c0c183e5074a23c436b4183a00e1f7c3048182812f401c28c87c10fbe182433188cf012e1a4c0c1c62d2942095c9a34097862a21b43df4095854a283c0008ab7031633440098c4f02ca0b043098933126a1a0c19b83670fbe1c94a0985930b2a060c084810507760edc0e981d5012a025a0a4c4a3077a12f40a484b8854b2f0c5e98be908de2f3214ec24305820ef42b3911d0fca1f7c1c99620822b128c12182c129e60cc203ac4ad059e0df2038c01300ea0a7408a807108a60002038c29d270a2644038838713e602c45a2865e80e30a749c28f1d069608fc05886d315ce288c4f98909168a01c214ec35300020d5438f82b311d501d60098075054901fe1b7901b2a3d01d61aa829d0002061c4c8871f055e183c317837305d6211c4d2868b2a3e43dc53f882f062e0c643a787590f5a317487595ef016201d4203807e85d709043179505138e02c42a39251105e1d3c23d950313950abe3178973288a25d2152c013053a00042db837300260a740008013270a02c415782a510661b9c41787ad1f4626a41899232855f271c4df85470cbd0a9686f834e853b0d4c08a845281773df43678f828143144477e40138da60284009862506aa10cc1c286bd0a6e02f4507854709ee27d2050c01306aa10cc11d91d92abe0e141b0815b2ca602841578cbd2e8a0baa050c32b1ff5004e36980a100260a7405080131ba610cc0508013070a02ec2e7429d8002374a050cb1b05560accb6e401388660d4c00980a116360aac19640a1870a0b1c050815b16a21a947fd849f204d02861a982c706920d3411f85f90bca151c1b09333105e1d6431780a115b60a740fc8af32a8a07fc58c40a18a8e3c42009c43300260b1c1a98ae3199e0e142a380a102b63c5c1a440a1870a0b1c1a98db31976114c050849f06c23fea009c6d30866004c58d82ab05662e3415283531da90a9658d82410c660aac3508bd30ef6109464e401388660e042c582a5002620cc37388310dca17042a385770af214343258b510e25004e2a3862f0d4a4ccc863951d06c229dc009800106a60b1c2619249092d0a962a3862f0c1213643ff87fb0f223fe43fb9333218e195c2ca81d12a3a0a9428bc6a506a60b1c24b44d98c5e1794327448f8a8e1584049447d88fa006a1f3c4d90ac50dde245830f8af245e43ea425396ca2d9c1298b6d0a8e13dc5af425396be2d9c5b2854504a62d84156c30f2bd1094e5b282ad1496121c2128252855b121c3188b650a8a1094156856911221b4c1ee8b6b08f208843d3865b27290ab65b191fb16c9094e8e280be833f14446f6819b1e5902f6000819f071a02f412982ad17f605741b39258855b00040cf8915071a49e2129c001150629c4548958d0f6d02f6000819f071a094c1ba81771d3a2aec14c80bc84a7067c00083e6833f0d5412693852512094c317819f055a0ddcaf08bdd1116121c5e34377800229e41bb8a68855b0d549c2824d25120004251848f2bc20ab2247ca0b2a390ab60498a5f06de293c0ad846a833f00041c284330a8e02ec53b84f314c902ee2a384f70c5e0dd40af888b21e22004248848f21761b94397852d0aee19d40cf8429028a145c3dc8701188602ea129c35500024e141269289055a171caf08a7117d249142a490d30fa6094c2bc45c78002305c55b836d202d1716145928087e309ac1f845b593b6275489b89d68b5f02940c442ad855a57845f1424b849655ba2cfc68122f612e22bec57d070a33a44858c968afb152455b8a9f12162b4227cd5e9094f35b438742f3aeb21eea152ca770002004a0f6cb71054e051c581860f070a129c41787ad0e1e31c20a3c1470afa30da0a3c4f9190a0a9464181ed05e6051c581457d854a) (q (ReplayFast.packedGroup 6 0x1a6c9138229005a13a431486cf010e19520c5c11523b226cc1e189c883074e1429981bd269d05b678481ab1afd05a6038846a82cf1a9c8ec83a32abd05660ac89b280a3114c1c640398072060c36a403982ce183401c87a50ff657bc05f403980a205b401c8115061a1a6c353818302d218c40b3818b1462203450c8419033203cc17180c48317045421086410b720f7423c8545144100e630681690b82563c028816d030610c40c58039033305b40c1816902ce10c424a81c0831728643fe90b7022a460c5104051830605a40b3818b033210c424a853b1fda2abc0288472833305b40c58431030600e629d803880a3152c028418b82ce05a40c1816d086212540e085410d3a14ec2b68d7d030e19340cc818a838315041868631086212a42b483fb0a7613542699227076a1b3c454831e82db060c0b6816708621254790408fa35a41d40474199884218c430687a10f561eb42f4843b229a0a3c38741838da62d140c185b683171f642bc41838d56197c08a4181931215443188989013a20bc3d587ad08f259dc1ee85c10b7209ea0b5c981012a288a0b4c169140205ac3698a0282d7059c3068469013905a635584310a7605a4218849502d6059c221416b82d2059c218816b030200e44fa867d129a02fa01cc6a7061a106444891ad115600e420b82e30d350606355853a82db10c429e416b82d21aac0b38431092a27ec29d89f71fda150c4fc41698a82059c4fc830f13f5059e21889e482b3485440c8ff9013b1afc2db8b4524a102560858159013a1fec7fc8094813b042c04e83fb0076042c0ac860f05561c3c4fb4159821602742398c65105e1d643a7860f05561a242a687210b6e042c04e84730916121c30782ab0c5e0dcc12092ca813b061c15582550d7e16dc159838f013905261ba851282470b1c199410b8216048c0a489d48217042c1fd83751b8905263548123021618bc35f838f13823134a82882b13561b84163841903d627d49378a008217048c30782ab0c5e061c085882f10661d3c3ac86e7063a16744ea89c10d5254144d585b7058e1064120829f13ea27e423f8a0101620d4c199410b8216048e2db81230d7e02c436a41238c1e0aac2a8870f213a494208ac0b11451042ea8f89c08017002c5174109824604544ec8a19021604244e24123822a1b4c50d41158c5e276408a809b12fe593c4e2411593b226bc1b48e8d138902d605a82a70c62121c38785530ff61d4c3d2907f2425042e30597028213286c815912d017d041e8e58158813b440c1fd409b813647641b0809d105e066204ec7ad01363e1c50a86092abe0d448ec86bf0b6e0e3cafa88e902de05c42e08a1708a6027402681e1204604162638efc813b114c25993488137276404b8a19236a271204bc9d90c5e284c04a8097105627143ac87ad201616dc8908021054e25fc0ff96792886285c0c0853303b2281450892b7142902664d789c50b6e18bca784097905e0256a8f89c480a3121c31880bf054e1b4c6828a1880730ebc9db91fc80670f1c068400b94461b5400580330072014430480bd13c6264451589d1054e0c4c1b583970f021eb43878a0280671b5457382b3012a014401c8033012e0004a9e8123282242c204bc6150af6278c4c88a2b0c66090450186a1111d025604a8b2d00a200cc1ed8988812b2914000898880a32d245f489bb000229c401992450f9e1b9c9aa4039806600e404a800102ca29c416080510eb61bb44664095937601e616089d106263fdc2db4039864e061c0bb816700710146869902b2b3a0422019c033189e283c000816502ee2adc6278039871a09a2019c01319a218445e98a0f000248ac55b881902be434cb608c9c801700cc0f6800b189e01441528c17057e004c668861308460c4c8ef8821103e20943d0875d0dce4f6421c864b073d00ce01983bd0946002c152803913c6000493282672b461eba01cc033077a108c04c82a5049a00e43e587c921761e64411807923be025451a4039813200cc21184a304aa01441528ff32ab200e404b800110da21a40b685651469025e12683bd0c260fec93291bb0f662b5404ac3550c4a45aa01cc15f0e8100ce15289f30002025454f400b80a20a9401c859100161ebc0198c8513e601e625192648067002c3d7879b00a200e42c882a503aa163401982c1013209543418423012e128c9339265029212e421c80d5081221b437586f92852026c03c94de812f283c0008ab72df21ddc85d92371999002e08382a500720274869955902d605a416086830af61a8425187332b2e4db404c886d21a655647f985410946108c0288591054a074c2c6803304aa1a0c2c58a1b217e041436084b9080e1ecc3d0926701aa50a437d87870db6170c0058096820b1704286869b145614dc24e85731fbd027681590d3190a27cc8f485e7021100e604e85e7020a434c01c8c8513e6042625195d68073041404e85e70bb20a94160809904aa1a0c08390d30af61a8425183bd0072242c920890f2d5e565c399859f0fce13843d187b10872052406a82f32ed1041e81590d3141e00041bc8284820b027412382490bb20a9416080510d061f7c392875b020e16647ec924107760edc507893502ca0b7416c8109020a089c36b96c90dbd0276152858b013a128c0f68a0f000205948f48777217615f4817409d813a) (ReplayFast.packedGroup 6 0x20b412b825b016a0976039897484b72b8c2bd91eb12ee0806100897484af25fc3448ae30483197434180b523d625dc95c85b68437086c8e68984843745dc2e083d101521a544bd91ad1fb625fa108c41905ce22aa0ccc58108c9023e0cc808e8237260405489f9023605aa0f2c68b138d046e318830d0da6006451082ab090e1dbc33f867b016a287c1e8901103ca136c953811b0421075e04a8980815314cc0548a211302186400c87e310421eb44c082ab0e1e27e2054c24104ae0974193821b01521aa40eb89890832286c30c80191602280a120c53304ba075c193821b0152114c24f85b70032011c13882410c321c7c26387e326c620843a7825b03a20bdc18887e3104a1b9c1ca89c084e325fc3058b0112f5086e0eb80b504360f0c4ba421b83ae02d410d900f104a1b9c18983950b6d086e0eb80b5201e20843d6861900320aac38789c083af097413880b50a66261c12b8a3506be0a0ca83821b03ea28b40eb8eb285070d7c4c380b500320e1c0838a01275254ac0fa8a2d0556121ca4581d71ece3d1a138c533130e095c51a825d064e0064054804714320aac2338a01094e5a6212ec53304b9097e32d936284bb0d74159871f1da9095e12e8257012a5c4c4bd425d84ba1a2c12b86bf13022d14317881684bb02544ba42578a6602544c340b5803226ac08a89a7016a26ec4d8863b04ae1b1a08ac11504be26e4138853304b909c64d589b1016a26ec4d6961b04d342ec418809c84bf02d44dd89b12e2626aa12ec0b513760254b51897284af20ac80585b7225a269205ac9b10da626e400c8257135a02d44d789ab022a194cb4c867b0f9626d43d6863f22ed095e00c80b5135e1b4c4dc8e57135502d600c89ab1362151405a85690da626e412b860b018a190449280f3135902d64d580b50da626e205ac3fb0c1602d42db42578ad20adc4d38249a14e16da123cf071cd6139478142458ade05f2121c03913e108fe2df95010b75089e6498e64840f3dac7c682931c210806351880683ff0dac16b403d9a4a00f20fbc6a9074107b625b83ee83d319bc2734021804200ea03ac6a900e906162388184807b356c01e41c1894615620a5c0550401050e354852082570f642448d4b1491045601c89a881f304d409d84b101f212ea002cd5b000903d60ee839d0832160c03140ed86360702002cea320963bf46978115000901be1eb9190800b01bc00281b31ae501be77680f51e4e052c82580051da239cc0768f2d139a050c271812b1e421c6c6d7802f1a663c643ca806f0836507c7978c7d0cd1050e7398f2d139a1bd2002d04b1dfa00149db82e7284a34bc0ff40059dfa07a482580f51e4e050c0028dae828708b47f440f59dfa34bc2ae904a800b412c0f48efd1dda001473980ed1b163c244a98715028601043838f2101ba03d445d4005843e088c75c80051db907a60f6904b1dfa3b341768eed03d20bf478441e983d2412c0f68efd05e23ae41768eed043e0b9c69781f71ce650940ffc419275d07de0c382d303ed07a682581ed1dfa0bb477682f11d72087c16992271b1639cc0f481f781da1c720f6d04b000207b40a99003117507b68258d2f088d075651c816502ba28fa0e9c4a90839070e2d28c3a838307dc56140b987f202e20c5c2ef23510566138859b2de5045e00080b2822b054c176844681631b4c0584103a08e558a058c10319c202c4010809300324d543be872d118632ca081c0b100420d1404940b18162008404980190c162e5c0af86b31032434cb608b7c81631b4c5cf40218032000401080b104a60c0c2298387173e12a40bc8b7d172e182c0818384816300645ab83630da62e7c00f8b96804315a400c80010042005c0588bf50606114c1c38c2d095205e4611860b0652040e0ad8116816300640008021054e0dac08180b10c82045457f86d3054e18cc633860b03b2318c33d913b224e1dbc410831100ba1eb44908627277e08fc2e085bb0c7217ea08ac64106d6562c41086d3266e319a081c01900020c0c1c382c723b2011c077c2b31f1502c61b582a70de20b5c38b81ff0b82318c369828280431b4c00c80b1004256b46704021854e0d9412287750eb200840fc8c2d175e33ac320954501dd02c63059701064e1a9c8968f3508320ca433e825d216a308a00cc1150c1600644ee85b713f60b6c50e401993920064239815913060454305818b145600343f182ab06da208441287ad0dce0e5c188869b0b8257d42db4019838228740588103065205644c181150c1627ecb89842514561b2449480190766056c1c381788383287408a8159130626cc80788250dce207c4e482bf0162040c194867d0d3a128c9108a27031628ac320960307f60aac1b695c4820705644c180b1022a12a422989b30382040ca1a83b5221e28941e8853a82070454254845313661aa420c82bd1392182c08141c1822a12a422989b30d52106415e89c90c1622ac081c1031029066625488ab08a64eda0c5c159012a260a0acc115031628ac0cc91d902b106660c58a2b022a05640c58a2b0c5e27243458361212a20ac37081151f0e585a0c5c9c9016204540c58361070e16dc1e08b690c660a9c4d98f872abe289433d8717144e19040cc8321038216ec2e092b0838353f4104419988a6543432086a92abe0a2c1a882c7070e14bc1f091f703c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f600d807906aa093433b862501fa0d2c0838d99075a0fa432183c881fb01e4b5182cd059e006c33b8341036206cc0f485070a6e08a404883a8817b0d5477f401b80f219dc31286a5017a05dc3c594fd01fa14fc126801b0bea0204143818309d21b2c8b383ed1261060e03c80bd02ee19dc29f878b0036021c1a085711dfe05540c18ef2817b02f4369846b071a043e0878ef2828f1a9414c84fa817b1b4c35d8355071a099a04ec2411df901e636986a5083203d405e80a3028e01e4219868501ea000405186a506fa127c511869f013a271c416882b06de0c4c34582bf0ece199c87d830b13b6287c0fc820b22e6079203cc0f501460004352818900160df403c89e306aa082c45881e303cb05c4031418981ea028c00080190d4a151c0c485ff21e2079485d89d70c5e270c841837d0bce127c29441e5894600642a390f10bc2437c85d882b0a52402c2f38b2f137906261aa91e50026188410541478a6e03d405e80a30002006431286a50d7a0d541be849f03ca051c4f189f309d616da0a3c0190312274c0a383690bc226fa0f2c5370c4a1af41aa8a2313b610cc16083690d0a07942f141898a8e09a487a40bd8312082c05e85370476099e0878f0884770624105838c817b062410580f5071a043c74e8267017a11d462185b684170934391418982ee0d541c791e481eb1894352944306ae0b64175823b083203d41be8537098612c425782dd00c60624a0f8091071e082a11dc2eb05b20d5ca2186250d4a08ec25d853102ee03d425884af05ba018c29b84c30312507c04842eb8da60b64163867700a2043c2b882b11e150b761ab94430d4a12c425484af01ea00b4052853685b30d5c35280f505b2557c0b882fe81eb00ac01180f485b7093c0b141e7a10217440f394b885b31b4c127838b02c70d5c779405d82c6017216bc9f9140627d44e092b713f9058e32485d502c62792008d02d00210abe318848705561e1484942a5855e286a06cd2b501b107de8868ae10aaa2b9a024c04904a60dac5f6414182820d5c1aa8001014602744ef882b20160b5a0a0c14115c60d5c1aa82a503ee2edc631855509e608020fbc14115c60d5c1aa82a506fe07da152c09307f62a340b182a4828318bc0a082d907062a3216cc14106a629b4a828200828331bc345814085af511c2db42c39cce377c0ca8ee4856f0b0483142af812a25fa152cabf03ef07dc5ef429f80720a764f9809512f10a4e1a9950708d90526149810d2d460a440a48e0115d5052614982910002052408682991e5a123c2a486b885270a4425a86a9040a38e20a4c10d2d460a440008bdd14d22ba40a486d317c50a461a98efc83fb0d5c0fe41f798b60d9c50f91f921da20cc66e81f70da63392147c0c91bc60ce46f04015a4760052146c38b049e3bca142c089036d081e21283df0aae483c9ce41d583aa081a141d10d285a2b943848a6683373b5c76f819b1bb909eea7e822881ab217c13d40cf850637bc0678edf01aa5d4c77f42839ab603566d880d51e464bcc20f427b836e0fea138c2df06f9098e29d80a90a71096e0d1815b070e0d84196942d15ce2b84527825b1772004a12ec69907c1096ea168ae71bee299a12bc12106f9023e047897c848326742288ef88443089401780d3051a241a10dcb990a8a2e0a0aec21b18b6057455f421b82be059454642019856050461982010da630c2100cc0d0c1618c42438c250a8a2d6415387ec83ef0dd49254141985630942a38c4316b100c60a0803083e704b42b741e9896a01c20eace4f1bfa0a44703418389da123ca94418186d225da08dc5b7063a0dac4e84031808200c48b2405b858e016c0964103898e098a070c54526fd028e00080b481430aac0ea406783ee1b5412682812672521c0fb84cf0da2046c1a6838706c21aa4033915d01c20a2c0c5853b020602841fd4067a672521c0fb824d099e0a048b486d1070e046c1a680670b761a54354837d0b7e07a429d828b0146040e0ba80872ac5028e0498d7f136e028a033d487049a0a0499c81f7099e1b4408d834d070e019c8fb81e1244e14ec354828b0f160f84016869b010e369c0814067a90e0934140933903ee133c368811b069a0e1c03386951b4e4f3cb8b9047230a14ec081cd7f00d755ac0494067849a0d3429d8067061a1a6a033c6d1070e0d84a089507014207cc1fd806700d64614081411b870e0d0416782c725c601ac09a811d133a0fec29d89cc812f15ec34182bf22dd023e04789890236025c00c897b03062b8c0c083b504021b4c4c3420195c619ec68882210b825b2c13d418192f6006408d80a90302261c33d8bf70ca614348d6897e830725ec00c8097011e262408d80a907a245dc80885c1040210b410d938503060194036903d08bd086e4c38467129e427c3fe850d216e46b4b4c897e83070f4430f93a520224e140c181bd060908068bb83d10c3e4364232841b2615060604786d31311025e08d80190a8a25ea047c11b011e261c23390b912f5023e054862304362b8c04786570481023e054811b0c464e1410d825715c615ec9c286230d4a046c0548019013a20b404791eb042225dc04b84a50401023e4f786bf023602a405a835904b625fc45585ab12f6023c1eb91910d3616cc21284870301096e571811b094a097212bcae3004a00644bf8c65094a) (ReplayFast.packedGroup 6 0x14a42f385dd210625d203dc051001625d427780b506a6048a03cc05100162622028c09500a201e43698a0e80f31b4c04c809500a200440058a1b0136278c03c807a81370264005832706b24e1414f4099812a004400586a50da6286c04c80a904224e1204cc6d300f7002c14f407981524e14038c4a9115614fc038814680a3004400586d3054a014400c810b0c1e0aac27c8a0280a3002c0b540118da6046c00580110da605aa008c6d300320044137800b0539004600886890032150c38f901b0d89004602884dd00162624155807900f60264783800b002102667c58f890d761a64089407b801602a4784407980162624155801900a2143c50780a901dd01862ee87f880a30064030805121e242ec8c1800b00f240640394079812a0142039c08f12f10186028800b03ad014602886d31445017600582b280a30144369838b09ba00642a1800b131216dc151815b056601740c384a5064e01c44e884b50a1e15d4248848700c206c40d980790d3201cc35d83531ef20c4c08a4073a64201ca03cce0300f63a02039c00b056616dc1518c9f0d3208248ac40619d523e9202ec56f1dbd014625280190a86002c29587cf21da0144369898923ce278a028c0190a861374005871f05660144009800b026e3e94054849513ca3c8a028c0190a86143c85e80188017002c369805102b601741aa806100e600642db8099013601e49c280130a1e128405e8a230aea121c50140bd9a921c144fc409b80e61b4c08d40999436026c04c407980e616dc00c80610da601e451189eb0d120a9c245860d0e4101e603985b700320184028815b0da61b0c32f89f280e7038c005805d06aa0b1c12686d303e63bfc030c6d300162eca02ec6d30716093c0b1800b00a205dc0ad86d307ce028c00081090b6e0174b238061094a0adc4f1405d9446035c4ed40518da6002c2b5807906c202f400c86d30016017416983e700a201cc10582bd019e1a7c71086c502d220ac0e08a11138e143c2508d8318d9033e039820b06aa02f400c86d30016017416983e700a2286c4e880cf00e2143c7e840cf8032002c1fd965b214901ce00580bd021201e41b0807300321b4c02e82d307ce014412a80cf1d4a3ca471d80eb0a1e145408887110dfa50a46d880f50efe1df48058ff9020e497c4f1410780321b4c00582d307ce5bd477f85d7141e1aeca0540f59dfe0e6413c82d51d7501e605e805d1e3a03d400586d305a60f9c03c8f090d763efa03cc6d30bfd01ce05e86d30016017416993b700f201cc2b581b880f301741698079020e1b4c00580fc80f3041c31286bd00ba0b4c35280790a66081203cc6d3001615bc03c838a820f1b4c1aa80bd0d7604bc2ff8f0880bb02f402e40fd87ce3bfa05ec6d3001602f409886d32abe0b6a02ec0b500ba03f40fe9425026201cc08381b88263557c097c6d30715041e02e86d3001615bc07e81fd284a01440da810722ce49a4087d17f0d35041e1ab811281fb002caaf86d30d4a165c2b586d3071606e4039405da88614ccaaf800b0da60b4400c856b092a017479140738da6002c12283fa80a3014434c810f00e602d4a2184cd03f901ce00586d300a20b4400c850d01fa0d5408480730916041c344948e820f002c36982d100321f145114073825e0744005805101fa0d5408486d3026601cc32d84a51446276c2608313138d01ce028800b01fa0d5408786950da60b44039813122ee041c2db40738016042409980731b6e581c2db407380321b4c4ed89e300e626f2099c6d30d124db2098c6d3028228ba097c00b0da615ac0974107820e27ca097c0fd0da601441aa85b700c21a9416984f10d32002c168838b1ab103f63698051025e1a6434a810f0c4a1af426585b700c24ee435284bf06fa0b4c278813101fa08c497141318da61a64073812f821e12d43698168821f002c8168c9f0572014434c800b0da60b4407a8eff10ae2a4a083c0d713a503d6369800b0ad5039e1c5811280a3014435286990d2a038ca2183570a66126404e8ea71e02192c76a40518da6002c35280e328860d5c12e955f0a6e19dc1658525099a04e4799946f280a014408740e38da6002c05ec3e7000215bc75e4079ad4607a429b401b81be2672005c6d3017a0e2c00586d3017a03d400d80010bfe04ba005c00b0da604c487c80bd01ea006c00085ff00f2028c33b86250d4a04cc073869b01c64d942e592e31e8a0ec4934844681cf04cc03c8107017a03d498186a501ce006c1f5966482671b4c05e838a8263041c36980bd01ea006c00085ff00f21a9407380a30cee141c8a284f10d320e2c012851f1e8a044c118933d1a0d041e36980bd01ea006c00085ff0016028c03c8625026604c49db81b1020e04be35d8f08820f51a40e691931e89002e36980bd01ea006c051800100f219dc062800b020d03f61c58f448017002c03c86d3017a03d407e801a80170f7407a801b00021b4c05e80a300f2189409994690306002c09785a6801717fc5a28019001618bc868882f10561eac85b900b0b6a2cbc16b85e7090e11e20c1c0f5018a22ac29992732e2203ca083c5030a16009409994690bfe0e2c34c8f4481fb1a940739118817b1b4c05e80f5003600045a240bd80f25a8c16682cf06aa006c07a80a3017a03f40f690f90d321a5428e8dc70a6e45a411485bd0c85)) (q (ReplayFast.packedGroup 6 0x276a01fc1270a9e067201bc0370a821b4201bc03701520fec04980ed029229d45508aa5007e182c99b9633103e056c3ae817924ea298a076c68d02120ab408840a98ada1b4201fca7501522a140a48aa1154a0b14305867d094600fcb2c40a986c602a40778a85038a2a1a01bc30d0da21504353856d083212a401b80ed059a01d4114845307f601e477e823d232208ac7f88112847b135c9c983c708aa11f44ce40ed812605dc1fd80ed015a0b9c9c9823c848b0b2c16481dd074e0a5a076cef31d3602a407681650c16206c2438a84806f00dc24a824380be3c82120ca5114b2294c1038a4c802b0054a43423ba33a5a848cd42319d2e3b5c0c78ddc80e301c4886421b95c2299c0d8942d23b64fea108c38723b20002080c2cb020106ae0068bb281cb098424483f51f81031e08a803b8d2e1a64042801103561b2c02f85690d4e056c2a08321062245dc302803b04220864138849f018e4cdc10d8824818f08c429580e50e1a031a118c7cf04371b9c1cf81b1285a4d8499b4219842205840f8902305f2086427f4211a3b2189c27f420b88a612a408a4085810a0042059c487009102161088084815329e41b18a88810b0214353869908a60df413882e300be04549c980b3015102163538699041617c4301821106fa10fc13882c905c60b2c1448055010a4fca108c677008e15b2105c6cb0d4e082c10982708417082c36586a70422084e08a805f095a12ac31380d1077d0846353869906fa10fc17182cb022a017c26b83c701a24e82105c6cb0d4e1a64003827d04160df4171820d822a4e4c02f420b8cee079417c42099cda3c4a035c06900d5011674f80451a1907f60cf8068804f063477f40238046009c109400b8016098a0fbc00b050507ce005821a81db002c07641ed8016090a023c00b008d029e00580a683d7002c7b041e9801638aa0f2c00b0f11078e00595d883af002c44d41cd801655920e0c00b2acd06c60058ae4833f002c1ae419380162fe20c4c00b184d060e0058b988303002c5d1416b80162d1a0b4c00b1725058e0058c448293002c55641478016296a0a0c00b150104de0058c548267002c51041318016261a097c00b139d04960058a188247002c4f0411d801628c208dc00b1401045600585388223002c561410b8016317a084c00b1569041e0058b8a81ff002c56a40fd80162d6a07ac00b182103be0058a8e81d7002c5cf40e780162e0a072c00b1955038e0058a6e81af002c29a40cf80162dda066c00b1539031e0058b26818b002c52140bd80162b3a05cc00b145902be0699108815b002c1ad400f9cd23bdc272800e814303e403280c681373bfc77981931d3502663398ac080bf002c29d400f8172003c02f407980160d7a038c67907b10176293811c80b71ac441087ad0f56182c2a284872722207433288c880272bd40058af90c162bdc35988230dca038457840118daa002e038805d06a60b1c02d800b16460d3429b812108a5002e02d805d0022002c00985370291002e038805d052201740388353002201e4005809904b61b4c02d820d0136158c3a386708137017403882c70249026602e80790da601c416386a5035615bc20c805b00ba01c40058537052501e6038805d06a6016c16386a5293a41b412b853680b7017403883530d4a0b1c12e800b0566016c02e807106a64e140098ed51df6299c2878ae080b701c402e82c706a64e14005862323d6016ca8386a508a6145c26180790896531434b91f700da074a03cc07100ba0b1c1a980cd270a002c31191eb00b6541c95783cf0d4a09742298059056617f404080870a2e118407288b7056a1a6a02dc07100ba0b1c1a980cd03d6002c02d825a80bb1b4c04c807900ba05dc00582b31dba2b9ca1685471d7a06ac1278f0881331aec14640798022017498b817700161a9403e866100f2026c04c86bb0659026631186a50516002c14d80991cc23b7204dc00b15c101e603c853700160acc5708edc8133009477e4079802201740bb807d00e21a9428e84190952366403c869b05c60b848a390911a6d01e6008805d02ee01f428e802900e21a9403c8211235a527c9b440798d2e002c35d82b301cd017602e807880f718140ab407980f23b544758079a15a0a9c129801100160594a1640718da601ec03c80110002002c3528f3301320d6435d8205096a0a6403880a0813301e4008807b1e661a94102801100f2000403d8f33276e0a645dc80fc80f71b4c00880010ae200440008177001601ec827904d018a3fc41f38ec91dfd025607f837080f70044000817700161a9475e828b02ea021c35b82b300f61aec0fb8ed480f7002c15980790022000435e8edd033e443203cc01100021a942e286d300f201ec1f5809880f3004436980010ae21b4c00880010d4a025404c80650926002c04d80ad00ba01e4a25885f012602bc35d83ff25260cfc08940af8016026c05686230da61a9404a85810d7a35fc01280a187ce3cb204dc0950d4a1adc224409980161a9405790390c46112204ac6d300f701ec0088001071d01ee2fc805d00f20d2c35d80110002002c76e8f0915ce0dd4886407980220004005835902ee3a6c050832c80a3152415640118da60144008800b12fe01440058981003201e40058051007201ca03cc07900a2002c03d818112ee151c25190f12176) (q (ReplayFast.packedGroup 6 0x4b4476e83bf00be045422a9434818b031431980cb037a3b52065d3371a2620942e086e721aa1a6a051c0a30002182c90a88210f5a1c3c2ed89c0818b1afc0408021070e004c1b58ed6802703d4097818904221514386801281871afc037c06f010102f631b8206817712b408040af8cde074a04fc7031ced026e25485692c06114c320812880ef106408a4049800215a4108820b056606c47d24015830e1612004c6d10bf217ac988801502aa002402e96d71de6012410881fb0b6d002636885f90012147c03b80b1090e3be203bd2f3092a4c2c26740159ab60052004c6d10bf20024058809b1afe4bcc24a84cf00ee1034281409b8d4e4c4400486d1022a023e5dc84a90832224428e80f301ee41d426980c3241a4d0c891841103cd01de33b84b123ca566a004c08f001201dcaf885eb03764c4435384191122147483a803d00be4ca2047c009037250940474015802a036ca43408f801206ec6ad80cb006101de00481bb0372032c6ad93af0061002604d86bf010201dc99b809b00ba1afc040860b012620843d6870f05421a640048efd111201a203bc09b0126044c02e848725e63be2038cf471f863ea47e5821f086d01be1e5805c808303442674031933a016a017c1a101910026089806f00ee00240178da31daa39a471680d30d2e3c041129101096a01c2017c6970d323c042048efa801301dc0378ef3022600bc1408da31daa39a40bf8eb30026087418386970d323b0c7808efb028a1024004402f8466062a004c04101a600bc375873702a608b4a3c818b05a600c47598009015d00c616980d304b20aa4759803105de38b2040c08101fd01ee01f80c480ef044c7798ed5013e368c690814f00de1a5c34c840b1e023bec1128409017602f46f081a11d3601dc03d82811d660964066808f232103360178483107602ba03dc14f00f60b8480440bd85564eca05dc113013e01bc1fd409f9a42053c0c3849280f70d2402d406f9de6044c6908ed500f61a6477d806f0d2e3c040008da31a42267408b828b02ea4b44043823b1bc239a414a8195044101ee1698ed51b46034c69081130d2e1a6419183211e023bec204807b02c2023c77e848300be04548bb8219290e5c2c0f88ec319f63aca047cf011daa368c69082ef05c60a04759825104b2070c77a407b9dfa01ec4ce4081811e073404087ad028e18cc35380932cf2033430f809f00ba121c2e985c10b4248948bb80e302120fec102810d2bc209b4714409f811e073404087ad028e18ccb3c80cd0c3e1d3c0628a610b8216840e8861a811f073404087ad028e18cc05e86090ca2024c243805c81031e040a38427028101760a4805d0d6220943738a4d084e29d2038c1151df9017602e86a9029219f4550867f14c60b1c20c8aa30cf62aa47c38a3b01262a942b682ab0a8617ba02eca85154a052453a804f809e0fea029c6d100a64dcc03892ff00ba1232038d373011e05da02ec06d00a61a9c14584c900b9014e36880c90bf21a9c145931101e6027c979806d25ee014c22583cd07a2174400680f324b6032486b8edd0d3605dc1a3832506a201c2029d31101e61b44353828b0192027c036925b25ee4bcc24084310c5617dc2f5815b017611940bb878b041e0fcc07080810482089c02981d51c5e091c76b828f032e3692070c17701e612fc0d5853f1dfd02eea5d930b0a46136a04fc09f25024c9204fc5eb085e131426581770a7e48440354081830e1e2c0bb805f1aaa004498886d10bd617dc064828b02ea020404780f307e6027c23084c50a7e055204fc0f3030e032421884b508964bcc0368d970fea066c92d809f03b60724104840101761a5c9a282c32e2e088c2c583c48177076c20081c92b060894931851b086e153c78d408f89a2131c992806d045500fe01f80e1266e209437393550b6d00fe09180e10022047401f808f070a0454b68408f823a057c927881921a649149bb80b1163d01ce093819e807f02ec070803f163e04743848b09096a4cdc40c90d304ca023a01fc11d01c2152401f87cf104a2aaa01fc6e70e6202ec08e80e1096a004c1b6908503ee299c039815f007d048e09180e08177047407080bb016215242c3860b1036121c57d40bb81c2004c1b684a908a604741598131033a02ec2a492f115d50676b748ad6826312a4093c45300f103863058093024e291408e86b310461b940708a3a824f28fcb898a3a82470db400941218002016a08ec11d15d219fc35888250dce004c18995eb147e00044c0411d8026048408e836b15bd048657e86d915bd0476163811d0f021dfc3f886e1227649749278ae3160e10cc8bb91cd0a622c342e08b250b5a2c7208ed42d0735019eab189cd258252fc033411b8a920dda088c3e3264900ee36586cf02b61a9c2f98607022219dc1a3805f022a079403c844f0c3e116c20a803b083212ac34d81d70b825bcc82f94fd034a08fc159821b24fa3b64689804b03d5044622980ed0d961a9c159811500ea14fc1be805f0016085c8c88699047903be2298121022903b6000800a817f32b479640a98c4e47442d7802c80b70064054805b02664fe42db82a7023604bc2438425055e116405f8131016a02e491281d90b8207fc08e40bf8af6182437440a98492016e00c80a913c6048c30589d513b6097c02d80be8153048c30589d52172) (ReplayFast.packedGroup 6 0x15ac00684f500160bb4178869b037e307201fc3d3235a016c27f841d001500e6313846508be455401c835102ee0024215842d03ba15c425d943b227900e6215842d03ba189c125856d0ae2018c25d402d82fa06e40044027824205dc0568027005900de08a805f08ae50d42b6402f800a37b47268f08805b016c0908009005a07bc9db899d1de63a6c0c792c11bc100b60908eff0d9e0e32013c05b024200240c68191276e4b044ce401b80220acc00d81b1003b000c0cf8ed4803700240018021266e20843d686cf0c16016c00b86b5285a1c3a005cefd20960fc413f80d88013004c005800914e64cdc41286e7002b109c129401380060042005c00b0012429c524400b8012002c1b182c5236653b41fd816514a5002e004867d001629dc02784328017002433d865b064e002c1008abf07f60574231400b8026002c03d90130026002c03d92250b8207641fd8009266e20843d6832702ee024c02f8ea302ca02648d08a988027002433f8a5f009e29a2005c00901261f8c40c902b2242186415588210f5a1c3c53a4009839a050403f8080800700242db800b0006004c01080931dc200242db837b16f9004e0048b968007182c004800316f618c42438d05103650b42a9821114a5000e35a80030a82152400b805c80071ad499b88230dca206486980090aee000c02e815f0a56127c22980271671000e28686b5266e20648698009070e08440018ad916f20184065400b801216dc07580090306039c21286bf03e6121c8fd91c502d20124040400380060acc009800b092a000c0048b6f002a3b62009c00b092a002404d8b6f01ae3c82005c00b000601cc03c8677095e05e4023801b0c82004a00dc677008e12c436895f109fa595c1ec8036802706f42f585f70d96069c1598509005e1f4456c8edc8007476400486f70026002c8ec81bd0012000c00d93110b6e00740168093172e03ac5a08b7d0cfe09da016d2fd1e59007605880f11afd006e009949323b21aa400d81e30d960a2c114401b859e1b2c114400380160454a4991d9037a002435f800300ea0aec11486410d96006c282817d0102291c02e8a530ea2294200dc1730279000e005800300a5004e004849516de090a005c009001600740ad801b23b21aa401680130da2150401f803901d62e5c4578b74807300e402180cf09164314817404382365ba45a6403f968205ac59f811b166d00b601f802d02d62cfc59c860b0a92191a01fcb57172e2df41b6855f0d963efa016c02d00732d54b748182805b19040ad80270302039c0288487020e02f4365808f02d1009e8a796e9169d006e159801b00150076005928b0566006e0c38ed5002b06c4155803e80174ea4004803b00160054945834b06920acc2fc82cf029607d437b8a47221a28dca458a56802b3bf400a85f9068e0af4315803b0016002435f801b0b6e08440408a49148e182c18987550d96014c3da401b8d7e03b4886806e802b00ec9d486bf00263bf400a80930102182c99b807b10420aac3d6870f00b9004e9d491e5059e08a2005d3a90d52114c836921f23b20a2c02c85f30bf2023401683ab01de0664a1b40098016459c93482b30d520024aaf80131126006c04980b1003a04ec36786cd10be009c13a80c08037002c15980092abe224c009916724d20a8431986bf00364a2c00e81bd0196020200dc039001649a435482b30012557c22386cf0d9a4bcc021801b1df9010e0de8273008900e600582b30012557c4498013049a459c93483fb003a1b3c36692f300860d340de82751afe0fdc01c805e80870b3419a82cf01f208a402f8066803b557c945801d037a043a01cc3fb2abe1aa400e86cf0d9a03541ea81510276015c03b8d7e803b078c4b882cf0269004e00582b30012557c8b3926905420e1c108802125165bc40f18043112606f416782290d361b2c8bf81ba8013002c159824d054200741c38211004205bc8ec80b500121b2c2b48039025a3f4c0218229039e02540fc811501464044099812500d602e400986a1094a1a4404b409580160a84159801d00420e1c8ec80090ad20034979816d014601ae010836b0025010e05181ec8073007400481a50d96002c159821100720e1c8ec816f059a224c8388015045212244df4009801600749798021070e49a4159969300860cec004814280871b4412686a9068e06f41398d7f00be044408a401d801649a415982a10c6652fc00e86cf0d9a0ce41a0904700d64bcc02195630125010e6bf8043001901ae12686a901be017c313827b274253f40b38e592565010e3548419022a558c061401d801652fc159801d24d2476413a80432622411c449903500d501be037809280d701ac029805f025501ae08a812a80871b2c02180952a2900760059269056652fc1268347208e0b3c00e86cb04f600ee02f8efc803b0acc00492f3001a01aa005c2a7001500560b78171005a017c08a82290956114c07640038d961aa419d833d07fe0dc41f18003095a016423082290075002e35480c50016005436783fd046e0a2cb2b4015801603140c3957101921952005c0c5030e1aa491380cd01421b340a880150162007476e86a901a6002c1a180d1077d034e220805e8017017c1ea84512262002a068c44f00bd02860c380a10335033636786cb018a061c3549227014208c486480f72a2a)))) (q (q (ReplayFast.packedGroup 5 0x94a00ad5a900290076008807d0037000c0bb401980260044006819f004e0b9c00c945b0d4e1a6c1be81e502ee061c00d80390d96069427a931704ea189c8d584951466039200dc17700420794013801b0a62132425591f1262e5404a299717268a35fa00dcd7f00da4b5a00cc00d004a3b1a007c40f016e0fb2006c01d001a003c3548efd0206055a007c01d001a009c17180110d4e0df40828156801b004400e801b0d3600349138003004e00641c4822f0095003600e801b0d36008400693c500d2007c001801d00361a6c00693c5030e1a9c2b480390d964ebc0da81df09ea4c5c330802902b2392ca80803b0862189c7f88efd083a134425a80711df6003c6f0401f803a006c34d800d0472507a006c0210006007400d869b001a007c011802b015607f2015cd5b0006009c353809f0c023bf2011c1b30225007e353800307ae047ca12806500da00d400f81a9022a001200fc021004e1a9c6ad81fd1afe0a04904805f05d2163a00dc6a7061a1262006c01f0036008400e86a70006005c2438023036e0104006806900561252020cbb9042a4b5c053806d1afd008e00e801b003e1a9c001802707ae4ebca12814d224602bc448809f08224c2c77c401f8072044a00dc1870036044a00ec011003a3bf400f8003004e008c08a805f061a189c020899d0d9613d2020c05f022a0834052804c803f3bf400e8011022a0c3400f402b851600a43308040803f0044001801f0042017c08a802700d2120422592f3013a4a9c01480a8804700ac011401d9dfa00440018115061a013c00f81870042005c00d82b3040600740d8942d1d42299a027c011022a0c3402f8003004e013c225913305ea1204063809c809f017c08a80110006009c353804f05ea0be41908039018e02143658697004245dc0f881c707fe36f40598082809f004408a830d00be000c013867701d2013c17d869b046a072a027c0110006009c08a830d0cee0834063899c803f05dc0214019809e000c004805317ea308c1b3801f0031014e02780030012014c2c385490c2e1dfc9aa825280a72fcc8538b54809f000c004819301fa07043b0812e8087010c7e79227009e0144029805f022a015402b92c10b0a016605891470896011202bc01300120e2408c40558026002402a8391023101560288043244e4b041588d0c80a7014402192270012412c96080be80a3004c02d404f80863f3c0a84049806601540f087448067118401983be8087004c1c4802c807f022ca5b40398d9e0042018c62708ca11342468039007e092c02a8d61002213d41eb8030807f117c01c8d610c4e1194215842d03ba1134246803f00b6) (ReplayFast.packedGroup 4 0x6dc001800d033e00840de86a7000235fc366849525ee4bcc005862701220fc422e94250e06542c0264005801e001400480131ab6000c006819f004206f43538001001e045402f8627002a06b4988803d0b62148400bd3af00da011200acd5b0d4e00b436680bb0c4e0a1402494b7007e140421a401380060034004819f037a1a9c000800f035e1b2c009849501ba01b41f8849b268a104c34d803104e2034c10940138d4e001408a805f0176189c6ad808900910026007804300260044367802f0011004e0078015002e0794009401780861a9c2b84013802600343818026802b045402f800f0086003400886a700061b2c013819f006e189c2b694350832112c22282cb0065003e0068015004a004400180b1033e006c2b4800f002e12546bf40178d4e000c145817b010e198498b80290c4e3cb46f684e9027e11dc00b400f802a004400d8569001a000c01380b1004a006402380a705be0b9434d906b0346005c20894d90406121c00780d7274642042e892f72711006e00d8010802b004400a801b0006056c010801d003e04dc0b191fb0215007ead486d90eee039c85d93c90305007607e819306ca0cbc88a95bc802b056c305801d0d66208440c8823104a1eb481586e50dce00440018015003e429c5a98b4f0a964dfa00fcbed2d72)) (q (ReplayFast.packedGroup 2 0x14001800d033e06f43538001001e045402f8091002a079402681e90b2e57f200ac70306fa091426b4013800a000c0068009033e003c0dd8013002a09ac366858900bd0056009800900021a9c0078005036e102c010800d037a005c08a801500bd005e00b8138802b011c17380588027003c00480050376) (q (ReplayFast.packedGroup 1 0x67c0de86a70002003c00280130ad21b2c00a80172096002c790826b04e6001c76e95fd1e4a02440c2842b01f60e7200bd3af2bf9005600980090ad2) (ReplayFast.packedGroup 0 0xa20044001800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31538 : (runProg 6 (evenMask 217) (s31538,get4 s31538 0) p31538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h56 h64 h78 h80 h87 h91 h96 h103 h109 h112 h120 h122 h123 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R (R Z4857 u78 78) u103 103),Z938,Z938⟩,⟨(R u4 Z1833 4),(R Z5445 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z6976,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4092 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,(R Z4964 u91 91),Z1123,Z1123⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨(R u57 Z2954 57),Z7233,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,(R Z4395 u112 112),Z436,Z436⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨Z2233,(R Z6129 u30 30),Z2233,Z2233⟩,⟨Z3382,(R (R (R Z7451 u16 16) u30 30) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4760 u78 78) u109 109),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1571,(R (R Z5263 u87 87) u103 103),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6666,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3617,(R Z7647 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4881 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5480 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),(R (R Z7053 u16 16) u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z257,(R Z4190 u87 87),Z257,Z257⟩,⟨Z1182,(R Z5002 u103 103),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R (R Z5718 u103 103) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7302 u16 16) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4526 u103 103) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u124 Z1435 124),(R (R Z5165 u109 109) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2278 124),(R (R (R Z6312 u16 16) u30 30) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3443,(R (R (R Z7475 u16 16) u46 46) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z742,(R (R Z4782 u78 78) u87 87),Z742,Z742⟩,⟨Z1659,(R (R Z5297 u87 87) u112 112),Z1659,Z1659⟩,⟨(R Z2608 u122 122),(R (R Z6782 u16 16) u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3675,Z7676,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3982 u78 78) u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4914 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,(R (R Z5535 u103 103) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2843 117),(R Z7091 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u87 87),Z4265,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u57 Z1242 57),(R Z5031 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z5762 u109 109),Z2164,Z2164⟩,⟨(R Z3232 u64 64),(R (R Z7412 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4650 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R (R Z5201 u87 87) u112 112),Z1485,Z1485⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3500,(R Z7518 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5356 u112 112),Z1735,Z1735⟩,⟨Z2666,(R Z6842 u30 30),Z2666,Z2666⟩,⟨Z3730,(R Z7739 u30 30),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4028 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,Z4938,Z1103,Z1103⟩,⟨Z1973,(R Z5565 u109 109),Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R (R Z7188 u16 16) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4339 u91 91) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5066 u87 87) u112 112),Z1316,Z1316⟩,⟨Z2195,(R (R Z5821 u109 109) u112 112),Z2195,Z2195⟩,⟨Z3331,(R (R Z7432 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z606,(R (R Z4740 u78 78) u103 103),Z606,Z606⟩,⟨Z1553,(R Z5225 u87 87),Z1553,Z1553⟩,⟨Z2417,Z6506,Z2417,Z2417⟩,⟨Z3569,(R Z7578 u30 30),Z3569,Z3569⟩⟩,⟨⟨Z895,(R Z4824 u78 78),Z895,Z895⟩,⟨Z1787,(R Z5395 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R (R (R Z6936 u16 16) u30 30) u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,Z7805,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4861 u78 78) u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u4 Z1838 4),(R (R (R Z5456 u91 91) u103 103) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6988 u46 46),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u65 Z213 65),Z4120,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R Z4971 u109 109),Z1127,Z1127⟩,⟨(R u56 Z2040 56),(R Z5673 u112 112),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u57 Z3011 57),(R Z7244 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z452,Z4414,Z452,Z452⟩,⟨Z1359,(R Z5131 u112 112),Z1359,Z1359⟩,⟨(R Z2240 u123 123),(R (R Z6174 u16 16) u80 80),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3390,(R (R (R Z7457 u16 16) u46 46) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z716,(R Z4767 u78 78),Z716,Z716⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R Z5270 u87 87) u112 112),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3621,Z7655,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4887 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R (R Z5487 u91 91) u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2805 u120 120),(R (R Z7070 u16 16) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4206 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1193 32),(R Z5006 u103 103),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2112 121),(R (R (R Z5725 u103 103) u109 109) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7353 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z514,(R Z4546 u103 103),Z514,Z514⟩,⟨Z1464,(R Z5172 u112 112),Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R (R Z6326 u16 16) u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3456,(R (R Z7480 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z746,(R Z4787 u78 78),Z746,Z746⟩,⟨(R u65 Z1692 65),(R Z5318 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2622,(R (R Z6786 u16 16) u80 80),Z2622,Z2622⟩,⟨Z3683,(R Z7691 u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4922 u87 87) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,(R Z5543 u109 109),Z1959,Z1959⟩,⟨(R u56 Z2872 56),(R Z7114 u46 46),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4274,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R u121 Z1270 121),(R Z5037 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z5769 u112 112),Z2171,Z2171⟩,⟨Z3237,(R (R Z7417 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z561 4),(R Z4672 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z5207 u87 87),Z1496,Z1496⟩,⟨Z2405,Z6425,Z2405,Z2405⟩,⟨Z3527,(R Z7529 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5366 u103 103) u112 112),Z1744,Z1744⟩,⟨(R u124 Z2694 124),Z6889,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3737,(R Z7745 u30 30),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4045 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R Z4944 u109 109),Z1108,Z1108⟩,⟨Z1978,(R Z5571 u112 112),Z1978,Z1978⟩,⟨(R u57 Z2928 57),(R (R (R Z7192 u16 16) u30 30) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5080 u109 109),Z1322,Z1322⟩,⟨Z2210,(R Z5842 u112 112),Z2210,Z2210⟩,⟨Z3341,(R (R Z7438 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4745 u78 78),Z618,Z618⟩,⟨(R u32 Z1557 32),(R Z5230 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2446,(R Z6562 u30 30),Z2446,Z2446⟩,⟨Z3577,(R Z7601 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z903,(R Z4840 u78 78),Z903,Z903⟩,⟨Z1805,(R Z5402 u112 112),Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R (R Z6940 u16 16) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3783,(R Z7827 u46 46),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3856,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4868 u78 78) u109 109),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5462 u91 91) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7006,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z4130 u91 91),Z225,Z225⟩,⟨Z1134,Z4978,Z1134,Z1134⟩,⟨(R u56 Z2050 56),(R Z5686 u109 109),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z3015 57),(R Z7279 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z462,Z4474,Z462,Z462⟩,⟨Z1394,(R Z5142 u103 103),Z1394,Z1394⟩,⟨Z2244,Z6222,Z2244,Z2244⟩,⟨Z3417,(R (R (R Z7464 u16 16) u46 46) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z720,(R (R Z4772 u78 78) u87 87),Z720,Z720⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z5278 u87 87) u112 112),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2576,Z6734,Z2576,Z2576⟩,⟨Z3641,Z7661,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4896 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z5497 u91 91),Z1924,Z1924⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7074 u16 16) u80 80),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z281,(R (R Z4222 u87 87) u109 109),Z281,Z281⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5013 u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R (R Z5733 u103 103) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7399 u16 16) u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z526,Z4582,Z526,Z526⟩,⟨(R Z1472 u30 30),Z5182,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R (R Z6338 u16 16) u80 80),Z2321,Z2321⟩,⟨Z3467,(R (R Z7486 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z750,(R (R Z4791 u78 78) u109 109),Z750,Z750⟩,⟨(R u65 Z1703 65),Z5331,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R (R Z6790 u16 16) u80 80),Z2639,Z2639⟩,⟨Z3710,Z7706,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3996 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4928 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z5551 u109 109),Z1965,Z1965⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7131 u30 30),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),Z5046,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2180,Z5788,Z2180,Z2180⟩,⟨(R Z3263 u123 123),(R (R Z7421 u16 16) u80 80),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z581 68),Z4702,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R (R Z5212 u87 87) u91 91),Z1531,Z1531⟩,⟨Z2409,(R Z6453 u30 30),Z2409,Z2409⟩,⟨Z3534,(R Z7553 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z864,(R (R Z4812 u78 78) u91 91),Z864,Z864⟩,⟨Z1755,(R Z5375 u112 112),Z1755,Z1755⟩,⟨(R Z2715 u120 120),(R Z6907 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3756,(R Z7760 u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4052,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1115,Z4951,Z1115,Z1115⟩,⟨Z1984,(R Z5653 u103 103),Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R (R Z7197 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4367 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R Z5091 u91 91) u103 103),Z1331,Z1331⟩,⟨Z2217,(R (R Z5970 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3355,(R (R Z7442 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z639,(R (R Z4751 u78 78) u87 87),Z639,Z639⟩,⟨(R u32 Z1561 32),(R Z5248 u87 87),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),Z6622,(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩,⟨⟨Z913,(R Z4847 u78 78),Z913,Z913⟩,⟨(R Z1816 u103 103),(R Z5422 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2740 117),(R (R Z6944 u16 16) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4874 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z7023 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z248,(R Z4162 u112 112),Z248,Z248⟩,⟨Z1143,(R Z4994 u109 109),Z1143,Z1143⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5709 u103 103) u109 109),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7296 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z476,Z4510,Z476,Z476⟩,⟨(R u32 Z1400 32),Z5152,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2267 u60 60),(R (R Z6298 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3425,(R (R (R Z7470 u16 16) u46 46) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z724,(R (R (R Z4776 u78 78) u87 87) u109 109),Z724,Z724⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5290 u87 87) u109 109),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2585,(R (R Z6749 u16 16) u80 80),Z2585,Z2585⟩,⟨Z3651,Z7671,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4907,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),Z5523,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),(R (R (R Z7078 u16 16) u46 46) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,(R Z4246 u87 87),Z303,Z303⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5022 u112 112),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z2157 u46 46),(R Z5754 u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 Z3199 128),(R (R (R Z7407 u16 16) u46 46) u80 80),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4596 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,(R (R Z5197 u87 87) u103 103),Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6358,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3491,Z7503,Z3491,Z3491⟩⟩,⟨⟨(R Z754 u80 80),(R Z4797 u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1720,Z5335,Z1720,Z1720⟩,⟨(R Z2660 u123 123),Z6820,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3725,(R Z7727 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4016 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z4932 u87 87),Z1088,Z1088⟩,⟨Z1969,(R (R Z5559 u109 109) u112 112),Z1969,Z1969⟩,⟨(R u57 Z2916 57),Z7142,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4322 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),(R (R Z5062 u87 87) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2187 u122 122),(R Z5800 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,(R (R Z7428 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z595 u80 80),(R Z4735 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5216 u87 87) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,(R Z6478 u46 46),Z2413,Z2413⟩,⟨Z3540,Z7569,Z3540,Z3540⟩⟩,⟨⟨Z885,(R Z4817 u78 78),Z885,Z885⟩,⟨Z1763,Z5388,Z1763,Z1763⟩,⟨(R u53 Z2725 53),(R (R Z6932 u16 16) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3761,Z7797,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4068,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1119,(R (R Z4958 u91 91) u109 109),Z1119,Z1119⟩,⟨Z1998,(R Z5657 u103 103),Z1998,Z1998⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7220,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z4384,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u122 122),(R Z5100 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨Z3373,(R (R (R Z7447 u16 16) u30 30) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4756 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1565,(R (R Z5259 u87 87) u103 103),Z1565,Z1565⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6646,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3596,(R Z7639 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R (R Z4851 u78 78) u103 103) u109 109),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z5429 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6965,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4858 u78 78) u103 103),Z940,Z940⟩,⟨(R u4 Z1834 4),(R (R Z5447 u91 91) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6977,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4104,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,(R Z4965 u91 91),Z1124,Z1124⟩,⟨Z2032,Z5670,Z2032,Z2032⟩,⟨(R u57 Z2955 57),(R Z7234 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R Z4396 u112 112),Z440,Z440⟩,⟨Z1349,Z5128,Z1349,Z1349⟩,⟨(R Z2236 u123 123),(R Z6130 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3384,(R (R Z7454 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4761 u78 78) u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1572,(R (R Z5266 u87 87) u103 103),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6677,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3618,(R Z7649 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4882 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7062,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z258,(R (R Z4194 u87 87) u91 91),Z258,Z258⟩,⟨(R u32 Z1184 32),(R Z5003 u103 103),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2089 57),(R Z5720 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7303 u16 16) u46 46) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4528 u103 103) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u124 Z1436 124),(R Z5166 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2282 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3446,(R (R Z7476 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z743,(R (R Z4783 u78 78) u87 87),Z743,Z743⟩,⟨(R u1 Z1663 1),(R Z5305 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R (R (R Z6783 u16 16) u30 30) u80 80),Z2609,Z2609⟩,⟨Z3677,(R Z7678 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3983 u78 78) u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4919,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z5537 u103 103),Z1954,Z1954⟩,⟨(R (R (R Z2857 u87 87) u103 103) u120 120),(R Z7108 u30 30),(R (R (R Z2857 u87 87) u103 103) u120 120),(R (R (R Z2857 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z329 u103 103),Z4266,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u57 Z1244 57),(R Z5034 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2166,(R Z5766 u109 109),Z2166,Z2166⟩,⟨(R Z3233 u64 64),(R (R (R Z7413 u16 16) u30 30) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4665 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R Z5202 u87 87),Z1487,Z1487⟩,⟨Z2402,Z6402,Z2402,Z2402⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩,⟨⟨Z833,(R (R Z4803 u78 78) u91 91),Z833,Z833⟩,⟨Z1736,Z5362,Z1736,Z1736⟩,⟨(R u56 Z2667 56),(R Z6846 u30 30),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3732,(R Z7742 u30 30),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4032 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R Z4941 u103 103),Z1104,Z1104⟩,⟨Z1974,(R Z5566 u112 112),Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R (R Z7189 u16 16) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4340 u91 91) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R Z5067 u87 87),Z1317,Z1317⟩,⟨Z2196,(R (R Z5822 u109 109) u112 112),Z2196,Z2196⟩,⟨Z3333,(R (R (R Z7434 u16 16) u30 30) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z608,(R Z4741 u78 78),Z608,Z608⟩,⟨(R u32 Z1554 32),(R Z5226 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2418,(R Z6533 u30 30),Z2418,Z2418⟩,⟨Z3570,Z7582,Z3570,Z3570⟩⟩,⟨⟨Z897,(R Z4825 u78 78),Z897,Z897⟩,⟨Z1788,(R Z5396 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R (R Z6937 u16 16) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,Z7806,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u87 87),(R Z4862 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1848 68),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6996 u30 30),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4122 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R Z4972 u112 112),Z1128,Z1128⟩,⟨(R u56 Z2044 56),Z5678,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3012 57),(R Z7249 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z456,Z4418,Z456,Z456⟩,⟨Z1363,Z5137,Z1363,Z1363⟩,⟨(R Z2241 u123 123),Z6198,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3412,(R (R Z7458 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z717,(R (R Z4768 u78 78) u87 87),Z717,Z717⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5275 u87 87),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2560,(R (R Z6716 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3629,(R Z7656 u46 46),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R (R Z5488 u91 91) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R (R Z7071 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4210 u87 87) u103 103),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z5007 u103 103),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u121 Z2117 121),(R (R Z5730 u103 103) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3158,(R Z7356 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z515,(R Z4552 u103 103),Z515,Z515⟩,⟨(R Z1469 u30 30),(R Z5176 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z6330 u16 16) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3458,(R (R Z7481 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z747,(R (R Z4788 u78 78) u103 103),Z747,Z747⟩,⟨(R u65 Z1694 65),(R (R Z5319 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R (R Z6787 u16 16) u80 80),Z2623,Z2623⟩,⟨Z3684,(R Z7695 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4923 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5544 u112 112),Z1961,Z1961⟩,⟨(R u56 Z2878 56),Z7115,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z334,Z4278,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5040 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2173,(R Z5772 u112 112),Z2173,Z2173⟩,⟨(R u128 Z3245 128),(R (R Z7418 u16 16) u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4686,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,(R (R Z5208 u87 87) u91 91),Z1497,Z1497⟩,⟨Z2406,Z6442,Z2406,Z2406⟩,⟨Z3528,Z7536,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4807 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5371 u103 103),Z1746,Z1746⟩,⟨(R u124 Z2701 124),Z6898,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3738,(R Z7748 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4046 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R Z4945 u112 112),Z1110,Z1110⟩,⟨Z1979,Z5572,Z1979,Z1979⟩,⟨(R u57 Z2929 57),(R (R Z7193 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4350 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,(R Z5081 u112 112),Z1325,Z1325⟩,⟨Z2212,(R Z5845 u112 112),Z2212,Z2212⟩,⟨Z3351,(R (R Z7439 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z619,(R Z4746 u78 78),Z619,Z619⟩,⟨(R u32 Z1558 32),(R Z5233 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),Z6574,(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3585,Z7602,Z3585,Z3585⟩⟩,⟨⟨Z905,(R (R Z4841 u78 78) u109 109),Z905,Z905⟩,⟨(R Z1813 u103 103),Z5410,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2737 117),(R (R Z6941 u16 16) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3784,Z7834,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4869 u78 78) u112 112),Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7009,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z4134,Z228,Z228⟩,⟨Z1135,(R Z4991 u103 103),Z1135,Z1135⟩,⟨Z2052,(R Z5687 u112 112),Z2052,Z2052⟩,⟨(R Z3024 u60 60),Z7280,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z464,(R Z4486 u112 112),Z464,Z464⟩,⟨(R u32 Z1395 32),(R Z5147 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2247,Z6226,Z2247,Z2247⟩,⟨Z3418,(R (R Z7465 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z721,(R (R (R Z4773 u78 78) u87 87) u103 103),Z721,Z721⟩,⟨(R u32 Z1611 32),(R Z5283 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6736,Z2581,Z2581⟩,⟨Z3642,Z7665,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4897 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,(R Z5498 u91 91),Z1928,Z1928⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R Z7075 u16 16) u80 80),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z291,(R (R Z4226 u87 87) u112 112),Z291,Z291⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5014 u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2131 u109 109),(R (R Z5736 u103 103) u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z7401 u16 16) u30 30) u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z532,Z4585,Z532,Z532⟩,⟨Z1473,(R (R Z5193 u87 87) u91 91),Z1473,Z1473⟩,⟨Z2391,(R (R Z6342 u16 16) u80 80),Z2391,Z2391⟩,⟨Z3477,Z7495,Z3477,Z3477⟩⟩,⟨⟨Z751,(R (R Z4792 u78 78) u112 112),Z751,Z751⟩,⟨Z1706,(R Z5332 u109 109),Z1706,Z1706⟩,⟨Z2645,(R (R Z6791 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3712,(R Z7714 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4004 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z4929 u87 87) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z5552 u112 112),Z1966,Z1966⟩,⟨(R (R u56 Z2884 56) u64 64),(R (R Z7133 u30 30) u46 46),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4310,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨(R Z2183 u122 122),(R (R Z5789 u109 109) u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7423 u16 16) u80 80),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R Z5213 u87 87) u91 91),Z1533,Z1533⟩,⟨Z2410,Z6458,Z2410,Z2410⟩,⟨Z3536,(R Z7562 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z873,(R Z4814 u78 78),Z873,Z873⟩,⟨Z1760,Z5381,Z1760,Z1760⟩,⟨(R u53 Z2721 53),Z6910,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3758,(R Z7783 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z175,(R Z4056 u87 87),Z175,Z175⟩,⟨Z1116,(R Z4952 u91 91),Z1116,Z1116⟩,⟨Z1986,(R Z5654 u103 103),Z1986,Z1986⟩,⟨(R u121 Z2942 121),(R (R (R Z7198 u16 16) u46 46) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),(R Z5092 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨Z3357,(R (R (R Z7444 u16 16) u30 30) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u78 78),(R Z4752 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1562 32),(R Z5249 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2459,Z6634,Z2459,Z2459⟩,⟨Z3593,(R Z7633 u30 30),Z3593,Z3593⟩⟩,⟨⟨Z914,(R Z4848 u78 78),Z914,Z914⟩,⟨(R Z1817 u103 103),(R (R Z5423 u91 91) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),Z6953,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4875 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7028,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z249,Z4166,Z249,Z249⟩,⟨Z1146,(R Z4995 u112 112),Z1146,Z1146⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5710 u103 103) u112 112),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R (R Z7297 u16 16) u30 30) u80 80),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z482,Z4511,Z482,Z482⟩,⟨(R u32 Z1405 32),Z5156,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2268 u60 60),(R (R Z6302 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3427,(R (R Z7471 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z725,(R (R (R Z4777 u78 78) u87 87) u112 112),Z725,Z725⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5291 u87 87) u109 109),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2599,(R Z6754 u30 30),Z2599,Z2599⟩,⟨Z3671,Z7673,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3979 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4910 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),(R Z5525 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R (R Z7079 u16 16) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,(R Z4250 u87 87),Z304,Z304⟩,⟨(R (R Z1234 u96 96) u120 120),Z5028,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2159 u46 46),Z5755,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z3200 128),(R (R Z7408 u16 16) u80 80),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4620,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1479,(R Z5198 u87 87),Z1479,Z1479⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6362 u30 30),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3495,Z7506,Z3495,Z3495⟩⟩,⟨⟨(R Z755 u80 80),(R Z4798 u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1724,Z5339,Z1724,Z1724⟩,⟨(R Z2661 u123 123),(R Z6825 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3726,(R Z7728 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4020 u78 78) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),(R Z4935 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1970,(R Z5560 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2917 57),Z7146,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4330 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),(R Z5063 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2188 u122 122),(R Z5801 u112 112),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R (R Z7429 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4736 u78 78) u91 91),Z599,Z599⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5220 u87 87) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2414,Z6486,Z2414,Z2414⟩,⟨Z3563,(R Z7574 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z887,(R (R Z4818 u78 78) u109 109),Z887,Z887⟩,⟨Z1764,Z5389,Z1764,Z1764⟩,⟨(R u53 Z2726 53),(R (R Z6933 u16 16) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3762,Z7800,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4080 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1120,(R (R Z4959 u91 91) u112 112),Z1120,Z1120⟩,⟨Z2000,(R Z5661 u103 103),Z2000,Z2000⟩,⟨(R u57 Z2951 57),Z7221,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u122 122),(R Z5104 u103 103),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2226,Z6077,Z2226,Z2226⟩,⟨Z3375,(R (R (R Z7448 u16 16) u30 30) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4757 u78 78) u103 103),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1566,(R (R (R Z5260 u87 87) u103 103) u109 109),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6654,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z7641,Z3613,Z3613⟩⟩,⟨⟨Z922,(R (R (R Z4852 u78 78) u103 103) u112 112),Z922,Z922⟩,⟨(R u4 Z1827 4),(R Z5430 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6967 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3832,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z4859 u78 78),Z941,Z941⟩,⟨(R u4 Z1836 4),(R Z5453 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z6978 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4116,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R Z4968 u103 103),Z1125,Z1125⟩,⟨(R u56 Z2033 56),Z5671,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2956 57),(R Z7238 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z446,Z4398,Z446,Z446⟩,⟨Z1352,Z5129,Z1352,Z1352⟩,⟨(R Z2238 u123 123),Z6138,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3385,(R (R Z7455 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4763 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1573,(R (R Z5267 u87 87) u103 103),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6678,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,Z7652,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4883 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R (R Z5482 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R (R Z7068 u16 16) u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,(R (R Z4196 u87 87) u91 91),Z264,Z264⟩,⟨(R u56 Z1186 56),(R (R Z5004 u103 103) u109 109),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2095 57),(R Z5723 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7304 u16 16) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,(R Z4530 u103 103),Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5167 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2284 124),(R (R Z6318 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3451,(R (R Z7477 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z744,(R (R Z4784 u78 78) u91 91),Z744,Z744⟩,⟨Z1680,(R Z5315 u91 91),Z1680,Z1680⟩,⟨(R Z2610 u122 122),(R (R Z6784 u16 16) u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3680,(R Z7682 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3984 u78 78) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4920,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,(R Z5540 u103 103),Z1955,Z1955⟩,⟨(R u56 Z2865 56),Z7111,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4267,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1248 57),(R Z5035 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R Z5767 u109 109),Z2167,Z2167⟩,⟨(R Z3234 u64 64),(R (R Z7414 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4666 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1490,(R Z5203 u87 87),Z1490,Z1490⟩,⟨Z2403,Z6414,Z2403,Z2403⟩,⟨Z3503,(R Z7522 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4804 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5363 u103 103),Z1738,Z1738⟩,⟨(R u56 Z2672 56),(R Z6870 u46 46),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3733,(R Z7743 u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4042 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,Z4942,Z1105,Z1105⟩,⟨Z1975,(R Z5567 u112 112),Z1975,Z1975⟩,⟨(R u57 Z2926 57),(R (R Z7190 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4342 u91 91) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1319,(R Z5071 u87 87),Z1319,Z1319⟩,⟨Z2198,(R Z5827 u109 109),Z2198,Z2198⟩,⟨Z3337,(R (R Z7435 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z609,(R (R Z4743 u78 78) u109 109),Z609,Z609⟩,⟨(R u32 Z1555 32),(R (R Z5227 u87 87) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2420,(R Z6550 u30 30),Z2420,Z2420⟩,⟨Z3574,Z7586,Z3574,Z3574⟩⟩,⟨⟨Z899,(R (R Z4838 u78 78) u103 103),Z899,Z899⟩,⟨Z1790,(R Z5397 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2734 53),(R (R Z6938 u16 16) u80 80),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3780,Z7820,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4863 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5458 u91 91) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6998 u30 30),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4124 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1130,Z4973,Z1130,Z1130⟩,⟨(R u56 Z2046 56),Z5679,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3013 57),Z7259,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,Z4420,Z459,Z459⟩,⟨Z1364,(R (R Z5140 u103 103) u109 109),Z1364,Z1364⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3413,(R (R Z7461 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z718,(R (R (R Z4769 u78 78) u87 87) u91 91),Z718,Z718⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5276 u87 87),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2573,(R Z6721 u30 30),Z2573,Z2573⟩,⟨Z3633,Z7657,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4892 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R Z5492 u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R (R (R Z7072 u16 16) u30 30) u80 80),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4214 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5010 u103 103),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u121 Z2119 121),(R (R Z5731 u103 103) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7384 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z518,(R Z4564 u112 112),Z518,Z518⟩,⟨(R Z1470 u30 30),(R Z5177 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R (R (R Z6334 u16 16) u46 46) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3460,(R (R (R Z7483 u16 16) u46 46) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z748,(R Z4789 u78 78),Z748,Z748⟩,⟨(R u65 Z1698 65),(R (R Z5320 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z6788 u16 16) u80 80),Z2634,Z2634⟩,⟨Z3696,Z7699,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4926 u87 87) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z5546,Z1963,Z1963⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7124 u46 46),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4286 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5041 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,(R Z5773 u112 112),Z2175,Z2175⟩,⟨(R u128 Z3246 128),(R (R (R Z7419 u16 16) u46 46) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z5210 u87 87) u91 91),Z1498,Z1498⟩,⟨Z2407,Z6449,Z2407,Z2407⟩,⟨Z3530,Z7540,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4808 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,(R Z5372 u103 103),Z1749,Z1749⟩,⟨(R u124 Z2706 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3739,(R Z7756 u30 30),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4047 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1113,Z4946,Z1113,Z1113⟩,⟨Z1981,Z5579,Z1981,Z1981⟩,⟨(R u121 Z2939 121),(R (R Z7194 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4352 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5087,Z1326,Z1326⟩,⟨Z2215,(R Z5846 u112 112),Z2215,Z2215⟩,⟨Z3352,(R (R (R Z7440 u16 16) u46 46) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z620,(R Z4749 u78 78),Z620,Z620⟩,⟨(R u32 Z1559 32),(R Z5234 u87 87),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),Z6606,(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3586,Z7606,Z3586,Z3586⟩⟩,⟨⟨Z908,(R (R Z4842 u78 78) u112 112),Z908,Z908⟩,⟨(R Z1814 u103 103),(R (R Z5420 u91 91) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2738 117),(R (R (R Z6942 u16 16) u46 46) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3786,(R Z7837 u46 46),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4870 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R Z5466 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7010,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z237,(R Z4146 u103 103),Z237,Z237⟩,⟨Z1137,Z4992,Z1137,Z1137⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5691 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7294 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z465,Z4506,Z465,Z465⟩,⟨Z1396,(R Z5149 u109 109),Z1396,Z1396⟩,⟨Z2249,(R (R Z6234 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3422,(R (R Z7466 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z722,(R (R Z4774 u78 78) u87 87),Z722,Z722⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5284 u87 87),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2582,(R Z6738 u30 30),Z2582,Z2582⟩,⟨Z3645,Z7667,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3974 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,(R Z5521 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R Z7076 u16 16) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z301,(R Z4230 u87 87),Z301,Z301⟩,⟨(R (R Z1231 u87 87) u120 120),Z5019,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2136,(R (R Z5737 u103 103) u112 112),Z2136,Z2136⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7402 u16 16) u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z540 u91 91),Z4587,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1474,(R Z5194 u87 87),Z1474,Z1474⟩,⟨(R (R Z2395 u109 109) u112 112),Z6350,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3481,Z7501,Z3481,Z3481⟩⟩,⟨⟨(R Z752 u80 80),(R Z4793 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1712,(R Z5333 u112 112),Z1712,Z1712⟩,⟨Z2649,(R Z6808 u30 30),Z2649,Z2649⟩,⟨Z3713,(R Z7719 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4008 u78 78) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z4930 u87 87) u112 112),Z1076,Z1076⟩,⟨Z1967,Z5557,Z1967,Z1967⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z7134 u30 30),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4314 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5056,Z1302,Z1302⟩,⟨(R Z2185 u122 122),(R Z5794 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R (R (R Z7424 u16 16) u30 30) u80 80),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4733 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1535,Z1535⟩,⟨Z2411,Z6469,Z2411,Z2411⟩,⟨Z3538,Z7567,Z3538,Z3538⟩⟩,⟨⟨Z879,(R (R Z4815 u78 78) u103 103),Z879,Z879⟩,⟨Z1761,(R Z5382 u109 109),Z1761,Z1761⟩,⟨(R u53 Z2722 53),Z6914,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3759,Z7784,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4060,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1117,(R (R Z4955 u91 91) u103 103),Z1117,Z1117⟩,⟨Z1990,(R (R Z5655 u103 103) u109 109),Z1990,Z1990⟩,⟨(R u121 Z2943 121),(R (R Z7199 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4380 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),(R (R Z5094 u91 91) u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2220,(R (R Z6042 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3359,(R (R (R Z7445 u16 16) u30 30) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4753 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1563 32),(R (R Z5251 u87 87) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6638 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3594,Z7634,Z3594,Z3594⟩⟩,⟨⟨Z915,(R (R Z4849 u78 78) u103 103),Z915,Z915⟩,⟨Z1818,(R (R Z5424 u91 91) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z6961 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5476 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),(R Z7031 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,Z4182,Z250,Z250⟩,⟨Z1151,Z5000,Z1151,Z1151⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5716 u103 103),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7298 u16 16) u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4520 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1406 32),(R Z5157 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2271 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3428,(R (R Z7472 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4778 u78 78) u87 87),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5293 u87 87) u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2602,(R (R Z6780 u16 16) u80 80),Z2602,Z2602⟩,⟨Z3672,(R Z7674 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3980 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,Z4911,Z1018,Z1018⟩,⟨(R Z1949 u46 46),Z5527,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z7080 u16 16) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z306,(R Z4254 u91 91),Z306,Z306⟩,⟨Z1235,(R (R Z5029 u109 109) u112 112),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z5760,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3209 u122 122),(R (R Z7409 u16 16) u80 80),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4624 u109 109) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R Z5199 u87 87),Z1481,Z1481⟩,⟨(R (R Z2399 u78 78) u109 109),Z6374,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3496,(R Z7508 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4799 u78 78) u91 91),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1729,(R Z5352 u103 103),Z1729,Z1729⟩,⟨(R Z2663 u123 123),(R Z6839 u30 30),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3727,(R Z7733 u30 30),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4024 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1100 u30 30),(R Z4936 u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1971,(R Z5561 u109 109),Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z7159 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4334 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u30 30),(R Z5064 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2189,(R (R Z5817 u109 109) u112 112),Z2189,Z2189⟩,⟨Z3323,(R (R (R Z7430 u16 16) u46 46) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4737 u78 78),Z602,Z602⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5221 u87 87) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2415,(R Z6494 u30 30),Z2415,Z2415⟩,⟨Z3566,Z7575,Z3566,Z3566⟩⟩,⟨⟨Z888,(R (R Z4819 u78 78) u112 112),Z888,Z888⟩,⟨Z1765,(R (R Z5390 u109 109) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z6934 u16 16) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,Z7801,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4084,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1121,(R Z4960 u91 91),Z1121,Z1121⟩,⟨Z2001,(R Z5662 u103 103),Z2001,Z2001⟩,⟨(R u57 Z2952 57),(R Z7228 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,(R Z5107 u109 109),Z1346,Z1346⟩,⟨Z2228,(R (R Z6110 u16 16) u80 80),Z2228,Z2228⟩,⟨Z3376,(R (R (R (R Z7449 u16 16) u30 30) u46 46) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z651 u109 109),(R Z4758 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1568,(R (R (R Z5261 u87 87) u103 103) u112 112),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6657 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3614,(R Z7643 u30 30),Z3614,Z3614⟩⟩,⟨⟨Z928,(R (R Z4853 u78 78) u103 103),Z928,Z928⟩,⟨(R u4 Z1828 4),(R (R Z5443 u91 91) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z6968,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R (R Z4860 u78 78) u109 109),Z942,Z942⟩,⟨(R u4 Z1837 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6979,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z4118,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,Z4969,Z1126,Z1126⟩,⟨(R u56 Z2038 56),(R Z5672 u109 109),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3010 57),Z7242,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z450,Z4402,Z450,Z450⟩,⟨Z1358,(R Z5130 u109 109),Z1358,Z1358⟩,⟨(R Z2239 u123 123),Z6142,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3386,(R (R Z7456 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4766 u78 78),Z705,Z705⟩,⟨Z1595,(R (R Z5269 u87 87) u109 109),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7654,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z4884 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R (R Z5486 u91 91) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),(R (R Z7069 u16 16) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,(R Z4198 u87 87),Z270,Z270⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z5005 u103 103) u112 112),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u57 Z2100 57),(R Z5724 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7305 u16 16) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z512,(R Z4536 u103 103),Z512,Z512⟩,⟨Z1447,(R Z5170 u109 109),Z1447,Z1447⟩,⟨(R Z2290 u112 112),(R (R Z6322 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3452,(R (R (R Z7479 u16 16) u46 46) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z745,(R Z4785 u78 78),Z745,Z745⟩,⟨(R u65 Z1689 65),(R (R Z5316 u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),(R (R Z6785 u16 16) u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3682,(R Z7688 u30 30),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3985 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4921 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R Z5541 u103 103),Z1957,Z1957⟩,⟨(R u56 Z2871 56),Z7112,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4270 u103 103),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5036 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2169,(R Z5768 u112 112),Z2169,Z2169⟩,⟨(R Z3235 u64 64),(R (R Z7416 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4668 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,(R Z5206 u87 87),Z1495,Z1495⟩,⟨Z2404,Z6422,Z2404,Z2404⟩,⟨Z3505,(R Z7525 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5365 u103 103) u109 109),Z1743,Z1743⟩,⟨(R u56 Z2673 56),(R (R Z6886 u16 16) u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3735,(R (R Z7744 u30 30) u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4044 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,Z4943,Z1107,Z1107⟩,⟨Z1976,(R Z5570 u112 112),Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R (R Z7191 u16 16) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R (R Z4344 u91 91) u112 112),Z387,Z387⟩,⟨Z1320,(R Z5072 u87 87),Z1320,Z1320⟩,⟨Z2207,(R Z5841 u112 112),Z2207,Z2207⟩,⟨Z3339,(R (R Z7437 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z615,(R (R Z4744 u78 78) u112 112),Z615,Z615⟩,⟨(R u32 Z1556 32),(R (R Z5228 u87 87) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2421,(R (R Z6554 u30 30) u46 46),Z2421,Z2421⟩,⟨Z3575,Z7599,Z3575,Z3575⟩⟩,⟨⟨Z901,(R Z4839 u78 78),Z901,Z901⟩,⟨Z1799,(R Z5401 u112 112),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R (R Z6939 u16 16) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,Z7824,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4867 u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5459 u91 91) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7005 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z219 65),Z4126,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1132,Z4977,Z1132,Z1132⟩,⟨(R u56 Z2047 56),(R (R Z5680 u109 109) u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3014 57),Z7275,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,(R Z4470 u103 103),Z461,Z461⟩,⟨Z1367,(R (R Z5141 u103 103) u112 112),Z1367,Z1367⟩,⟨Z2243,Z6214,Z2243,Z2243⟩,⟨Z3415,(R (R Z7462 u16 16) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z719,(R (R Z4770 u78 78) u87 87),Z719,Z719⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5277 u87 87) u109 109),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2575,(R (R Z6733 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3635,Z7660,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4893 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5493 u91 91) u112 112),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z7073 u16 16) u80 80),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4218 u87 87),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z5011 u103 103),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u121 Z2123 121),(R (R Z5732 u103 103) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7398 u16 16) u80 80),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z523,Z4566,Z523,Z523⟩,⟨(R Z1471 u30 30),Z5181,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R (R (R Z6336 u16 16) u46 46) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3465,(R (R (R Z7484 u16 16) u46 46) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z749,(R Z4790 u78 78),Z749,Z749⟩,⟨(R u65 Z1700 65),(R Z5329 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R (R (R Z6789 u16 16) u46 46) u80 80),Z2635,Z2635⟩,⟨Z3707,Z7702,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3992 u78 78) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z4927 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,Z5550,Z1964,Z1964⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7128 u30 30),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5045,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5778,Z2177,Z2177⟩,⟨(R u128 Z3247 128),(R (R Z7420 u16 16) u80 80),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4692,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1499,Z1499⟩,⟨Z2408,Z6450,Z2408,Z2408⟩,⟨Z3531,Z7546,Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4811 u78 78) u91 91),Z859,Z859⟩,⟨Z1750,(R Z5374 u109 109),Z1750,Z1750⟩,⟨(R u124 Z2707 124),Z6904,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3741,(R (R Z7759 u30 30) u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4048 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,Z4950,Z1114,Z1114⟩,⟨Z1982,Z5580,Z1982,Z1982⟩,⟨(R u121 Z2940 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5088 u91 91),Z1328,Z1328⟩,⟨Z2216,(R Z5852 u112 112),Z2216,Z2216⟩,⟨Z3353,(R (R Z7441 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z637,(R Z4750 u78 78),Z637,Z637⟩,⟨(R u32 Z1560 32),(R (R Z5247 u87 87) u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6614 u46 46),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3589,(R Z7619 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z911,(R Z4843 u78 78),Z911,Z911⟩,⟨Z1815,(R Z5421 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R (R Z6943 u16 16) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3787,(R Z7838 u46 46),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4871 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z5472 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7013,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z243,Z4150,Z243,Z243⟩,⟨Z1141,Z4993,Z1141,Z1141⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5692 u112 112),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7295 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z466,Z4509,Z466,Z466⟩,⟨(R u32 Z1399 32),(R Z5150 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2266 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3424,(R (R Z7468 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z723,(R (R Z4775 u78 78) u87 87),Z723,Z723⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5285 u87 87) u109 109) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2583,Z6740,Z2583,Z2583⟩,⟨Z3647,Z7670,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3976 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4904 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5522,Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R (R Z7077 u16 16) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,(R Z4234 u87 87),Z302,Z302⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5020,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2151,(R Z5745 u103 103),Z2151,Z2151⟩,⟨(R u128 Z3198 128),(R (R Z7405 u16 16) u80 80),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z541,Z4588,Z541,Z541⟩,⟨Z1475,(R Z5196 u87 87),Z1475,Z1475⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6354,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3489,(R Z7502 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R Z753 u80 80),(R Z4794 u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1718,Z5334,Z1718,Z1718⟩,⟨Z2658,(R Z6819 u30 30),Z2658,Z2658⟩,⟨Z3719,Z7720,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4012 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1079,(R Z4931 u87 87),Z1079,Z1079⟩,⟨Z1968,Z5558,Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z7135 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4316 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1309 u30 30),(R Z5057 u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2186 u122 122),(R Z5795 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,(R (R Z7425 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4734 u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1544,(R (R (R Z5215 u87 87) u91 91) u112 112),Z1544,Z1544⟩,⟨Z2412,Z6471,Z2412,Z2412⟩,⟨Z3539,(R Z7568 u30 30),Z3539,Z3539⟩⟩,⟨⟨Z882,(R Z4816 u78 78),Z882,Z882⟩,⟨Z1762,(R Z5383 u112 112),Z1762,Z1762⟩,⟨(R u53 Z2724 53),(R (R Z6917 u16 16) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3760,(R Z7792 u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4064 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,(R Z4956 u91 91),Z1118,Z1118⟩,⟨Z1995,(R (R Z5656 u103 103) u112 112),Z1995,Z1995⟩,⟨(R u121 Z2944 121),(R (R Z7200 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4382,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),(R (R Z5095 u91 91) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2222,Z6050,Z2222,Z2222⟩,⟨Z3372,(R (R (R Z7446 u16 16) u30 30) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4754 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1564,(R Z5256 u87 87),Z1564,Z1564⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6642,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3595,Z7637,Z3595,Z3595⟩⟩,⟨⟨Z916,(R (R Z4850 u78 78) u103 103),Z916,Z916⟩,⟨(R u4 Z1822 4),(R Z5426 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6964,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4877 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R (R Z7038 u16 16) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,Z4186,Z251,Z251⟩,⟨Z1153,Z5001,Z1153,Z1153⟩,⟨Z2083,(R (R Z5717 u103 103) u109 109),Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7301 u16 16) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4524 u103 103) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1418 u60 60),(R Z5158 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2276 124),(R (R (R Z6310 u16 16) u30 30) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3430,(R (R Z7474 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4779 u78 78) u87 87),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5296 u87 87) u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2607 u122 122),(R (R Z6781 u16 16) u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3674,Z7675,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3981 u78 78) u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4913 u109 109),Z1023,Z1023⟩,⟨Z1951,Z5531,Z1951,Z1951⟩,⟨(R u53 Z2822 53),Z7087,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z307,(R Z4256 u91 91),Z307,Z307⟩,⟨(R u57 Z1239 57),(R Z5030 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2163,(R (R Z5761 u109 109) u112 112),Z2163,Z2163⟩,⟨Z3211,(R (R Z7411 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z4648 u109 109),Z546,Z546⟩,⟨Z1484,(R (R Z5200 u87 87) u109 109),Z1484,Z1484⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6386 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3498,Z7510,Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R Z4801 u78 78) u91 91),Z811,Z811⟩,⟨Z1734,Z5353,Z1734,Z1734⟩,⟨(R Z2665 u123 123),(R Z6841 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3729,(R Z7738 u30 30),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4025 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1101 u30 30),(R Z4937 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1972,(R Z5564 u109 109),Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R (R Z7173 u16 16) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4337 u91 91) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R (R Z5065 u87 87) u109 109),Z1315,Z1315⟩,⟨Z2194,(R (R Z5818 u109 109) u112 112),Z2194,Z2194⟩,⟨Z3327,(R (R Z7431 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z603,(R Z4739 u78 78),Z603,Z603⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5224 u87 87) u103 103),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2416,Z6498,Z2416,Z2416⟩,⟨Z3568,Z7576,Z3568,Z3568⟩⟩,⟨⟨Z891,(R Z4820 u78 78),Z891,Z891⟩,⟨Z1782,(R Z5391 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R (R Z6935 u16 16) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R Z7804 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4088,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,(R Z4961 u91 91),Z1122,Z1122⟩,⟨Z2003,Z5666,Z2003,Z2003⟩,⟨(R u57 Z2953 57),Z7232,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4393 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,(R Z5108 u112 112),Z1347,Z1347⟩,⟨Z2230,Z6121,Z2230,Z2230⟩,⟨Z3380,(R (R (R Z7450 u16 16) u30 30) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z4759 u78 78),Z657,Z657⟩,⟨Z1569,(R (R Z5262 u87 87) u103 103),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3615,(R Z7644 u30 30),Z3615,Z3615⟩⟩,⟨⟨Z935,(R (R Z4854 u78 78) u103 103),Z935,Z935⟩,⟨(R u4 Z1831 4),(R Z5444 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z6973,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31538 ok31538)

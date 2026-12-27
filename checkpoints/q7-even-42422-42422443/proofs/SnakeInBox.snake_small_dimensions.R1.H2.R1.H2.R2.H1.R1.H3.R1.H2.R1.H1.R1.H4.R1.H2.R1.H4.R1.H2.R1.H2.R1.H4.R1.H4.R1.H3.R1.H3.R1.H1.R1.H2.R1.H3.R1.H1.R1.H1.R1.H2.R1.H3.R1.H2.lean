import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s30458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86870479323166) (lf 882795691481890852) (lf 90117)) (node (lf 10773348927599102173188) (lf 95665833558062) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 114912724033677) (lf 1022407285298987028) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800663) (lf 8560009904213916385294) (lf 8523800663) (lf 8523800663))) (node (node (lf 7379454317793767374980) (lf 126452897726560) (lf 120960775290928) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 98964503003188) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104419007622332438) (lf 138003608764448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 7231862348601457147924) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 8053506076) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 963872583295090746) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876195) (lf 1022435875822960708) (lf 1876195) (lf 1876195)) (node (lf 3440975) (lf 7674674279463350894614) (lf 3440975) (lf 3440975))) (node (node (lf 33537319477275) (lf 6862999530218191224862) (lf 33537319477275) (lf 33537319477275)) (node (lf 13758931139) (lf 117656200904790) (lf 13758931139) (lf 13758931139)) (node (lf 2056395) (lf 999890386136907788) (lf 2056395) (lf 2056395)) (node (lf 3473789) (lf 122058541875226) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597575) (lf 98964502642693) (lf 120957419520038) (lf 1597575)) (node (lf 127005338443943) (lf 981880382721572910) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 1022407285433204758) (lf 53331750412305) (lf 53331750412305)) (node (lf 1040507) (lf 7674674275065304383502) (lf 1040507) (lf 1040507))) (node (node (lf 9887797112474236461060) (lf 8322482181) (lf 999917876880801848) (lf 9887797112474236461060)) (node (lf 8781505959233624260750) (lf 112158508154934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1022435873809694758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 855765297222090772) (lf 3260709) (lf 3260709))) (node (node (lf 84023517546404981246148614) (lf 1035940071326973980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 102263038083130) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099004218327990436) (lf 124809469689944) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293529) (lf 7969885235038023893014) (lf 3293529) (lf 3293529))) (node (node (lf 18144022421519) (lf 86869472100382) (lf 18144022421519) (lf 18144022421519)) (node (lf 963880284776317062) (lf 126452159529056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 999903580276637708) (lf 16040911023) (lf 16040911023)) (node (lf 98964972404764) (lf 6789149504627947126816) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1105927) (lf 918836587625283642) (lf 999903582021468198) (lf 1105927)) (node (lf 7046832169) (lf 1026919677798301748) (lf 7046832169) (lf 7046832169)) (node (lf 1728707) (lf 16844718106) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 999917874062229518) (lf 3260675) (lf 3260675))) (node (node (lf 96217938927759) (lf 86869740339228) (lf 120960775290940) (lf 96217938927759)) (node (lf 33538930286613) (lf 119854821228598) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 16846143536) (lf 14564384921) (lf 14564384921)) (node (lf 3522869) (lf 82466593521686) (lf 3522869) (lf 3522869))) (node (node (lf 5972893719) (lf 117656200593436) (lf 5972893719) (lf 5972893719)) (node (lf 34638576082975) (lf 112158642733132) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755045) (lf 6789068428839538032652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 1044923081459761178) (lf 3424613) (lf 3424613))) (node (node (lf 122608365592719) (lf 86869472296990) (lf 122608365592719) (lf 122608365592719)) (node (lf 14027399367) (lf 1022405085738827788) (lf 14027399367) (lf 14027399367)) (node (lf 2023669) (lf 5903633721598635327502) (lf 2023669) (lf 2023669)) (node (lf 6442680325) (lf 7969822190140798730272) (lf 6442680325) (lf 6442680325)))) (node (node (node (lf 335889) (lf 112158508154885) (lf 114354578489392) (lf 335889)) (node (lf 1400971) (lf 918833288486420532) (lf 1400971) (lf 1400971)) (node (lf 16443449493) (lf 1022407286104293408) (lf 16443449493) (lf 16443449493)) (node (lf 3162383) (lf 972858889278275604) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 98961281417244) (lf 122060556238916) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 918836585008037946) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853197) (lf 14764761148) (lf 14832853197) (lf 14832853197)) (node (lf 3309885) (lf 990879889018322966) (lf 3309885) (lf 3309885))) (node (node (lf 14564139161) (lf 126451891093532) (lf 14564139161) (lf 14564139161)) (node (lf 12752191648) (lf 125352647884878) (lf 12752191648) (lf 12752191648)) (node (lf 893027) (lf 972854491231764492) (lf 893027) (lf 893027)) (node (lf 3391859) (lf 14898561050) (lf 3391859) (lf 3391859))) (node (node (lf 10805829785) (lf 1035914784170360862) (lf 10805829785) (lf 10805829785)) (node (lf 14698520779) (lf 1130491476929937422) (lf 14698520779) (lf 14698520779)) (node (lf 2007157) (lf 855761998686928910) (lf 2007157) (lf 2007157)) (node (lf 9060728860) (lf 990899680899006496) (lf 9060728860) (lf 9060728860))))) (node (node (node (node (lf 286727) (lf 837765192095219719) (lf 990893084097576996) (lf 286727)) (node (lf 15369281699) (lf 7896044228741662457902) (lf 15369281699) (lf 15369281699)) (node (lf 936861435992506508) (lf 1022424877485293588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 7305658328797149446158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812062219) (lf 8456503303) (lf 127558247841840) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 98964503199796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653084887) (lf 124805576097828) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244315) (lf 6789149498030877360148) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 102259816349724) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 1026922976333529146) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876069) (lf 1044959921273897028) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 891795194289553430) (lf 3211601) (lf 3211601))) (node (node (lf 18143888187405) (lf 810734800788160542) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 119855089713242) (lf 15369609413) (lf 15369609413)) (node (lf 8389501029) (lf 120955674689548) (lf 8389501029) (lf 8389501029)) (node (lf 3383707) (lf 936857579513495578) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 102263641554998) (lf 7010591501604692099110) (lf 1335443)) (node (lf 1035920284480454790) (lf 95665565466670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396644407632368042000) (lf 1022424877619511318) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056379) (lf 936826793187835918) (lf 2056379) (lf 2056379))) (node (node (lf 13758505101) (lf 9060728956) (lf 936853181466918972) (lf 13758505101)) (node (lf 167129056083984) (lf 125351037091894) (lf 167129056083984) (lf 167129056083984)) (node (lf 9076798002144061472918) (lf 1044959919260631078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 120956211658772) (lf 3227943) (lf 3227943))) (node (node (lf 118207768879251) (lf 119852807864348) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998078634) (lf 1026932871938031692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563847118798886) (lf 16846143708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 990910675344359446) (lf 3440987) (lf 3440987))) (node (node (lf 34636696870935) (lf 837756397344473118) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 8456732768) (lf 1646665) (lf 1646665)) (node (lf 15973810384) (lf 999917873928011788) (lf 15973810384) (lf 15973810384)) (node (lf 3624108039) (lf 999890387479085088) (lf 3624108039) (lf 3624108039)))) (node (node (node (lf 581639) (lf 963872583899070522) (lf 122060555993126) (lf 581639)) (node (lf 15637749927) (lf 7527109350565335220276) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 138001460477978) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567))) (node (node (lf 783705509597364358) (lf 837765192095219740) (lf 990900782423916606) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 126450683084854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558312547387064394) (lf 1022424879901212728) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227961) (lf 936831191234068502) (lf 3227961) (lf 3227961))) (node (node (lf 3825475609) (lf 119854821228572) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 1035945568885194830) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 999880490532110348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424615) (lf 828753594659684378) (lf 3424615) (lf 3424615))) (node (node (lf 999903581619609742) (lf 963857189998084126) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270277) (lf 1022418279878557708) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 7010438366023221690382) (lf 2007219) (lf 2007219)) (node (lf 125351036682247) (lf 882793492458733600) (lf 125351036682247) (lf 125351036682247)))) (node (node (node (lf 598057) (lf 125351037091845) (lf 127550328635440) (lf 598057)) (node (lf 12550758563) (lf 98964502855732) (lf 12550758563) (lf 12550758563)) (node (lf 1098999269854691524) (lf 137999447097376) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293455) (lf 720657307461222420) (lf 3293455) (lf 3293455))) (node (node (lf 14026940559) (lf 1035926877187244060) (lf 999917878491414608) (lf 14026940559)) (node (lf 34638441930791) (lf 918836586887086138) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610177982622) (lf 15235530812) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195205) (lf 7305658333195195957270) (lf 3195205) (lf 3195205))) (node (node (lf 32437539397651) (lf 8456699932) (lf 32437539397651) (lf 32437539397651)) (node (lf 5570650179) (lf 8456699982) (lf 5570650179) (lf 5570650179)) (node (lf 909387) (lf 6125039685380314759180) (lf 909387) (lf 909387)) (node (lf 3375481) (lf 120958627545114) (lf 3375481) (lf 3375481))) (node (node (lf 11208532131) (lf 810743594062610478) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 124804099702798) (lf 1679437) (lf 1679437)) (node (lf 8389566565) (lf 120955808727054) (lf 8389566565) (lf 8389566565)) (node (lf 86870478733342) (lf 999907979665391648) (lf 86870478733342) (lf 86870478733342))))) (node (node (node (node (lf 286739) (lf 95665967710215) (lf 122056797028388) (lf 286739)) (node (lf 8412526037914533249156) (lf 837765196256067630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920481182758551622) (lf 124809334915092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 66528305946681) (lf 78069352497166) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624254603) (lf 125352647884805) (lf 120958627577912) (lf 13624254603)) (node (lf 105015105872015) (lf 963872580610506806) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522845) (lf 855765297221992468) (lf 3522845) (lf 3522845))) (node (node (lf 12147925139) (lf 1026922976333217820) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 8486529196882861523002) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678058756990325784612) (lf 138003609075782) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162451) (lf 122055857504278) (lf 3162451) (lf 3162451))) (node (node (lf 10477894764999764770828) (lf 810734802667208734) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687948871) (lf 1035947769384976474) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 855760899175579660) (lf 8523735143) (lf 8523735143)) (node (lf 3506559) (lf 122059749982234) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106501) (lf 119855827861558) (lf 8560118003799113007142) (lf 106501)) (node (lf 2751782949) (lf 1026916380874407982) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 124809334931478) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 1044913185855340558) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 43432789811215) (lf 837756396002066460) (lf 1044939574134423612) (lf 43432789811215)) (node (lf 12550840499) (lf 117654187327542) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 124807320944688) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522863) (lf 999903580813508628) (lf 3522863) (lf 3522863))) (node (node (lf 7895918115861830975622) (lf 8053702684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 963882478899740748) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608413863) (lf 639588116121894924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 828750296124751898) (lf 3318163) (lf 3318163))) (node (node (lf 105014166282391) (lf 837756400163045406) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047028807) (lf 126452159676518) (lf 7047028807) (lf 7047028807)) (node (lf 958515) (lf 6124985643284297842702) (lf 958515) (lf 958515)) (node (lf 5234720773) (lf 891800691847594016) (lf 5234720773) (lf 5234720773)))) (node (node (node (lf 1630343) (lf 102263642062906) (lf 891813885987192880) (lf 1630343)) (node (lf 1044936279962468516) (lf 837768493180338228) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564352149) (lf 138002668584986) (lf 14564352149) (lf 14564352149)) (node (lf 3227913) (lf 720657306387431444) (lf 3227913) (lf 3227913))) (node (node (lf 1140973581) (lf 95663954444316) (lf 999917877283455038) (lf 1140973581)) (node (lf 101716973740181) (lf 125352379449398) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350227) (lf 138003608961080) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391803) (lf 6125039690877872898070) (lf 3391803) (lf 3391803))) (node (node (lf 10805780631) (lf 126450683084828) (lf 10805780631) (lf 10805780631)) (node (lf 12819325087) (lf 119853210615886) (lf 12819325087) (lf 12819325087)) (node (lf 13282196222757233557544) (lf 7010438364923710062604) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309929) (lf 120957419438106) (lf 3309929) (lf 3309929))) (node (node (lf 53328528793625) (lf 981871588641816606) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638143177) (lf 1022431474018287628) (lf 15638143177) (lf 15638143177)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603)) (node (lf 8053293061) (lf 120957016965152) (lf 8053293061) (lf 8053293061)))) (node (node (node (lf 1384583) (lf 9060728910) (lf 120959030247472) (lf 1384583)) (node (lf 11409850508) (lf 981883681256456244) (lf 11409850508) (lf 11409850508)) (node (lf 1098999269451923604) (lf 137999447195680) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3227925) (lf 7231844334202947633172) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 102258474139676) (lf 127558248792168) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1026922976333381690) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556769360) (lf 1022425979815510078) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342661) (lf 828744798566744086) (lf 3342661) (lf 3342661))) (node (node (lf 50031738740763) (lf 6862972508620426952734) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 981902374967394390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 7010483400919983849484) (lf 614443) (lf 614443)) (node (lf 3473785) (lf 118753161871386) (lf 3473785) (lf 3473785))) (node (node (lf 12013854883) (lf 810743598894448686) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 1022431474152505358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443547829) (lf 6789122473134578204686) (lf 16443547829) (lf 16443547829)) (node (lf 963857190736281630) (lf 999913477223612448) (lf 963857190736281630) (lf 963857190736281630))))) (node (node (node (node (lf 1204357) (lf 98965106835508) (lf 122060555976740) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 95665565319214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920480632667160590) (lf 1044959918052671508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872496543863466033208) (lf 120955808907278) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1155085) (lf 126452159528965) (lf 990900782021263416) (lf 1155085)) (node (lf 1071961176664260774) (lf 102262634922038) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653068487) (lf 1022421580158320678) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 7010591491709087449108) (lf 3277089) (lf 3277089))) (node (node (lf 30238650327059) (lf 102263037575196) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558541550665754) (lf 1035930176930496570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 124809469624400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 7969849206241004863510) (lf 3178841) (lf 3178841))) (node (node (lf 1302559) (lf 86866653528094) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 125352379449440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735087) (lf 122055186415628) (lf 8523735087) (lf 8523735087)) (node (lf 86863432089605) (lf 6789140497428692369440) (lf 86863432089605) (lf 86863432089605)))) (node (node (node (lf 1155205) (lf 8053506055) (lf 120957419618342) (lf 1155205)) (node (lf 3288670245) (lf 95665968316462) (lf 3288670245) (lf 3288670245)) (node (lf 6107586579) (lf 1044959918186889238) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884832141374) (lf 999903580410855438) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 81605370651179753903570950) (lf 86867861291036) (lf 120959567183932) (lf 81605370651179753903570950)) (node (lf 12550824083) (lf 117656066375734) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 124809065988144) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260721) (lf 999913476418306068) (lf 3260721) (lf 3260721))) (node (node (lf 1253401) (lf 1026938369496236060) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 112158642536524) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 999877191997177868) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473761) (lf 936836688792256538) (lf 3473761) (lf 3473761))) (node (node (lf 122608365609119) (lf 918821193455861790) (lf 122608365609119) (lf 122608365609119)) (node (lf 5973352521) (lf 1022395190134030348) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 7010429358823966933006) (lf 811091) (lf 811091)) (node (lf 117656804573212) (lf 122056528494624) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 598023) (lf 112159246368844) (lf 1044936275599491120) (lf 598023)) (node (lf 3959775243) (lf 918833285265195060) (lf 3959775243) (lf 3959775243)) (node (lf 16443482329) (lf 16846127130) (lf 16443482329) (lf 16443482329)) (node (lf 3178765) (lf 855765297221812244) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 95665967710236) (lf 8560181070686570725444) (lf 2214731789)) (node (lf 134702322458773) (lf 126452293746742) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126021967399051474) (lf 124807857881148) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522875) (lf 7010483406417541988374) (lf 3522875) (lf 3522875))) (node (node (lf 12416393365) (lf 1035953265466703900) (lf 12416393365) (lf 12416393365)) (node (lf 12819308705) (lf 126450683084878) (lf 12819308705) (lf 12819308705)) (node (lf 15638241481) (lf 828739301008424972) (lf 15638241481) (lf 15638241481)) (node (lf 3457387) (lf 104457765781530) (lf 3457387) (lf 3457387))) (node (node (lf 10625473221738958618640) (lf 86869875097630) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5167996995) (lf 138003608600588) (lf 5167996995) (lf 5167996995)) (node (lf 1859795) (lf 747675606019424270) (lf 1859795) (lf 1859795)) (node (lf 8321728519) (lf 999903581618815008) (lf 8321728519) (lf 8321728519)))) (node (node (node (lf 1646737) (lf 119855828107354) (lf 1044942872669356080) (lf 1646737)) (node (lf 1433647) (lf 1026919677798645812) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 999887088138846228) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 119852807667740) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 963872581281824826) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401054597152) (lf 138003609010238) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260743) (lf 891795194289455126) (lf 3260743) (lf 3260743))) (node (node (lf 85232590831888008332066826) (lf 783713204634501150) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1026938371241181270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 990879888347234316) (lf 1958091) (lf 1958091)) (node (lf 3375485) (lf 882809985133166618) (lf 3375485) (lf 3375485))) (node (node (lf 55528894275619) (lf 981880382318624814) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 138003608616974) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 7674566188674247294990) (lf 8121147495) (lf 8121147495)) (node (lf 86870479306782) (lf 1044957170078908448) (lf 86870479306782) (lf 86870479306782)))))) (node (node (node (node (node (lf 155653) (lf 95661135872007) (lf 120957285302308) (lf 155653)) (node (lf 11342749859) (lf 95665967775790) (lf 11342749859) (lf 11342749859)) (node (lf 121510062301325) (lf 137998641790996) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800631) (lf 747675606690611214) (lf 8523800631) (lf 8523800631))) (node (node (lf 1138699) (lf 8322285573) (lf 122060286918704) (lf 1138699)) (node (lf 34637770743823) (lf 1026919679543509044) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610110882003) (lf 1044959918857977888) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326231) (lf 990882087907393556) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 8321941532) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 981886979791339578) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892579) (lf 124809335308356) (lf 1892579) (lf 1892579)) (node (lf 3457359) (lf 990893083158052886) (lf 3457359) (lf 3457359))) (node (node (lf 15944730714125) (lf 7527082316872943042590) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 1026940568519573594) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 76969840869388) (lf 2056363) (lf 2056363)) (node (lf 3506557) (lf 1044939574134423578) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1204363) (lf 98964502642695) (lf 122056931147814) (lf 1204363)) (node (lf 127005338427555) (lf 981880384332185646) (lf 127005338427555) (lf 127005338427555)) (node (lf 53331750395977) (lf 1022408384944848918) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 990893082621181966) (lf 1007707) (lf 1007707))) (node (node (lf 9731940491) (lf 9060712568) (lf 122060556140600) (lf 9731940491)) (node (lf 1369121227842846736) (lf 112158642372662) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8191327264458147414166) (lf 124809335062566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 882786895388966932) (lf 3309861) (lf 3309861))) (node (node (lf 84023517546408279848181766) (lf 112158239719452) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 137451705688242) (lf 102263038115898) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892455) (lf 138003609223256) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 990900779739562006) (lf 3342681) (lf 3342681))) (node (node (lf 34636831121431) (lf 86869740535838) (lf 34636831121431) (lf 34636831121431)) (node (lf 1035937878814244998) (lf 126452293746784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958121) (lf 7969876222341210996748) (lf 1958121) (lf 1958121)) (node (lf 98959536390151) (lf 7674593220167616217120) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 122887) (lf 102259816349701) (lf 990906278371524646) (lf 122887)) (node (lf 7046897705) (lf 98964100005940) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 124806918242330) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 122060555796494) (lf 3326211) (lf 3326211))) (node (node (lf 96217938911371) (lf 86869874556956) (lf 122060286918716) (lf 96217938911371)) (node (lf 31339638464533) (lf 119855089664054) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 127558583386160) (lf 119311374549144) (lf 119311374549144)) (node (lf 3408183) (lf 82467398828054) (lf 3408183) (lf 3408183))) (node (node (lf 2214797333) (lf 119853210615836) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 112158642765900) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 666609714691473420) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 936838887815544858) (lf 3457381) (lf 3457381))) (node (node (lf 855771900802154638) (lf 86869740732446) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14564270279) (lf 1022407284762116108) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 6124994650483552600078) (lf 2056437) (lf 2056437)) (node (lf 6442680327) (lf 990893083829141536) (lf 6442680327) (lf 6442680327)))) (node (node (node (lf 598033) (lf 112159246745676) (lf 118753161871408) (lf 598033)) (node (lf 11745452195) (lf 963869282075787316) (lf 11745452195) (lf 11745452195)) (node (lf 14832672917) (lf 1022408385615937568) (lf 14832672917) (lf 14832672917)) (node (lf 3211535) (lf 120956211380244) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 981883680853491740) (lf 999917877820325958) (lf 5436219409)) (node (lf 1098977826827436180) (lf 8412634134196832010298) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832845004) (lf 15235514428) (lf 14832845004) (lf 14832845004)) (node (lf 3350935) (lf 999887088273063958) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576596) (lf 126452159528988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 125352782102606) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 120955674509324) (lf 893003) (lf 893003)) (node (lf 3424627) (lf 101159096746010) (lf 3424627) (lf 3424627))) (node (node (lf 10805829777) (lf 86869741076510) (lf 10805829777) (lf 10805829777)) (node (lf 13758980235) (lf 1022408384407977998) (lf 13758980235) (lf 13758980235)) (node (lf 8389599349) (lf 882783596853805070) (lf 8389599349) (lf 8389599349)) (node (lf 783713199668314117) (lf 999906880153747488) (lf 783713199668314117) (lf 783713199668314117))))) (node (node (node (node (lf 548871) (lf 837765197262700590) (lf 999900283352317988) (lf 548871)) (node (lf 125906229436579) (lf 8043618181331607306286) (lf 125906229436579) (lf 125906229436579)) (node (lf 990906280989769868) (lf 1130511268542185492) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577781975) (lf 990883187016384526) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033385995) (lf 9060728928) (lf 855785088431390776) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 98964503232564) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 1022424878559035428) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277083) (lf 7010510426915794632724) (lf 3277083) (lf 3277083))) (node (node (lf 83417800140907063963435012) (lf 963872580610506780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289616048152) (lf 102262635233338) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 936831191234347030) (lf 3244369) (lf 3244369))) (node (node (lf 33537319477269) (lf 8412526032412612132894) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412634141899923931268) (lf 119855223930970) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 828739301277106188) (lf 7315693645) (lf 7315693645)) (node (lf 3408255) (lf 122059078811674) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 112155286749189) (lf 7674674288259443916838) (lf 1597587)) (node (lf 1035923583082487942) (lf 95665833902126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027432137) (lf 1022425977131155478) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 972855590743670798) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 918813498284261508) (lf 783713199668314140) (lf 972881979022753852) (lf 918813498284261508)) (node (lf 3691421747) (lf 8053702710) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 124806918242352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 122055723286548) (lf 3260711) (lf 3260711))) (node (node (lf 118208171548823) (lf 6443089948) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064504349) (lf 1035940071326990412) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563297027211302) (lf 127558584336488) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 999917874599100438) (lf 3473755) (lf 3473755))) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 4899528773) (lf 1035953267077333092) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 122060555780108) (lf 974965) (lf 974965)) (node (lf 9060139036) (lf 828750296124882976) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1171591) (lf 102263641866298) (lf 101159096746032) (lf 1171591)) (node (lf 12416524453) (lf 837768491972378676) (lf 12416524453) (lf 12416524453)) (node (lf 14698569923) (lf 124807723647002) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 675621311992741908) (lf 3383707) (lf 3383707))) (node (node (lf 783713206245908614) (lf 918829986595848220) (lf 999907981678657598) (lf 783713206245908614)) (node (lf 93091568007182266614972436) (lf 8053850166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1558312547387064346) (lf 1022435875017654328) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3277113) (lf 972859988789903382) (lf 3277113) (lf 3277113))) (node (node (lf 5972959257) (lf 119855089664028) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672799) (lf 117655797940302) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500738601) (lf 675616911664529420) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 91263491948570) (lf 3457383) (lf 3457383))) (node (node (lf 999903581552427150) (lf 963857190132301854) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15638012101) (lf 124803965485068) (lf 15638012101) (lf 15638012101)) (node (lf 2056439) (lf 7231799294908138962958) (lf 2056439) (lf 2056439)) (node (lf 125353386082332) (lf 891800691847692320) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 79791760605869320014184452) (lf 126450682937349) (lf 882809985133166640) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 963869284357554228) (lf 12550758539) (lf 12550758539)) (node (lf 990910679371776148) (lf 1022418281220735008) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326223) (lf 6789122476433113088020) (lf 3326223) (lf 3326223))) (node (node (lf 10805715085) (lf 98964099989532) (lf 8560262142076933308496) (lf 10805715085)) (node (lf 34638441930775) (lf 918836587021303866) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967062686) (lf 16846143548) (lf 14967062686) (lf 14967062686)) (node (lf 3227973) (lf 7674593214670058078230) (lf 3227973) (lf 3227973))) (node (node (lf 50029725442067) (lf 8456732700) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 8456732750) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 720652909414711308) (lf 909355) (lf 909355)) (node (lf 3408249) (lf 122058139172890) (lf 3408249) (lf 3408249))) (node (node (lf 11476967587) (lf 6862999539014284247086) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1022421578547707918) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566517) (lf 122055320354830) (lf 8389566517) (lf 8389566517)) (node (lf 837756401169678366) (lf 8560181050895361425440) (lf 837756401169678366) (lf 837756401169678366))))) (node (node (node (node (lf 548883) (lf 918833289090400308) (lf 999903581887250468) (lf 548883)) (node (lf 1368103) (lf 837765196524503086) (lf 1368103) (lf 1368103)) (node (lf 12322785372643846045710) (lf 138003474448404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 66527500640313) (lf 855761998687109134) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476787339) (lf 125352782102533) (lf 7674701319752812838968) (lf 11476787339)) (node (lf 131403384938639) (lf 981886979388424246) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631495) (lf 124805710217254) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178785) (lf 882786895388868628) (lf 3178785) (lf 3178785))) (node (node (lf 12147957909) (lf 1035930175722176540) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 1026922977675739194) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227987) (lf 1044917583901851670) (lf 3227987) (lf 3227987))) (node (node (lf 10478020867438799962124) (lf 810734802801426462) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98530627489893313900199942) (lf 119855089909850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 936825693676208140) (lf 7449927759) (lf 7449927759)) (node (lf 3539327) (lf 122060286918682) (lf 3539327) (lf 3539327)))) (node (node (node (lf 172037) (lf 9060483126) (lf 855775192826740774) (lf 172037)) (node (lf 3288670247) (lf 1026916381008625710) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 138003474464790) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675347516) (lf 7674701296663068655630) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 43433863553039) (lf 918821190502694940) (lf 972885277557686332) (lf 43433863553039)) (node (lf 12148170915) (lf 1026938369496236086) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 124807723647024) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7305793440084505690132) (lf 3178801) (lf 3178801))) (node (node (lf 963853893275631750) (lf 8322138140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1423171021246464028) (lf 1026932871938179148) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 131407143297191) (lf 6789041407241773760524) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 87964957016090) (lf 3375457) (lf 3375457))) (node (node (lf 122606352326807) (lf 837756400431480862) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416069) (lf 126452293894246) (lf 5436416069) (lf 5436416069)) (node (lf 974947) (lf 666610813397794830) (lf 974947) (lf 974947)) (node (lf 5234720775) (lf 936836688792387616) (lf 5234720775) (lf 5234720775)))) (node (node (node (lf 139271) (lf 102263642095674) (lf 936849882931986480) (lf 139271)) (node (lf 1400875) (lf 8486340042399976734772) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 124809065988122) (lf 14832787605) (lf 14832787605)) (node (lf 3260681) (lf 81367081893908) (lf 3260681) (lf 3260681))) (node (node (lf 2214731791) (lf 1026916379263352860) (lf 122060556189758) (lf 2214731791)) (node (lf 99517816152213) (lf 125352647884854) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350219) (lf 1044959920468590648) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440955) (lf 720658406972850198) (lf 3440955) (lf 3440955))) (node (node (lf 12416393367) (lf 8053850140) (lf 12416393367) (lf 12416393367)) (node (lf 12819226783) (lf 1035947767908483150) (lf 12819226783) (lf 12819226783)) (node (lf 15638257893) (lf 990874390789013516) (lf 15638257893) (lf 15638257893)) (node (lf 3342697) (lf 122056931065882) (lf 3342697) (lf 3342697))) (node (node (lf 53328528793617) (lf 1026907583170740254) (lf 53328528793617) (lf 53328528793617)) (node (lf 8560262142083443769540) (lf 1022435872064864268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056419) (lf 990874390923231246) (lf 2056419) (lf 2056419)) (node (lf 8053293063) (lf 122056528592928) (lf 8053293063) (lf 8053293063)))) (node (node (node (lf 1646727) (lf 981902375571374166) (lf 122058541875248) (lf 1646727)) (node (lf 1392780) (lf 8412697181293080428596) (lf 1392780) (lf 1392780)) (node (lf 1098999269854576788) (lf 1022424878290599968) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3277077) (lf 7674566191972782178324) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 112155286749212) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1035930175722340410) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193520556769312) (lf 1022435875420307518) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162439) (lf 82467399008278) (lf 3162439) (lf 3162439))) (node (node (lf 50031738707987) (lf 7527055295275178770462) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 1026938369496318038) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 7231844329804901122060) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506553) (lf 14764441626) (lf 3506553) (lf 3506553))) (node (node (lf 12013887651) (lf 837765192095285294) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 1022435872199081998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007221) (lf 720654009731645454) (lf 2007221) (lf 2007221)) (node (lf 1026907585519583262) (lf 999917875270189088) (lf 1026907585519583262) (lf 1026907585519583262))))) (node (node (node (node (lf 1138823) (lf 1035926877187244037) (lf 828753594659766310) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 95665833754670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 124804636295190) (lf 1712209) (lf 1712209)) (node (lf 13872496543862660726840) (lf 122055320535054) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9887580933094851559428) (lf 126452897906790) (lf 990906279579484216) (lf 9887580933094851559428)) (node (lf 1071952929991475342) (lf 102262903357494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 1022424878693253158) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326241) (lf 7969822183543728963604) (lf 3326241) (lf 3326241))) (node (node (lf 47832447049751) (lf 112155421147164) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550600218) (lf 1035930177198932026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1099005867797004484) (lf 138003609157712) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211609) (lf 990896381692985366) (lf 3211609) (lf 3211609))) (node (node (lf 18144022454295) (lf 981871586225602590) (lf 18144022454295) (lf 18144022454295)) (node (lf 118210990497987) (lf 125352647884896) (lf 118210990497987) (lf 118210990497987)) (node (lf 7449731119) (lf 1044912086343712780) (lf 7449731119) (lf 7449731119)) (node (lf 86870478536732) (lf 7231862355198526914592) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1220741) (lf 9060679734) (lf 122056931246118) (lf 1220741)) (node (lf 3825541157) (lf 95665968349230) (lf 3825541157) (lf 3825541157)) (node (lf 12470404365078690807826) (lf 124805307432986) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1720444884832075838) (lf 990906276760911886) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 81605370723237347941498886) (lf 1026907583170199580) (lf 1044943972181000252) (lf 81605370723237347941498886)) (node (lf 837768498751226002) (lf 117656200593462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048137830297584074776) (lf 15235514416) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3309873) (lf 999917874464882708) (lf 3309873) (lf 3309873))) (node (node (lf 1677910037) (lf 1035945568885194780) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 1026932873548824652) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 666609712409772044) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 972865486348091418) (lf 3490145) (lf 3490145))) (node (node (lf 105014031999119) (lf 918821193724297246) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047094345) (lf 1022398488668962828) (lf 7047094345) (lf 7047094345)) (node (lf 811059) (lf 7231790287708884205582) (lf 811059) (lf 811059)) (node (lf 119852807454725) (lf 828750296393383968) (lf 119852807454725) (lf 119852807454725)))) (node (node (node (lf 204805) (lf 112159246516300) (lf 104457765879856) (lf 204805)) (node (lf 1433771) (lf 918833286473154612) (lf 1433771) (lf 1433771)) (node (lf 14832836757) (lf 15235530778) (lf 14832836757) (lf 14832836757)) (node (lf 3195149) (lf 882786895388688404) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 98959670804508) (lf 7969930296323065118788) (lf 3288473613)) (node (lf 828761849185206420) (lf 8456699958) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967399051466) (lf 124808529051708) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178813) (lf 7231844335302459260950) (lf 3178813) (lf 3178813))) (node (node (lf 14563877013) (lf 125352379449372) (lf 14563877013) (lf 14563877013)) (node (lf 1564857) (lf 8053850190) (lf 1564857) (lf 1564857)) (node (lf 15638241449) (lf 76969840689164) (lf 15638241449) (lf 15638241449)) (node (lf 3285391) (lf 114354578391066) (lf 3285391) (lf 3285391))) (node (node (lf 87046200935750735069642768) (lf 1026907584781385758) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107537483) (lf 1044959917515800588) (lf 6107537483) (lf 6107537483)) (node (lf 1859763) (lf 78068547010574) (lf 1859763) (lf 1859763)) (node (lf 9060712476) (lf 7305793446681575456800) (lf 9060712476) (lf 9060712476)))) (node (node (node (lf 1384601) (lf 119855089664005) (lf 122059078811696) (lf 1384601)) (node (lf 34637904994343) (lf 1035926877187604532) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419557713788998) (lf 124809335013408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 8560009907512451268628) (lf 3211543) (lf 3211543))) (node (node (lf 5570256915) (lf 6442893340) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 8412679170193105797178) (lf 31339772813337) (lf 31339772813337)) (node (lf 827491) (lf 1044959920871243838) (lf 827491) (lf 827491)) (node (lf 3342663) (lf 1044917583901753366) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897410068490) (lf 783713204902936606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940559313576148996) (lf 1035945570495938646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958059) (lf 999887087601975308) (lf 1958059) (lf 1958059)) (node (lf 3391869) (lf 936853181466918938) (lf 3391869) (lf 3391869))) (node (node (lf 10773132748219717271556) (lf 95663954509870) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 112713566560397) (lf 1044959917650018318) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7969714093854136991758) (lf 8121147479) (lf 8121147479)) (node (lf 86869874556933) (lf 6789149506826970382372) (lf 86869874556933) (lf 86869874556933)))))) (node (node (node (node (node (lf 90119) (lf 95666571755566) (lf 1044925280483147812) (lf 90119)) (node (lf 99517145063587) (lf 7527109347266800336942) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793800333) (lf 1022418280415428628) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 6789149494732342476814) (lf 7986798679) (lf 7986798679))) (node (node (lf 1006739467) (lf 8322285575) (lf 14899970096) (lf 1006739467)) (node (lf 34637770711055) (lf 1035926878798266420) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 1022408385884373028) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162395) (lf 999889287162134548) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 8456159260) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 981886981670387770) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859779) (lf 124809469526084) (lf 1859779) (lf 1859779)) (node (lf 3490127) (lf 855766396733718550) (lf 3490127) (lf 3490127))) (node (node (lf 33537051025429) (lf 810734799580200990) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963909) (lf 1035947767908532314) (lf 13758963909) (lf 13758963909)) (node (lf 1663147) (lf 855760899175481356) (lf 1663147) (lf 1663147)) (node (lf 3539325) (lf 936856480001851418) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335435) (lf 102258474139653) (lf 1044926379994775590) (lf 1335435)) (node (lf 783718705347707014) (lf 981880384600621102) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 53331750395921) (lf 124804636475414) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 999900281875922958) (lf 1007675) (lf 1007675))) (node (node (lf 112709673787531) (lf 8456699909) (lf 882809985133166652) (lf 112709673787531)) (node (lf 167129056133136) (lf 117653516173366) (lf 167129056133136) (lf 167129056133136)) (node (lf 9076798002144061571222) (lf 124809469280294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 936830091722719252) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 112158508154908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 137451705688234) (lf 963882476215320652) (lf 137451705688234) (lf 137451705688234)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 999907978994302998) (lf 3359067) (lf 3359067))) (node (node (lf 34636831121423) (lf 86869874753566) (lf 34636831121423) (lf 34636831121423)) (node (lf 8486466154191170060422) (lf 8322482272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958097) (lf 8560172032700990390284) (lf 1958097) (lf 1958097)) (node (lf 98965106622492) (lf 7969741125347505913888) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 188423) (lf 102259816349703) (lf 990910676418101286) (lf 188423)) (node (lf 11342766245) (lf 98964368441396) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 15234203674) (lf 14698602707) (lf 14698602707)) (node (lf 3416479) (lf 5903633724897170210836) (lf 3416479) (lf 3416479))) (node (node (lf 6420178585566483398790) (lf 810743593928343580) (lf 14899970108) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 119855223881782) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 124806918275128) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 855766396733440022) (lf 3424567) (lf 3424567))) (node (node (lf 3825410069) (lf 1026940568519524380) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705567) (lf 117654187327566) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 122056796831770) (lf 3359079) (lf 3359079))) (node (node (lf 999887088878010510) (lf 86869874950174) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15638012103) (lf 1022408384273760268) (lf 15638012103) (lf 15638012103)) (node (lf 2007267) (lf 675618012652552206) (lf 2007267) (lf 2007267)) (node (lf 9060483100) (lf 999900283083882528) (lf 9060483100) (lf 9060483100)))) (node (node (node (lf 335897) (lf 112159246762060) (lf 14764441648) (lf 335897)) (node (lf 12550791339) (lf 98964100202548) (lf 12550791339) (lf 12550791339)) (node (lf 16443482261) (lf 1130494776672829472) (lf 16443482261) (lf 16443482261)) (node (lf 3244303) (lf 122055723008020) (lf 3244303) (lf 3244303))) (node (node (lf 9731956877) (lf 98962489376796) (lf 8560262136579375169606) (lf 9731956877)) (node (lf 1098979476296204436) (lf 8486421110491804434490) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245099679) (lf 14764957756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 126452293746716) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 126452159529038) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 122055186137100) (lf 892971) (lf 892971)) (node (lf 3473779) (lf 855785088431357978) (lf 3473779) (lf 3473779))) (node (node (lf 88521290481808) (lf 86869875294238) (lf 88521290481808) (lf 88521290481808)) (node (lf 14698504387) (lf 124804099604494) (lf 14698504387) (lf 14698504387)) (node (lf 8121131109) (lf 936826793187557390) (lf 8121131109) (lf 8121131109)) (node (lf 783713205641134110) (lf 8560172043696106668064) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 155659) (lf 981880385338818606) (lf 8560118002699601379364) (lf 155659)) (node (lf 12148088997) (lf 837765194645454894) (lf 12148088997) (lf 12148088997)) (node (lf 990904631520952460) (lf 1022425976996937748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577773782) (lf 999890386271125518) (lf 16577773782) (lf 16577773782))) (node (node (lf 9597722763) (lf 1035953267681312868) (lf 936849882932019256) (lf 9597722763)) (node (lf 96218744414351) (lf 918836583665713206) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 1022431475628900388) (lf 135804250415303) (lf 135804250415303)) (node (lf 3391773) (lf 828743699055116308) (lf 3391773) (lf 3391773))) (node (node (lf 10182728842672787832836) (lf 981886979388424220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622761) (lf 102262903668794) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280644) (lf 124809335324742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 972859988790181910) (lf 3260753) (lf 3260753))) (node (node (lf 33537319477261) (lf 8486313008707584557086) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 1026940570130219098) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 7231952416195958210572) (lf 8389501005) (lf 8389501005)) (node (lf 3441023) (lf 972891874627551258) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 5234933767) (lf 7969822193439333613606) (lf 1597603)) (node (lf 1035923583015338118) (lf 95665968119854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432081) (lf 1022431474689376278) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347516) (lf 120955809005582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1171471) (lf 810734797835190300) (lf 120959030247484) (lf 1171471)) (node (lf 3959857203) (lf 8322138166) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 15234203696) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 1044916484390223892) (lf 3309863) (lf 3309863))) (node (node (lf 118208171532435) (lf 125351037091868) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860085) (lf 963882476886474828) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805324288199) (lf 5903597691702104670220) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 122060555862038) (lf 3490139) (lf 3490139))) (node (node (lf 34636696838159) (lf 837756398552432670) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 125352782266468) (lf 5436416071) (lf 5436416071)) (node (lf 958563) (lf 5903624714399380570126) (lf 958563) (lf 958563)) (node (lf 102263641554972) (lf 87964957147168) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1237127) (lf 1026922976333217799) (lf 855785088431358000) (lf 1237127)) (node (lf 15637749925) (lf 7896044232040197341236) (lf 15637749925) (lf 15637749925)) (node (lf 14698569875) (lf 124807857881114) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7010438369321756573716) (lf 3178761) (lf 3178761))) (node (node (lf 783713206178758790) (lf 95662746484764) (lf 990906279982137406) (lf 783713206178758790)) (node (lf 93091568025196665124454420) (lf 8322285622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558312547386998810) (lf 124809335210040) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309881) (lf 120956345597974) (lf 3309881) (lf 3309881))) (node (node (lf 5973155865) (lf 119855223881756) (lf 5973155865) (lf 5973155865)) (node (lf 69823216607263) (lf 117656066375758) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282128667113555558440) (lf 5903633720499123699724) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539303) (lf 855775192826560538) (lf 3539303) (lf 3539303))) (node (node (lf 1318945) (lf 981871586628550686) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 137998105018380) (lf 14564335817) (lf 14564335817)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651)) (node (lf 126450682527749) (lf 936836688792485920) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 1187975) (lf 9060712526) (lf 891817184522125360) (lf 1187975)) (node (lf 11476967565) (lf 963869284625989684) (lf 11476967565) (lf 11476967565)) (node (lf 1098999269854691476) (lf 1130504672277626912) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3178773) (lf 720657308266528788) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 98964368424988) (lf 122060556337232) (lf 14026940557)) (node (lf 31339772698647) (lf 963872580610670650) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967029918) (lf 127558583386172) (lf 14967029918) (lf 14967029918)) (node (lf 3260741) (lf 990883187553255446) (lf 3260741) (lf 3260741))) (node (node (lf 32437539397643) (lf 6641611579735509680158) (lf 32437539397643) (lf 32437539397643)) (node (lf 13624729795) (lf 981902372954128470) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 6789122472035066576908) (lf 811083) (lf 811083)) (node (lf 3424633) (lf 104457765879834) (lf 3424633) (lf 3424633))) (node (node (lf 12013838499) (lf 810743596881182766) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 1022424877082640398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852564533) (lf 6125039686479826386958) (lf 7852564533) (lf 7852564533)) (node (lf 918821194462494750) (lf 7969930276531855818784) (lf 918821194462494750) (lf 918821194462494750))))) (node (node (node (node (lf 548899) (lf 98961281417221) (lf 7674728330355460833316) (lf 548899)) (node (lf 30239724199971) (lf 837765196658720814) (lf 30239724199971) (lf 30239724199971)) (node (lf 12322920481182758551566) (lf 124809469132820) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13872496543863466164312) (lf 936826793187737614) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13624270987) (lf 125352782102535) (lf 990896383974686776) (lf 13624270987)) (node (lf 131404458745999) (lf 102261024309302) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631447) (lf 1022418281623388198) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211553) (lf 936830091722620948) (lf 3211553) (lf 3211553))) (node (node (lf 810731505810817156) (lf 102262634922012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1026922977944174650) (lf 34638710399003) (lf 34638710399003)) (node (lf 134705812644037) (lf 1022435876628267088) (lf 134705812644037) (lf 134705812644037)) (node (lf 3342675) (lf 7231979443291280621590) (lf 3342675) (lf 3342675))) (node (node (lf 10478020865789331144716) (lf 837756396002263070) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 119855224127578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 972854491232043020) (lf 7449927727) (lf 7449927727)) (node (lf 8926117895) (lf 14899970074) (lf 8926117895) (lf 8926117895)))) (node (node (node (lf 303109) (lf 125351036895237) (lf 936839987327369254) (lf 303109)) (node (lf 3825541159) (lf 1035923580263383086) (lf 3825541159) (lf 3825541159)) (node (lf 5839151171) (lf 124809469149206) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884832141422) (lf 7969849201842958352398) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 43433863667727) (lf 86866653331484) (lf 120959432949820) (lf 43433863667727)) (node (lf 12148170899) (lf 1035945568885194806) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 124807857881136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 999906879348441108) (lf 3211569) (lf 3211569))) (node (node (lf 963857191877664902) (lf 8456355868) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1423205656064114716) (lf 112158239883340) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 135805189808295) (lf 639588116927201292) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 855771894291628058) (lf 3408225) (lf 3408225))) (node (node (lf 105014166282383) (lf 837756400565698590) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286981) (lf 126452293927014) (lf 5973286981) (lf 5973286981)) (node (lf 974931) (lf 6789068429939049660430) (lf 974931) (lf 974931)) (node (lf 9060335644) (lf 972865486348222496) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 204807) (lf 102263037575175) (lf 120958627545136) (lf 204807)) (node (lf 3959808043) (lf 837768494790950964) (lf 3959808043) (lf 3959808043)) (node (lf 14161584277) (lf 138003205521434) (lf 14161584277) (lf 14161584277)) (node (lf 3293449) (lf 828743699054936084) (lf 3293449) (lf 3293449))) (node (node (lf 3288473615) (lf 95665565057052) (lf 1044956072580546622) (lf 3288473615)) (node (lf 101716973625493) (lf 125352782102582) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439179) (lf 124807320944700) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473723) (lf 6789122477532624715798) (lf 3473723) (lf 3473723))) (node (node (lf 14563877015) (lf 8322285596) (lf 14563877015) (lf 14563877015)) (node (lf 105015911243935) (lf 119855089664078) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 720652908340920332) (lf 15638257865) (lf 15638257865)) (node (lf 3359083) (lf 101158828245018) (lf 3359083) (lf 3359083))) (node (node (lf 53328528777241) (lf 1035914782559698974) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 124809334849548) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 999881590177972238) (lf 2056403) (lf 2056403)) (node (lf 9060679708) (lf 1044923081459990560) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 1253521) (lf 117656804884566) (lf 891820483057057840) (lf 1253521)) (node (lf 11409850508) (lf 981883682867068980) (lf 11409850508) (lf 11409850508)) (node (lf 1761367) (lf 1022425977802244128) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 7969714097152671875092) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 5234933788) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 102262635085882) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556703776) (lf 124809335259198) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211591) (lf 855766396733620246) (lf 3211591) (lf 3211591))) (node (node (lf 50031738707979) (lf 783713201815928862) (lf 50031738707979) (lf 50031738707979)) (node (lf 55530505150531) (lf 1035945568885276758) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958115) (lf 7674566187574735667212) (lf 1958115) (lf 1958115)) (node (lf 3187075) (lf 14898659354) (lf 3187075) (lf 3187075))) (node (node (lf 8338730055520019054755) (lf 918829986595913774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 124809334865934) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023543) (lf 7010483402019495477262) (lf 2023543) (lf 2023543)) (node (lf 1035914784774340638) (lf 122060555943968) (lf 1035914784774340638) (lf 1035914784774340638))))) (node (node (node (node (lf 1204359) (lf 98965107179572) (lf 91263492030502) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 95665967972398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 1022405086409916438) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496542763149099064) (lf 828740400788733966) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 81000833945388945089052676) (lf 126452293746693) (lf 999913478834225208) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 102263037575222) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804653068439) (lf 1022425978204897318) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 990893083023835156) (lf 3195173) (lf 3195173))) (node (node (lf 84022336846697872777953286) (lf 112156629106716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 1035930177333149754) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1099005867797004452) (lf 1044959922079203408) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227993) (lf 999903580947726358) (lf 3227993) (lf 3227993))) (node (node (lf 18144022454287) (lf 86867861487646) (lf 18144022454287) (lf 18144022454287)) (node (lf 127008023060679) (lf 125352782102624) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958119) (lf 7231979437793722482700) (lf 1958119) (lf 1958119)) (node (lf 95666437472284) (lf 999889287967440928) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1351813) (lf 9060712502) (lf 7674701309857208188966) (lf 1351813)) (node (lf 7046766629) (lf 837768490630168628) (lf 7046766629) (lf 7046766629)) (node (lf 1761491) (lf 124805575901210) (lf 1761491) (lf 1761491)) (node (lf 14093884496544902529086) (lf 999913476015652878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590043142) (lf 1035914782559158300) (lf 120960238354492) (lf 81605370723245044590043142)) (node (lf 1482805) (lf 119853210615862) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987383320) (lf 16846127152) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326257) (lf 122060555845652) (lf 3326257) (lf 3326257))) (node (node (lf 2214797335) (lf 117655797940252) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148511) (lf 1035940072803582028) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 120957016735770) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 918821193858514974) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047159881) (lf 1022399588180606988) (lf 7047159881) (lf 7047159881)) (node (lf 679987) (lf 999880490666328078) (lf 679987) (lf 679987)) (node (lf 119852807454727) (lf 7231952427191074488352) (lf 119852807454727) (lf 119852807454727)))) (node (node (node (lf 598021) (lf 1026932871938015237) (lf 107756703416368) (lf 598021)) (node (lf 1400995) (lf 918833288083767348) (lf 1400995) (lf 1400995)) (node (lf 16443449541) (lf 16846143514) (lf 16443449541) (lf 16443449541)) (node (lf 3244301) (lf 891794094777647124) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 837768490630152220) (lf 8560226106682844512324) (lf 5435957261)) (node (lf 1098979476296319140) (lf 8456732726) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820241098) (lf 138002668585020) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195197) (lf 7674566193072293806102) (lf 3195197) (lf 3195197))) (node (node (lf 12416458905) (lf 125352647884828) (lf 12416458905) (lf 12416458905)) (node (lf 1564833) (lf 8322285646) (lf 1564833) (lf 1564833)) (node (lf 1049465172316979368) (lf 855760899175301132) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3482023) (lf 118753161773082) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884619280) (lf 1026907584915603486) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 1728691) (lf 828740400520052750) (lf 1728691) (lf 1728691)) (node (lf 8455946245) (lf 7674728328156437577760) (lf 8455946245) (lf 8455946245)))) (node (node (node (lf 1646745) (lf 125351037239301) (lf 120960238354480) (lf 1646745)) (node (lf 26941189316623) (lf 98964100350004) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788950) (lf 138003474546720) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227927) (lf 738671705970737172) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 125351036895260) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 963872582892437562) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1022425980218163268) (lf 843875) (lf 843875)) (node (lf 3457357) (lf 828744798835245078) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236565) (lf 783713205037154334) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512800755716) (lf 117656066654294) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859787) (lf 6789149493632830849036) (lf 1859787) (lf 1859787)) (node (lf 3416479) (lf 972881979022753818) (lf 3416479) (lf 3416479))) (node (node (lf 10773348921001831055364) (lf 1026916379263418414) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793849485) (lf 124804502077460) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 990879888481452046) (lf 8121147447) (lf 8121147447)) (node (lf 86870345105438) (lf 828752495148138532) (lf 86870345105438) (lf 86870345105438)))))) (node (node (node (node (node (lf 155655) (lf 837765192095219717) (lf 7010591500505180471332) (lf 155655)) (node (lf 12148056227) (lf 837765193437495342) (lf 12148056227) (lf 12148056227)) (node (lf 990906280989769924) (lf 124804502355988) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798647) (lf 747675607495917582) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812045835) (lf 9060712544) (lf 127558113624112) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 98964368982068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 1022418281489170468) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 747678905225494548) (lf 3195163) (lf 3195163))) (node (node (lf 945853788350218387) (lf 918836583665713180) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11511025036863824265240) (lf 981886981804605498) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 138003609059396) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 882787994900594710) (lf 3178833) (lf 3178833))) (node (node (lf 33537051025421) (lf 8043591150937750011934) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369576645) (lf 119854821277786) (lf 15369576645) (lf 15369576645)) (node (lf 1126030763894587562) (lf 936825693676109836) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3359103) (lf 972885277557686298) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597579) (lf 102258474139655) (lf 828753594928267302) (lf 1597579)) (node (lf 8486285992611741450374) (lf 981880384734838830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396576851988690042896) (lf 124804636573718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056411) (lf 855761998687207438) (lf 2056411) (lf 2056411))) (node (node (lf 13758472331) (lf 8456699911) (lf 891817184522125372) (lf 13758472331)) (node (lf 1369121227842846736) (lf 6443089974) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076770979996205891734) (lf 138003608813606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 972858889278554132) (lf 3211559) (lf 3211559))) (node (node (lf 87421443301523) (lf 112158642372636) (lf 87421443301523) (lf 87421443301523)) (node (lf 137451504287914) (lf 112156629123148) (lf 137451504287914) (lf 137451504287914)) (node (lf 108203214782563847118798918) (lf 15235530972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 990906277297782806) (lf 3391835) (lf 3391835))) (node (node (lf 17044242358287) (lf 7527109338470707314718) (lf 17044242358287) (lf 17044242358287)) (node (lf 1035945575395639430) (lf 8456700000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908945) (lf 999907978323214348) (lf 1908945) (lf 1908945)) (node (lf 3624108037) (lf 990883188224344096) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 319495) (lf 102263641718842) (lf 999917875672842278) (lf 319495)) (node (lf 12416524455) (lf 98964502659124) (lf 12416524455) (lf 12416524455)) (node (lf 14430134467) (lf 16844816410) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795))) (node (node (lf 711647915559436422) (lf 95661135872028) (lf 999906882167013438) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 125351037239350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 138001057808440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522871) (lf 882787994900316182) (lf 3522871) (lf 3522871))) (node (node (lf 5972893717) (lf 1035947767908483100) (lf 5972893717) (lf 5972893717)) (node (lf 34638307647519) (lf 1026938369496236110) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500754985) (lf 990873291277369356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 91262686642202) (lf 3408231) (lf 3408231))) (node (node (lf 999903581619609750) (lf 963857188119035934) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14027399365) (lf 124803965386764) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 675618013457858574) (lf 2007251) (lf 2007251)) (node (lf 125351036682245) (lf 855771894291857440) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 598041) (lf 9060483150) (lf 14898659376) (lf 598041)) (node (lf 11745452171) (lf 98964368638004) (lf 11745452171) (lf 11745452171)) (node (lf 16443285653) (lf 124805307564064) (lf 16443285653) (lf 16443285653)) (node (lf 3260687) (lf 1044916484389945364) (lf 3260687) (lf 3260687))) (node (node (lf 10805715087) (lf 1026919677798285340) (lf 122060556255302) (lf 10805715087)) (node (lf 34638441930803) (lf 918836586618650682) (lf 34638441930803) (lf 34638441930803)) (node (lf 14967062742) (lf 16846127164) (lf 14967062742) (lf 14967062742)) (node (lf 3178821) (lf 747680005542428694) (lf 3178821) (lf 3178821))) (node (node (lf 50029859676187) (lf 8322482204) (lf 50029859676187) (lf 50029859676187)) (node (lf 5570601027) (lf 8322482254) (lf 5570601027) (lf 5570601027)) (node (lf 909411) (lf 1044912086343434252) (lf 909411) (lf 909411)) (node (lf 3252619) (lf 936849882931986458) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 86869875327006) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 1022418280012775438) (lf 14698504331) (lf 14698504331)) (node (lf 8121131061) (lf 972855590743392270) (lf 8121131061) (lf 8121131061)) (node (lf 810734803405406238) (lf 990900780410650656) (lf 810734803405406238) (lf 810734803405406238))))) (node (node (node (node (lf 286731) (lf 95666572329006) (lf 855774093315112996) (lf 286731)) (node (lf 15369412773) (lf 8412553062806469427246) (lf 15369412773) (lf 15369412773)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528306077753) (lf 828740400520232974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 125352379449349) (lf 972878680487854136) (lf 11476770955)) (node (lf 105015105904783) (lf 102259816349750) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441649815) (lf 124809335046180) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490077) (lf 81367887380500) (lf 3490077) (lf 3490077))) (node (node (lf 10182836929063844724740) (lf 102261024309276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 102263037886522) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280612) (lf 124809469542470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342673) (lf 120956345876502) (lf 3342673) (lf 3342673))) (node (node (lf 33537050976269) (lf 810734802398773278) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 1026940570264436826) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 990893082486964236) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 120960238354458) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7158066364012550996100) (lf 9060335670) (lf 990893084231794726) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026916380605972526) (lf 1384489) (lf 1384489)) (node (lf 114912656949392) (lf 1022435872735952918) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436586065756220) (lf 122055320633358) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 25840603766799) (lf 86865042718748) (lf 122058541875260) (lf 25840603766799)) (node (lf 3959873587) (lf 8456355894) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 16844816432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457327) (lf 7231979442191768993812) (lf 3457327) (lf 3457327))) (node (node (lf 711652314142883974) (lf 126450682937372) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860061) (lf 963882478765523020) (lf 68723570860061) (lf 68723570860061)) (node (lf 135805324288167) (lf 6124958620587021942796) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 87964151709722) (lf 3539291) (lf 3539291))) (node (node (lf 88521357582479) (lf 8412553054010376405022) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286983) (lf 125352782299236) (lf 5973286983) (lf 5973286983)) (node (lf 958547) (lf 6051198666989325418510) (lf 958547) (lf 958547)) (node (lf 112159246352412) (lf 882793492458635296) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 1368199) (lf 1026922978682372154) (lf 882806686598234160) (lf 1368199)) (node (lf 15637881001) (lf 8043618184630142189620) (lf 15637881001) (lf 15637881001)) (node (lf 14832836819) (lf 124808529051674) (lf 14832836819) (lf 14832836819)) (node (lf 3211529) (lf 7969669061156398088212) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 981880382318559260) (lf 999913479236878398) (lf 1187857)) (node (lf 101716973740197) (lf 8456503350) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388194831515674) (lf 138003474743352) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359035) (lf 122055857225750) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 125351037239324) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 117656200593486) (lf 12819325103) (lf 12819325103)) (node (lf 13282196222757367775272) (lf 675616913946230796) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3228009) (lf 936839987327189018) (lf 3228009) (lf 3228009))) (node (node (lf 53328528793629) (lf 981871588507598878) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638077641) (lf 1022424876948422668) (lf 15638077641) (lf 15638077641)) (node (lf 2023635) (lf 7674521152677973508110) (lf 2023635) (lf 2023635)) (node (lf 126452897726492) (lf 972865486348320800) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1253511) (lf 8456355847) (lf 936853181466918960) (lf 1253511)) (node (lf 1392804) (lf 963869284760207412) (lf 1392804) (lf 1392804)) (node (lf 1098997070428668052) (lf 124805307662368) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3195157) (lf 7010483405318030360596) (lf 3195157) (lf 3195157))) (node (node (lf 14027071633) (lf 98964502642716) (lf 122060556402776) (lf 14027071633)) (node (lf 34638307581975) (lf 102261024473146) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 1022424880303865918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293509) (lf 999890386807996438) (lf 3293509) (lf 3293509))) (node (node (lf 50031738724379) (lf 783713200205316126) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 981902374564741206) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 720652910220017676) (lf 811051) (lf 811051)) (node (lf 3449251) (lf 114354578489370) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 810743598760230958) (lf 11476983971) (lf 11476983971)) (node (lf 12248998395249496195084) (lf 1022425976594284558) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007269) (lf 720654008926339086) (lf 2007269) (lf 2007269)) (node (lf 86870478929950) (lf 990906277968871456) (lf 86870478929950) (lf 86870478929950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98961281417223) (lf 7969876235535350530084) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 918829989817319470) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758518798) (lf 138003608666132) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13872496543863466164280) (lf 972855590743572494) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 909820592747806859) (lf 126451891093509) (lf 999903583229427768) (lf 909820592747806859)) (node (lf 855780147877691534) (lf 1026922976333217846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 124805710315558) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244321) (lf 828743699323617300) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 102262903357468) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1026922978078392378) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 124809335406672) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424599) (lf 7674701301061115166742) (lf 3424599) (lf 3424599))) (node (node (lf 10478020867438799912972) (lf 918821190502891550) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821732469624815622) (lf 119855224160346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 120955674787852) (lf 8523735119) (lf 8523735119)) (node (lf 8926511111) (lf 738678303040503840) (lf 8926511111) (lf 8926511111)))) (node (node (node (lf 565253) (lf 125351036895239) (lf 972868784883204134) (lf 565253)) (node (lf 7046766631) (lf 95665834098734) (lf 7046766631) (lf 7046766631)) (node (lf 6107586627) (lf 138003608682518) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529086) (lf 990896381156114446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81604190059559036492267526) (lf 963857187447488540) (lf 1044942872669356092) (lf 81604190059559036492267526)) (node (lf 12550824099) (lf 117655797940278) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 124808529051696) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244337) (lf 999907978860085268) (lf 3244337) (lf 3244337))) (node (node (lf 963857191810515078) (lf 117654187327516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1423205656064065564) (lf 112158508318796) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 9076870068535266394310) (lf 7010402336126691033100) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 882793492458504218) (lf 3440993) (lf 3440993))) (node (node (lf 122606352326799) (lf 918821190637289502) (lf 122606352326799) (lf 122606352326799)) (node (lf 7047028805) (lf 8456732792) (lf 7047028805) (lf 7047028805)) (node (lf 974899) (lf 666610814203101198) (lf 974899) (lf 974899)) (node (lf 117653515763719) (lf 120957016866848) (lf 117653515763719) (lf 117653515763719)))) (node (node (node (lf 335879) (lf 102263642112058) (lf 122058139172912) (lf 335879)) (node (lf 3959775267) (lf 837768495193604148) (lf 3959775267) (lf 3959775267)) (node (lf 14832836805) (lf 15235514394) (lf 14832836805) (lf 14832836805)) (node (lf 3326217) (lf 81367887200276) (lf 3326217) (lf 3326217))) (node (node (lf 5435957263) (lf 95665833492508) (lf 1044957172092174398) (lf 5435957263)) (node (lf 134702591025317) (lf 126452159529014) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 124807723647036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 720658407778156566) (lf 3506491) (lf 3506491))) (node (node (lf 10805780629) (lf 8456503324) (lf 10805780629) (lf 10805780629)) (node (lf 105015844126878) (lf 125351037239374) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257833) (lf 76969035382796) (lf 15638257833) (lf 15638257833)) (node (lf 3391851) (lf 4026925082) (lf 3391851) (lf 3391851))) (node (node (lf 53328528777233) (lf 86869740879902) (lf 53328528777233) (lf 53328528777233)) (node (lf 5302231115) (lf 124809469067276) (lf 5302231115) (lf 5302231115)) (node (lf 2056371) (lf 720654007852548110) (lf 2056371) (lf 2056371)) (node (lf 8321728517) (lf 990896382364074016) (lf 8321728517) (lf 8321728517)))) (node (node (node (lf 1384593) (lf 1026940568519524359) (lf 972885277557686320) (lf 1384593)) (node (lf 1343628) (lf 981883683135504436) (lf 1343628) (lf 1343628)) (node (lf 48934106587159) (lf 1022431475360464928) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326229) (lf 990879888884105236) (lf 3326229) (lf 3326229))) (node (node (lf 1812127763) (lf 117653515976732) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 102262903521338) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 138003474792510) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 882787994900496406) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 783713203023888414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953832472922519257092) (lf 117656200675414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056431) (lf 7969714092754625363980) (lf 2056431) (lf 2056431)) (node (lf 3219847) (lf 127550328635418) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 95662746550318) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 124809469083662) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 7231844330904412749838) (lf 8523817079) (lf 8523817079)) (node (lf 86870479274014) (lf 1044956070567280672) (lf 86870479274014) (lf 86870479274014))))) (node (node (node (node (lf 1335431) (lf 98965107212340) (lf 891803990382477350) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 963865986225324078) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412361) (lf 1130491477466808342) (lf 53331750412361) (lf 53331750412361)) (node (lf 1024123) (lf 7010591488410552565774) (lf 1024123) (lf 1024123))) (node (node (lf 9887797105876965343236) (lf 126452293746695) (lf 990910677626060856) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 112156629106742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1022431475763118118) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 999900282278576148) (lf 3227941) (lf 3227941))) (node (node (lf 84023517438318590189256710) (lf 1026932871938015260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124557991190806554) (lf 102262903865402) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003056068993060733092) (lf 124809335472216) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277145) (lf 7305793441184017317910) (lf 3277145) (lf 3277145))) (node (node (lf 34636831121435) (lf 1026907583170396190) (lf 34636831121435) (lf 34636831121435)) (node (lf 127008023044291) (lf 126451891093600) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958063) (lf 990896381021896716) (lf 1958063) (lf 1958063)) (node (lf 95666571690012) (lf 747685502295261216) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1613957) (lf 8456159239) (lf 990896382766727206) (lf 1613957)) (node (lf 3825606697) (lf 98962489393204) (lf 3825606697) (lf 3825606697)) (node (lf 1794259) (lf 15234105370) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 990910674807488526) (lf 3195139) (lf 3195139))) (node (node (lf 87420906365067) (lf 86869471903772) (lf 122059749982268) (lf 87420906365067)) (node (lf 33538930286629) (lf 1026940568519524406) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 15235530800) (lf 14564384969) (lf 14564384969)) (node (lf 3424565) (lf 720658405899059222) (lf 3424565) (lf 3424565))) (node (node (lf 3825410071) (lf 117656066375708) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 112158508515404) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 122056528363546) (lf 3375461) (lf 3375461))) (node (node (lf 122608365592727) (lf 1026907583170592798) (lf 122608365592727) (lf 122608365592727)) (node (lf 13490512069) (lf 124803965206540) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 675618011176157198) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 119855827861532) (lf 7674674284960909033504) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 204817) (lf 1035940073541779532) (lf 108856349261872) (lf 204817)) (node (lf 1532075) (lf 918833288352202804) (lf 1532075) (lf 1532075)) (node (lf 14564237461) (lf 127558583386138) (lf 14564237461) (lf 14564237461)) (node (lf 3260685) (lf 936830091722440724) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 918833285130780700) (lf 8560262135479863541828) (lf 3288604689)) (node (lf 1098979476296319124) (lf 918836583800078394) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126021967331868874) (lf 138003205521468) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244349) (lf 7969714098252183502870) (lf 3244349) (lf 3244349))) (node (node (lf 14563942553) (lf 125352782102556) (lf 14563942553) (lf 14563942553)) (node (lf 1515681) (lf 8456503374) (lf 1515681) (lf 1515681)) (node (lf 909421) (lf 936825693675929612) (lf 909421) (lf 909421)) (node (lf 3359091) (lf 14764343322) (lf 3359091) (lf 3359091))) (node (node (lf 10625756950164750401552) (lf 1035914784036143134) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980291) (lf 1022405085873045518) (lf 13758980291) (lf 13758980291)) (node (lf 9224480056518695862450) (lf 78069352316942) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 8455946247) (lf 7969876233336327274528) (lf 8455946247) (lf 8455946247)))) (node (node (node (lf 1646761) (lf 125353386082400) (lf 122059749982256) (lf 1646761)) (node (lf 61026184060967) (lf 98964368785460) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104419557713690646) (lf 124809469231136) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3277079) (lf 7010501419716539875348) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 126450682740764) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 963872583160873018) (lf 66524279136297) (lf 66524279136297)) (node (lf 811075) (lf 1022431477776384068) (lf 811075) (lf 811075)) (node (lf 3359055) (lf 7010591492808599076886) (lf 3359055) (lf 3359055))) (node (node (lf 18143888236557) (lf 810734797969588254) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 117656200872022) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859755) (lf 7010510422517748121612) (lf 1859755) (lf 1859755)) (node (lf 3441021) (lf 120959030247450) (lf 3441021) (lf 3441021))) (node (node (lf 88255274414891845003001860) (lf 95665565122606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 1022405086275698708) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 999887087736193038) (lf 8523800679) (lf 8523800679)) (node (lf 86869874556935) (lf 90163980402724) (lf 86869874556935) (lf 86869874556935)))))))
set_option maxRecDepth 524288 in
private def p30458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e4867840f219537de6fb8edb034e3cda908cf3d1dc2069c6fe520b8db21b9490546cf8c3e1b3a8d7c4fd0b2a181c908477ba35e1dea908c2170a5118de30f8636a41f17a42c4862d8c3e18b2317c61f0c5d442612a9108a2e73d24744817d1f4144d621984ca8c6f18b48b986368e071d743814d6f9ab635bc0c18f329ab705f40c48d5a8d9f44d4367520d8c4a095419d8316a4171e4c8d4512fa25e16fa904c231195147fe8ff806a814301ac8ff80a08e93167429c47018e921dbc38047438eba1d0a903c5910a4d1c360ee870d0eb61a62328c7670ca201aa8f0d1e100d5478e03591e303f51d063a0876f0efd48160a98080a40707748f984ba8e331c6433cc7750cf144fe313913e8ec31df43b085bea3e3076c8f8867ca4031c6c337c7770cdd44fe2738d108cb7196c89f82a8a3ff47ac32751fd8d2e077a8fdc0f3023d47e60aa812ea2c7458c32d51f78692284a8f3ca9b23ce2b72362c76f0d8917b62f687638ede1d8c2df471d8ece1c728fac6930cc31dd433051f38e3a47c63b38696a3df17fc2c884a7071a18f48c185268dab1d2c36a51ed86762b728f5c7770cb547a619f91e7868628028f2c0ef0101478e34e864e8ca701ac329871ea3c319443b3870a8d3f1d9c34f447d8b3e0a72239c13f029a11f2235c46b0b8e11ca8efd1cf09ba161c226844b04c2097401751dd839e13d28edc2b9056e464a8ecc6d90dca1cba8ebc625067e1cea8e6c60923991c5e3b78716a2fb1b9436c474b8eba1d2a3c3c625067e45f231bc7870d9e188431b85b7062d47568958778a3a718940b884cca35f1df439a46ff8ef21e2437f518189fa4602521d1af148547462ff85910c69290e3108a42a39f15f42ec84dca39b046c17a51cb8722149a8c8c62b232147261e58080a1f30f8421f84e109b943de31490f7064e43e415b82b9232d471e21984c88d0b1dd434251c58d32470e329806aa1ef18a42c2826904d643da364c7670d91465639086cd8e621b323acc5310ab915ce3ac8572a2ff167c14c47278c52177415b82b9232a137a322c6450ef5192e31187870f16192c32287790e4e45fc2b18630a313188c1ed858d231147063148265069e0c928dfc2650b0d46f61c48406a37717242ee846ca37312b423647258f121c928c8c623099a132c2b491908c77188431d51b780f201f40f251b58e6a13d28d9c35d21a5290e39d8a42a363165c31d473b8c0618e2315c61f0f0e1e2c32586450ef21c9c31546478c8e1cea315c4cd0996158c2d7862aa35f0d2c52144a98882110c01743298c520ca2251c4a90b9e128a8d6c5990c42180c1a48636a357188431586b1235318842ff85910c6d14ae27e852aa34f0924122851ca34b140c28382268eab192c3aa85728c6718cc8d1c5730ef21e243aa472d8c8e1cb28d0c58d233f18848cd862b233b1de432587250f0e446a8cdc3dd0b2e18842d585af0c6a449c26451998efa1c9a8cbc3e7232b0f94017519387c60f7c0175127a24e1c9a8c1d1830f1946462da8634a31f1414283802e86530d44194518d888a139426f518b8c0218d237ec75d0df946263c586450e4e1e1c32587790c5616bc26451878c4218da8c2c1f104591ac68b987868c93192435851838ede1d223abc7570ae546061c8852aa2ff188c26485af0c5d45f61578316a2f70954157831ea2f3187c31546358c4218d28bbc14d22d145d639291738f121de2357c75d0d5d45c6357875d0f1d45be11285a1045145b602782250b4244da8b5c03922ba04528b4c30900d61b2c329c75b0ca5459e1b583a285cb00f412281e904210b6e16d85c905c9459633791638eee1a528b0c44509b1457e06c81d8a2bb040407f85dea2b700140038176a2b30ac419051578ba217742504483890612242ef51558076056404051538a620f1489e45338a0614cc2c351518be60b7a8a7c04f04b60974113514d848a09ba7f5cc75075a31da7edcfdb1fd60eac7f24fdb87620edc7ed514b8c52097c2c3513d809e44f28a4c04f048e02028a3c23f060d451631380ab2287096c8a0c3e10b0d44fe3bb86b4a27b08a401683a48927126424985dea27701441e280808d3b1ddc34e5137848a44da89cc35920b544de02781e904511bce3ba86f2a26b192c3bc8632a267187c36786d70c96191c3bc872d099613342d785630c6544c63108603069618f23afd1310c661de432586cf0ebe0c5c2b785bea26315842b285bf062e44be3b1876f0da544b6222862709be0f941d1512b8f121b3a894c621055e180c18f910f0c6d449e322878aa24b10741eb83f0a1eb43d426f50a5a14a36441f590a8a247107427a512186a243f2368c6210da21b5c32286470f161cb431a85690999146e280851aa23f19f43b38664a23b189c1f084dca23718842cb83dd0c6a16d4264511982e20c7a88bd0ff0e65445610791138a020e2429051118c4218e431d85ab0abe18b2885c62102ca442c32587790c5e16ac2d886390632443e3c5910d8efa1b42885c6210d9e1e1c18c85b70c7144261568316a20f107427851058c421c94393864b0c8a1de43c5862b0abe18d287ec62921f91c1e33087750e0d1d5e3be8756a207178c2c6862ca2030abc18e50ff8f121e1a191c629064543f612f8324a1f7191c3c850f989ba177419350f789ba43d6225844d005d43ce1eb83910821) (ReplayFast.packedGroup 6 0xdcc1f951318b2e44c2882d10523214b1e0a7812ea58b083c28e52c3a30646ba960c60b0a714afe3158638a57b09ac19252bb8cae190a88ac5ef22294ae61329158a56f0cc495ac5eb0c5d4ace3718618a56302d42cd82888e630cbc899862f0e621de42b8872509994abe07091c5a38a0762956c6510cc94aae15791cca55302d42cd921aa54f178c90e52a58b0a09ca951c15502694a860758408a53f091c115529d80ee4a6e03d81e4a53310f42365297870211a294ac16506314a4e15882dea523106c27a528f82a204ba943c59723621074943921aa51b083c290528b8ac645e2944d11709e51dbe1a2876ea50f069427a52858aca0c7a8f0c3bb0486478421352838bee178c93352818b1217a48bc527f8126033293ec25f22b149ee103826ea4f349cc279523b869e48ea933d1050992158c2b49266a4ef1ac431a5275896213ca939c7350e6649c632290ff24df45e42af8634a4db15a431a526b8e861432934c72d0995499e31a92658f1619148bc52638b1245e2930c4ad0c29497e21f8468a4bb1ac4316525b8b4214da92cc36b0741481e270843f2466481c1c483d10986056c238517ba43a10748bd8782a4af18b48ea8318a4ab16248cf5253887a11a2928c12f00460332927c249044949363c19178a4970ddc378806aa4931c8c3b4524785ee0b72922c6450ed518ce1eb8632a487054c09752418bca150430b523f853a0a7c1318228a47b056408a523b84ca0c8291cd15d022948de32786bb054d48d610782dca46710fc270838908d148c6090922f8cf2190a916c5ef0a35489e27084daa43b16348bc52198bde481e1c4851aa3f745d43174765883a1d928f7d1d50635477e07480caa39703bc0f251c7890e130a8bdc64709e10f6e1ed84c88c67187c12a832f0c6545c61ee84c8a2d70f6c26651458c9e1aec15451358b1a46aa896c4b10c2944a61b583a48eaf1d5c3a35119a432138a885c62123dd028601880a0a213189c8ef475f8c3e1d7a880c04b244d43d6280921ca1e7055c8b54d5b8c4e43d23c4c03922891df61a391708eef18148e5477580a244b23b7c32f22151db631291188ecf0cfc89447658b2643ca294c4fd0a511d760c58d5a8eb718948844753808a47ea3a8c4fd240d1d3e31091348e8b188c8e3473d867645ea39dc6210e750c6e312831a8a1b13ec286410b8066042a293c4fd0a4d07f601a81fc83ff00d40ff41fb806a07ea1bcc03706f10dde01b837686f700dc1bd409f8062027a04dc03101350276018809c82430114090411f808a047a092c0450249048e0228122823b011408e410f8066043a05bc043016d02ee02180ba8173010c05c40bd808602f210dc04704350876023821c8433011c10c437d806e0df2100c0350401087e023821e821b00cc08647318c4a44021cac04907290e5e0248396872701241c9439980920e6231cc6210c711a363be868c8e471e243a246418eb61902376c75b0dd91aae3ad86aa8d431d6c350465f8eb6197a35cc75b0d71199e3ad86668df31d6c37c46558ece195237bc7670e9d1bae3b386ea8d531d9c354467d8ece19f2338c7670ce11b963b386f68d8f1b9436346c18dca1b02348c6e50d211a3e39e868e8ae71d742b946e38ede1db235fc76f0d7d10ee371843a8de31b8c37847158dc61d4a389c6e30e451c3e371870e8df71b8c37d47118e621d42370c7310dc11aee39886ba8d5b1cc435646a38e621a8a31fc7770c7d1ba63bb86e88dbb1ddc36e46878eee1a1a32bc7750cad1a963ba86a48b7f1d942df443b8e2a10ea32bc71108751956389843a80d7195c035464f8caa01aa326c64f00d5190e326806a802f190c00b46418c82005a31fc63f002d1b6636c86e50f26461a8d8c62123610c5e3128316863f189418f43198c4a0c6218ec625063918c630f8630a207187c88144cd8c461332264c6230991132e31184ca899f188c267450f89f6143a288c4fb0a21144e27d8512a447014491152158a0a48528fcc04d23f11d262818748a457096c23e5185809e46128b6c24522d945be027916ea34f14048d3516780a2459a914c59723154636313918ca2c3189c8b051598c5245628a9c24922a508960278224844f013c1134229809e08a2116c04f04590e9602883a4874f01441d343a380a20e8a1d0c051074108ae027822a89b7189c26d44d98c4e136226fc62709bd135e31384d689bb189c26e40ab807202aa0fac50703e90dc62828370822b00ec08a40c980960322066c04b019914f6281853c826301340984133809a04ca09bc04d026d04d602681348197012c06540c580960312063c04b018d04be026812e8a3b140428e451f8a02147a29dc5030a7514e628185388a6f140c29b4211807a08421c5c03f07150c863148320864b18a419243278c520c9a290c5010a4148860259220a1f3189c87c4f37807a3cda8e7c627239d469602791a4a44f03140499225812a161a1b7c3a50a0a0dbc2ef50fb8bbe041c3824447888e112401747058afe15f404b918e8c7b407482582ed1de514a62c88528882b18842cb84150c7a43ec382522181d24882911c36d0745488604a80c6a43f012c027829aa2e3166405a913122e20a2a90ec5070afe0844138521b87ae107420a5219880a485e21e846ea42b0f0c1e48370a42705f40c48d629e6f01c400f82109db7)) (q (ReplayFast.packedGroup 6 0x50de01380c8a7a7037c9e9543583b645940865259877e4962a19c037076a470a69dc089016d1d763ae8d3b0302350aa15d42b031a06045df541998a613bc6274c878afe09ca602cc01190e33141628c04a4130b040a2810a9a3b04ec079811c9923506468483b31a3932166429209192150c6162930ca85f470c339810ca85b039404680c4a85731140bf8bca84eb00f401c82748d97470c30986cb061550a666281811885509e06c9425810e026aa11ccd903023132a10c0e301aa2fc2644c2ed185130066448c07057e3002644c2c105863222a0fd145009231d2a0ec4030155321611e82371909506e01b8035191550661dd83b719fd478e0f391e2a82f505c0c5818117f9505e603817d188950569ff8952a82700cc01b8c08a823006c03680aaa81f0b549f0540d8bb21714237540b811a0322a04d409198608cc6545409848208dc64947a587861e92690cc7f1a3213bc690540798e605f46255405823e1c6425b53d5829e4f52a01c661016d5006349867902394f86280850727c14ffe280850312a215044a753fd999a184c68f53fb804602aa9fcc13d023d4fde376867e985701240228c2aa7eb037c8a253f381564fc60118114a7df17342ec85030a0a0e8c25353ed8a06141c11453eb9a2e13bc68f53e98a02141c12682108f4b140c282848707491e8613e92368f3f1e843d280808f3b1e743cf8080a7cf0ffc1e3838a9833324460c82c319a5482e1a1920b0eb54f965ea817f18ad4f4e32893d2a7c703b421753e1849608429efcc6b18c20b0c5ff53dd9a1e348423c8c34a7b70f7426652c58be24b123acc3c50eb1194e32984b6a7b30c248ca84b8a7af146c172533f82aa4cfa9eac0fd02291d661248758a7a71a5c0ee53d1848e08a29e7c0fd029e04ca9e6c285203909a615b826906414f2e0ab8114a79314f49278536a54303bc95053c7885a03ac20553c5809a012c0e553a78e4e4e7419047278bba1c9a9cec58504d209ac6ad52b3a5661e329cdc603230d498e46c939b11b2235c9ce88d50bee45e4931855f270f4e1c3b4539b8ef243fc9cd5263a73a487446585f724c6234c9d3939f0c2d491e2c48541248d4f0e281860b25c94e6e46a85f7273618d29e0c46f080a11b2972c43d25c94efe300843324cd4ef692e8634a77310cc9dc53bb8de2005a3bbc4fd0eed4ee68bc917522e149168bc92450c294ede0a981348e471c8c3bc53b580ea04ba9d9c4ad09491c9e26f83e70e4d4ec622284a0a3fb19448fe53af87ae10429d6c3730a194eae3c686e30c294ea61f0918ca22717bc88953a784be09bc463820f118a0bf446a524981b60a8c04d91eb0d69149e30a92490a4d4e9615a915d05c54e8e8c3856b062d4e869879186a73b4e7446a539f8a7e48629cec5e311ad4e6e2cb88cca73317dc31a539787c20f941c5539587020dc2923c78f0f1a1d0c371850f0c2e07dc92353938ba20b729c8c51908dd49ae107826e8ee349ac3b8538fa1fe461a9c6c46305b54e2e13b8273040e09840175389865e18c29c3d0ff0c694e162f5832d0c594e0e1c484708d8f46bc10b874d0d8e0bd29c0c029004604a498a537f850a08629bec0d3033a07629bdc1330df7041408185de8cd71bec335537981ae027432e86e5081e0e4a9bbc26304464dd62d08298a6e703cc08753718af210229b7c3fd0b0d4db615b8269064d4dae08583070d9a19d29adc3ab06ca04349ad8376a6d3149410d536782a6091c188536585de149410e536380620374321448d8a5a12341d2536181b200c402280f30c9a19bc0c4810ca6bf03d40be810c9e4b0d941bb481180ea02aa404c049008a3c92401c81110120cfc401535d80f6130a008c11d00220862913c3e1244d4d6e3788676a6b3057c2615357876219429aac58504dd4d4e1868360a6a30fdc2c3534f847600d4022813f23854d360a380f308f204822dfc74b0b7d4d2e15a8310a69300ac1d0534781e604329a2c2d302290b66126802922ba0b649a1c51704214d061228224a67f123c099533d8a5a157299dc0f50306043299cc49b07414cde2a983a2a66b0bb40f3821ca667021405c809d266347ac331532f810a02ea996c07509854cae27084e6a653023407280c6a64f461c887d10f062d4c96047932381da02aa990c67d023d07fe0f381ff043a1424291855ca39300fc8e44c0b806600dc605531f8be612a4237531d8abe461a2dbc5b7062d4c6e06a80d31f654c6604480b8a62f038406b8deea0ef0ee41d990769b7700cc01b8dba8e231c442a850819f6e4204277907ca62b111c25247518bfe46a48c18750a627041c017531184aa0a22894c3bf22514c3e371878ca61b079c0fd530b8bd246aa984c63b222e13d2983c6b1256d4c1603c81e4a607054409a530181ce032a97fc66f0cf54bf62cc91869beb069c6fa52fb8d7e0b2297cc5e30c5d4bde32f8672a5e7470c97952f58bee18e2979c71f09714bc62c68630a5df16d42b484c8a5db162496852eb85560bca974c7910f0618ec31c855f0b5645e2973c5f725a14b962f985dea5c70d2c39d52df869a4b7a970c32d0eb54b7e2cc863aa5bb096c13952db84b60a7296cc25b0b0d4b5e0b8831ca5ab083c17152d38b1a4b4291ac5f124694b468bc86b10c714b3e30585dea59b15b426442a58d720a92965c08d005d4ae61a792b8a593) (ReplayFast.packedGroup 6 0xffc6c191c30dcf037483040b188f204ec022803300ca03c4011802906ca20449b982bd042214241bd86e70dd21bcc33c80b10c99204623c804500ca03c4011866d0ce61bcc33c91c301630e4ca2280cf016214be0cc94a68a2f4d2c28b8e8f00520f44297905d28f6511c4088210a8f7045c00e80190052033c040816102be412c31e8fad05d60894069947aa88f14241b2813b008a00cc032806b0de20dea9a5c3af0756418c297905c8a2f3a3c09d80450066019428b906307a214bc82e8365288e01ac378934b0a120dea9a5c02926960842a23c01d0032033c040815f1f5a03640708d8320c24f8c9fbc40320c94d2e747851720c6204615a83d1195e17cc16f94b927861572297c0290a32084415a934b22a1145e09d80f100524d3433d866f0a2e417428c8211057a043a28bd34d0cf619bc09d93f726e6142415e821080d304ec022806500460f3c1e5906120ba4d8ca238d8280cb00a411780690a2e3bcc032904b0476090c7ff906910220f141e883cb20be418c82e852f1d1e52f415e82f9042214249fb452f80ca412c121906904763ffc11a901d045e00a46568caf0a5d2046032904b048641a411d8fff046a40741178029195a32bc408852f8a5e0b629fbc365269a4fdc1bd548382be51229c8c2df0b8e041a408c065102247ce15a91509023007400c8029004612a474780652096090c834823b1ffe08d480e822f04224d0c28c846f04520194825823b1ffe090c834851920ba142411a901d00d2148c298905f06ca0dec7ab86e70de21bcc33b839726be11d49ac8fac80cb47cc834823d1ffe00a41178065042208dc80e822504b609cc90c802322de17bca5a8387102251a4072835b25b50196117802923e641a411b901d045208f47ff801d0032008c254806900ca03c46568caf057a0ad408882cf27863a3c29a810f20be19b433986ed2722418c0b084c300f20f241e6905d20c20d941bb83e9290652629c8c6790a2e3bcc03280f1288a06642769066a3e7007400c8029004612a4117802b195a32bca668e8f23e6417c1e294c9203a08c47ff94cb0be60b3c296848d27221572a65d4cb04224d0c9c854cd822253328f9c5171de608bca6982bd2996418c23c822f0a2e3bcc034806500c2532c831831102ba3eb48f984ef0b4e4182a69c1090a2e3bcc032822f01e2008c087866d0cf2534c82e934b20c651140cc94d7062201d40ae80c71f5a524c70854d7803a0064014802309520ad4083534b879632bc0b094b908ba532c9a582e32786535628c855ca9a703c4032810f0ce61bb428b8ef300d208bc6578365297a0dec831850902c252e41e894cb0aba4d2c9e154bd86ca01a403294bd26e6142433986ed06f514be2978228a97b11e4034806526e619b433986770de61bb438994bd096d534699492daa99f101483254cd82b20c42a65c161062153262988228a98311d41d051f3a3e65302a63c4ef20c253161e083a0a987089480e54c183be07740c494771b0552fe2439066a97b01a4117836507260e5c1bb8523083a15741e79060a9770f141d254b982c252de1e884c2a96b146c10854b38306360ca58c0eb295b10140555479a95a360aa00d40103b1145e11785172096054ca3c54af803a00641e391e4a95b0fa4a55c0eb015552a60d990668a2f08bc0148cad195e08d411d8243203a3ffc83482290a5e1bec2f98516a94705f47d65479a8f20c42a4fc10b293b45940ec547982a6528c834949d057a03f47478f57020a08bc078801d003232b465794a9203a08c47ff82cf0c1604d4a4f94790102078c7d654a9857a03f47478f5700ca018411780f100520894a548fad02fa042c337869503b2524c0cf947ba8f63842a54c22f005245bc112802306b24b6c0d794a581ce031aa51c2bd01fa3a3c7ab810501e232b4657823d04863ffc82594a3059d52761178029293a41a411b9494a93b0af407e8e8f00d2019411780f1004632b465794a50df617c4a4e855ca94f031c70854a5857a03f47478f57020603c42e082df294751e4a50c35f1f5951e60a9806500c205f4085866f0d2a0764a3c849d20cd527e034806501e2008ca4ec079078a0f3c1e5905f20c2417408786730dda3c94a4dc3e907d652660558d82a92f041401486fb059e4d0aa4ac2292039524e0ce8f56a9231004217548f81ba0fac04e548d8c265222a45c087013952261af904aa90f0eb41c951f1827a066c8f8811ea90b10fc26e548387d64194a40c45720b951fe09f8243023a0c24a3ec6cd0d0151ee148905aa8f306640cd81351de551de0cc81a128eb4ca47085473811a03940555471849a44eaa37c0fd026551b621f84d88ffb20043fe8080a8d70f34261535780924d5aa34c019003a020216bc1ed05750b3e16b82cf0bbd519e022819b238951961e680ef085d518e24383a0a8c301241b2924aa8bf0b3c108545d849e15729afc14326bd516e04780910b0d516601981df0d2a1a5c3378651000e04328cac4bd232a0c2aa2bc5190715515614280b6a8a7103c05c5451834e4c62a17c033285d513e0198147077250baa26c1af2651512e21e84aaa89300e40758080a88f0ea403c86e71e4a0fa4055544588f2047aa21c0f50586042aa20c3c50a62488a8f9d1f3096d145e28b82e4a87f193ca1ec6cd060d50ee0869201096d50e611d82eb060d))) (q (q (ReplayFast.packedGroup 6 0xf3498286a51de6055428a94688d4b008c74781271f5a145c8309305079a07fc034906900ca03c400e8019195a32bc79286a5019e0364a3d80d30102360c08e8e1102c21a0433d904b0d5a19bc08582c31ffe09b4a058279266e0a4c3735337879a4d4421746a5824e3eb428b90611e4a008c74793050d493c960cc8f24a60b06246c19065255b03b4a0e4f258046524c708875981d2031a373d01d0a4a087a352c04900ca01a483483b103fe3a3c0198127238a3eb228bc04900ca01a483483b103fe3a3c01981271f5a03848e1867326be3d5a093c1ff00d241a4747803300ca007400c815f071e41841dd81271de6011428b905f20ce18f435294490102360c06780e726c63844330840f010a02e40d6835d20b51a960af93048c7b06640db8f571c22035c044840f26ae199405c4517a0ce0f0c0af91c6824f057c093905f07864de2093c06920d20e3c83083bb02be07fc747806501e2007400c8049024e41741e4934b01021456067942e824f01247ab83bb006601940938d830306021c06e91ff291d049e7ab815f0066019401180eb024e0794a2681991c22035c9ab866526310e3e1e6939083ff3a3c0a2904b02865282093c40f20ce38440de80c680d33a3c00e851500d2050c0a38fad26b6418a034c515286a01a40938fff1d1e00cc03280f1003a0064373906307a24d6c7d681ff0102130c06780e501da11d4708906129260e3c3a98ef3091e3d5c82f8089075a4ab4a29438f8cf619bc08641ff803a4d6c7d683d1286a00cc03280f1005205540b08ef320960b0c085866d0ce619d433086790d4a1a8436685172872417c82d81ff0c7a51ec11291c304f20a447089493017a0e3c3a9463d81e2042c33686791f5a51dc08e41ffa03a18f40ff46e78a2a50d40348e8f00ca03c400c810d0cda19cc35286ed0dce4cdc1f494cf20ba0ed4a198f2506fa0ddc82f8509002a0f1489d87590aba4074291821b043a09e49b08fad01a6502c708536182a2057431e53379d1e01a4a1a851527f61b9e03280f1019e03b4a2790608a2b3a3c03494351b06525c99b9063028e1b9c078810d0b820194015851526c2528ca1783af29730e8482f54a3a8d2418c0a380d901a23eb470881512946532482f46e780ca03c41d483cf0dce50ba9b0cd8300d23a3ca4b933720c617242e3851528d204a4083451581e2051c0868673286a019401580cf289e50cc830905d0a2a10b41c55337a86a0194078801d00320f4422e905d266e3bcc09d93610102130c067942f075652fc82f5361827601940af85171f5a417c1d59360a66f0f44a1a806501e2007400c81550102033c99b942f0756417c9bcc48f09854cde7ab808700320f4400e81550102019c0a181451f5a412c9c8933701ce52e48308e1108ea123c82f836526f1525e7478cad195e525c09d8147028a3bcc831904b297a1beaa4bcd8300d23a3c078801d003200ac0869497019e036406e80d11f5a418470883cf2722020483181512992417c29694a2a9933bcc336867901e2008ca228199018d528e011801d003200ac1d080c7036e4e02a4bcd8300d203c4747810d0ce6197ca128f568a5b14b41d154879b06060c7ab535b87a2520a408c403264a09ba034ce8f00d2204283bc17d1ead01a67478069024e3ffc7ab934b1de604ec0328023003a060c6c19065289203ac05584032966057c0ae83e920c24174825907705864dcc33986a10dda07ec00a8376a69700747ab817d03063eb46c18151289101a603c83a9078a0f3c1e883cb20be4184831905d028e01a477982cf1023528c7ab406987a2418c0a383cb20ba0f1482f8365079e41841d4807901e2008c23c80690de619e4a43852fa88a103c29742cf806601940118f570306360ca2680ab1c220fa49ad41279d1e00cc0328023003a0b3c7798f572696049c7d68151292e20440c18d8320ca5124075944d0156100ca5983c51c220fa4830905d20be4d6e06b946090233a3c1678ef3292e50d40938fad02a24d2c03280f10046007400c8811285e4174067808122760f3c82f906126b603741f49498a92f32b46578147028a418c8259497297b1244a5c5435805252f2408c2cf1de6049c7d6815126963a3c03280f1003a32b465788112392417c0678049285d049e74782cf1de63d5c0be814326960194078801d003200a4a65943520c20f3c0408127297a50bc06c80d328eb51d46c154bd8092011c82f94c9203950d6a65934b059e3bcc7ab8e8f01c250d4831815507a252f2a1ac0e102fa050c03280f1004613bca179435008614baa65ce8f059e3bcc7ab817d02864d2c03280f1005601e4067942f0092417c99c9066a97b3a3c1678ef31eae05f40a1934b00ca03c4a1784c30092123c82f54638916419a9a5c2cf1de600ac6568caf07524d2c82f881120ba0ed48319447891e0e829c8c15f01de51a228bc3c5089300aca319066859f145c82f8449059d4cf603a8310a66f01d4a2480ef1b060fac8304449878a00ac99b42cf8a2e417c08b802904220ad49c8802904220f140158cad195e157429682cf08920e8298fc023003a0064014931e90230f14011801d003200a428c84a904220ad42f9933d0bbd145e747813b008a00cc03280f10046007400c802900564d2c28b9063016241741e5851928ae12a410882bd0be6043c23693c10ce6) (ReplayFast.packedGroup 6 0xac0be817f1d1e360c83280ff02024de4055905d080600dc83080e103fe470a034c08900ee01fc31e9061085e0fa404e93f71b05006603480190a5e418a00cc51501623eb400c8e1101a601a407e8ef3027a3d5c0cd804500ca03c401586a520be4194231905d286619fc22446a581623eb400c8e1101a601a407e8ef3027a3d5c0cd804500ca03c4a22867f28661bb228ac0b11f5a006470880d30a2a418403480fd1de604f47ab819b008a019407883c1079a0f1c82f906320ba5114a19867e8033145483080e90032360c9fb9472803301a428a90610032418c352905d01fa3bcc0588fad027a3d5c0cd804500ca03c401580d902fe1be40ed94330cfe047ca228475298e417a00cc01d0032056c1e680808df31a9482e803700d203f477980b11f5a04f402280650d2e1a6432894330752418c0ad94688a2b145401b86eda0ba1a96034846320c91456015806901fe04040ff80b11f5a038407e8ef3027a3d5c0cd804500ca03c432191c30cf21a6408f84750a2a417c1d083c320c613bc0ee46838786020228ac06901fa3bcc07880b11f5a04f47ab819b0cf204743308065005603fc08081ff0a2a360c070944520c6419c0ad863d1c224ca40e0905b05d6412c08883108c7b0224a2941ff87520eec1d6906903fe417a28ac17f00620384246c13d28cd07fe6568caf07660ee482e848d20c502c6034810101fe00740158cad195e055c058906103fe51a4a248d830a2a0eec1d983b9075a41a482e906320be123622e848d0bbd14567ab80fd1de6039c70881a7010e00c4067804500ca145482f94530cca4194328814108b6418a28acf5701fa3bcc0d38031008a0194078802b0a5e418c0a085148a5f116c83241ff80d203f477981ff027e52220ffc1ff20c60f0c82f83c920ba00dc1e8906900f202c4830806902ae0794032863d20cd07fe1d4807901624184034815701fa3bcc0228f5700ca008c014802b028207fc82f83bf20ba00dc1c7852f08ea419c38d86430cc207940db81b91c22416c69d8279044a0224a2a901c8a5f00dc07e8ef30282011403280f1023e19fc09391c283ff01a407e8ef3028201e405890611eae03c401181ff0cf251141c7c199034e529a0ffc1ff20ba03f47798141075201e4022806500464d8c9c841ff81fa3bcc23c8141075201e4078802306ca07fc37986790a5e0e4a0ffc03701fa3bcc0a0804500ca190c093c6a520cd02c6034815701fa3bcc078801d003200a41c780ef295e418c040905d02820ea41e783c120d2417c23c836503ca0664a22867f0df21a0a034c06501e2008c00e80191d1e00cc034906903fe049c83183bd01623d5c38892f302a21bb483080ef295e020482e83c120be0124a30942f07d2060ca4c530581ce51a2376d2f30e2202c47ab806920d2049c83183bd03fe3a3c019806501e2008c01486ed2696060c03c8d8320ca52aca2694ad07d2384482e80432386193433986e9260a043a376c0b125e60544388806920d2049c83183bd03fe3a3c03280f10046007400c942f021a01240218005001619cc82f8e110cbe1bb40738081077e4174a47947906ed4bce3888f5700d241a40939063077a07fc74780651f5a05f4979906109de5162979ce8f01623d5c7d6817d0e2201a4834812720c60ef40ff806501e24bcc1e3942f003a006401580490086417c70880e9074204a404052f38e2202c4082806920d2049c83183bd03fe3a3c03280f1003a0064015942f0092010c82f8e1108de0f0407485c101024ce49c083a08e43034c06c8e110e42360a388c0cf0162007400c8711010205447d680d301b238446c1872120cd1c4603e87108d071a0c1cb4711804602c43888d83019e419c3908e1101a63eb4900c1b303c91c860de93288e23033c06c80d11f5a38440d780c6816301a4834812720c60ef40ff8e8f00ca03c40158ef3008a02c4a17871108ea11e4833905f0e370e841e0934920c11c4608686770e2619b433c83bd0e221d4c25b861303a652848254711821a480425c46838a461494a4a40b19de601140349069024e418c1de81ff1d1e00cc03280290d06417c23c90771f5a02c482e8711019e03ac07380ef26ae190c6c18e1120c21994379840f265e0e6413c8525298502c6093906308f201a483483bd03fe3a3c1b280b11ffe142c1bd86e90e36523425c471180d241a40939063077a07fc032802b25e64184a5783c702ba412c309906507fe0e2c25c85090e221c829b0c40101554bce0349069024e418c0ff8e8f00464d8497993919b064de6a569064a5e701a4834812720c605748258613008a0ef40ff8e8f0066019406e92f2a6c301141de806500464194a568d8326c619e499bcf250ea51a0e77980230d0601e41e083bf20c24174a4d9067266e4d2607086a51f594cde09390631d1e01140349069077a07fc01980650052470c32686730dd24dcc982c37d057a142428582111ffd3c960cc81e48d4b037406b8d831c2206dc99446839d1e41dc7d6934908ea3bcc022806920d2049c83183bd03fe3a3c019806501e2007400c86a5023e19fc34191c30e26033c040815d20961b9e30984b88d4b3bcc74781991eae060c0d394748a2f360c9fb80aa8a2b190c33c8449a982047a093c12720be0f0c2244127824e3eb40ff806920d23a3c03280f1004601241d8851720c2)) (q (ReplayFast.packedGroup 6 0x3d640c18d84a8af0614798545584be514e1588326a73b09941924727a73a1c9c19343fb87f6161aa27d45b0155511e2bc84069b07360c7d64f579e5e061c6b54d839b0605fc7ab54458a7e07dc28e544380a20e7c017543d84e651cc14b543b84e651cc96d5157a2ae47e425551a7a34e089aa1cc26506aa0c829c9c5c1272549ee12e927a826303f40985435a76e04d40a782dea32f16242f4850e89b7177415a919709bd136626c84db089a0f9c01744d788960f9426b543187c2452aa13c20703e94e0615782550f164e04886831ea83b059c8c8540b84be09baa01c541235d4fde2cf825b05320b9413753d9878a0e829c8c25d04dd497692e9186a5c34e148ea92e0a52b0ab41959294a7031e3c3c685730d8a1d8c04582f101f6131c1b482150c821a2c0bc537f85fa17f430b5195829a46529bec14d27b1442e27e910aa6f308eca1e536b875651829b4c14526d50dbe028836ea0bb0ef482e536582924df2963c0fd258d1b1e30386c6a40f17bc90344bb809a12ea31ec0d70c794d8e06b9452a6c30504a2243f787ee4f8a9a8c23128614cce0689332a69708dc9b452418bf2490289cc1552271119e12684668a33093428c5343849a4d0a9a4c15f28d50c261f18308a63f044498f53478496517a9a0c3cb28ad4c36118930ca67705fca1347778b261dda98dc0d726354c5e0719316a46717bc91945298bfe14a23a9c13b0ea51cf6312873ca673035415394030d65232693188c8a66f0394a05528d8be24a32911c3c1244545b60f4916ca2cf0efc8b3452f856a14ba997c3bd028e50ea996d17d0f0a18ba979c16f099947c62669127230d47962af8565264d106605a859b069a461c3c786af0e060a2c2b88418a2731244099451f8bde147a233c3cb29a9115622a84670bbd43a60de91dea0bf01140a086508e33099c149922480bb43e4275405b8006016c02e84b90e32047a28cc51904214176121901d829a1942408c0370dd6194400583768f27458c0ef47678d2a0762390c19d1a751c6e2bd826e8e231ae434c46ed81d20322352c0ed26c114be159802e8a2f07a49a0451581d210ba25dc15123c90fb61eb83ec88bb0f041d1429f80f24cb214bc29f0af60a5a224c7930c750e3e26d84dd088a13b21bec7810e86144a184c0a7059f098404b421f84aa1d9a093ce4121d2103c87141018b3a14da033c13b268d01968e1871f0975006600c806520be019c779849b20cd0066015801900fe0194a5c40698056511a032c0671de6006403d807f195a32bc03283af0756418c82e845d0986124437d40658202019c77980fd1d1e3d5c00c8077004601a480e824500ca05f40c18fad20ca360ca59881120ba0b3c8304065a0ce019c77980fd1d1e00cc032804902020064034901d048a3ffc123904b1eae510c33991c30e423eb40d9812683ff15041854069803201dc01180691c22031c0338ef3037a419a034c0671de601a40ff80d329523eb20ffc19900ce3bcc7ab80890092040407e8e8f00660194328866528aa416c0df906680d3019c77980fd1d1e3d5c034817d03fd01a60338ef31eae012408080fd1d1e00cc00c8065024e3eb4a4980d30ca21974332806883ff3eb4093d29d003104060338ef301fa3a3c00c807b00fe051c83194630985019e033801900fe11d403d81010986418a080c06708ea006403f802b08f252e2058c08503fd019e0588fad00ce04048254067824e418c0a080f100ce047c1c78f5680cf1a0410f86cd024e418c0a0806701623eb408b801900f601dc032837d1c2207940da905b05d60c2430985a720d10df6056801900f601dc10e81e4843f1b34356812720c605040588fad003201ec03b806503ca06dc0dc8e1120b60bac184861320d20924126901d1ffe079c9bf421d86ba072a093c127209604fc0588fad003201ec03b80f103ca066408f8f570cf619bc10e852f1d1d0876033801900ee008c99d851683ff034404e412781623eb4080d1390032091c80e824b1ffe079c127906900fe019401582ef02021a04356821d26ca148c1d1905e820303c409281a91ead019e0588fad003203c4830810100ce04ec09f81411d1e412c83182471eae4074093913903520bbc09241278032093c834824b1ffe01dc011867b0dd2117c82e850b29360df2080c045003201dc03280f1004600ac0938e8f01fe04047ab81ff043e0e3c08f867f0cf211249b1939120b90e3e00c807700460e3a1bcc26d0b0d087e01581271d1e03fc08081ff003201dc03280f10046037406b8d831c224ca4a39819907d2047c340867b0d461ba410f901d048a09247ff906920ca52b482e850b06f200540fe421f81e2035c70880dd1b0602c47d693290332047c34086ad036a416c177801900ee01fc032802b281609e412d821f04de148c12683a30d49049e0588fad024e02c47d68045003201ec03b93370cf619fc337803300ca470c00c80f1077641a4126824f1ffe412c161810e81633d5c05890610a2a03643768d828df34d4405546ed803201dc03f93f7085d1a9682f852520d11456022813d01e2066c9fc867f0cf619bc00c807f00ca00ac28a905d006e470c1d583b720be41a42ab83a28a2b4194231935f1d1d02c6022813d01e2066c9fc867f0162019407091f109de418c8329481089300dc1d991c28163006403b80650046) (ReplayFast.packedGroup 6 0x461c2cb89289fef17cc28785130a7e0dcc2d487c988e210aca924173a8c244542f99515065e178c00b833f0bfa0abc95f817102ea05cc9df92d123ae499c939931d0b121e3c3c68431086e1f243e387cb11761d2c362918b11a6190418082ff238a18548d784ad0966256423684691fee155c088838104b202a49c54ff7a1aa421c1ae93f51fed471630984f309e203841dd91c4a3170d4c8c5922b036e434a9ddd515065a0cbc2f1833f0bfa0abc46f93bb11c60f842b0843109b94eeea8a832d065e178c19f85fd25a2499c98e858908624734473531d8ed61da432290ff26394c8e20d84f0a4c31c440ec51cd8bde48641c4853f24c211a28c5c3532a3253ac1b048d1a9c654a43c74885828250123b6c047008a0bd212cc5f308d211b41c2952484af09bc103827509b9005e00b918b055e17f419f85e325a65454196832f0c4a23943e187c1123a44544a784fb0b122214468825b04de07dc8e688b923ae1e3c3c6878b0e861d8c886850f0a2610e421b876d0a920ddc12c8257277547362cf8353245624ac056951307ba1e3c20a87430836143c29f85a8910b0abc31294e3043e1e3c442878c870f096c2cf9329053644dc17285530bde146c2d48387085d462e00b9515065a0cbc2f185fd1286239431391cd11a2167c12d94d704de09cc4a781f723160d4ca6e878f0e86465c29f94150b5252fca2d9322a9bb22e4898892aa317096c31395192316140c89b51cda9c61e2c32290f91737487448e4b3789f6162c2b94017802e54ac4aa48858ec6131c2b940178bfa0cfca6e878d0d7e1e3c3a582af12aa005c5cd88851456096ca6b826f14fe07dc17e85e706560b1a442c2af264e0cac53f92c50a7e154c8d78ba0802f17f45c485e521f21894157833f29ba1e3427d876312aa1e2c88686c50f1e1d0c4428883166e162ca968a2b0b3e096c8b6827304de0d4ca3981f713ae0a6c289816504260d9c18f82f5239a096412b80f90876005aa96c57307ae2d72a6ed4dd230d54a62b983d509b915ce312859904aa15ca94ac5e726fd07f63c5910d0f1a1b8c36286bf067e17f415782fd0bce0caca9482c9252a0bc41799327058e12c43a981fd0d014e36107938d251919062fe82f105e6186410a81410c81471618082ff238954ae19f85fd23e30abc368c16f0da247c2a94c33f0bfa0abc17e85e706561864371932caa4f11341ab51f1863e15ac2b891f0aa4b044c040543b84b650eaa91c37308e154862f2858b0a1d547e1ee92f2aa3b096c137421b883a086a0fec1e703f9086e10d9124aa370ef4328551984b645faa8bc353053154562fe85e329f1086e0bf84f483fb1ab4351821b248207f28dcc619021246e23c4d45b0f11544e2cb9186aa0f1664a8354fb86a6071aa7cc2af067e479431694f929f554466c58fbb02fe3d8aa87c25b0535543619589eeaa1751cc14d45398c16168429c533d80ee4cf2a84c60b073a1282a83c597143514ee2ce853aaa0b496429d45bf89fa16fc8d755038aaa182c2ce839d0a6d54060e281c729ff0d4c99b54eb85ee53aa10fc599043d53f612f8272a5d70bf497554fba3ca4972a7cc7790ad644ac3c354f789ca189c26d92cea4af059492b52cf8a064b3aa7ac20f251a101413b49cd82de2732a79c59d0c16154c29b54f18bb615fc19354ef8f161914940538fa3ca49742b585668ec304ac18846cf820604da2b3c6cf062d15863b085610ace4e3c8bc54ed8af20a6aa75c21305e1146612e8518a9d3510c29e54e782ba0792a72c04d0096070a97dd2fb0efd538e1a492fca59f111496754e18df604da39ec77921fe48a457746d98db20c7a36ac73d0daa46baa6fd13704dd53762cb8b5ca9b7165c553523f852e092491f54d982a604caa6bc25b24d54b363bf87790ec61c94966546385720c8a8c5c59f228650ea897c249045515b62b8856d225e1db23b0c61f0ec21d8c3c5877f2639449e19e82af02e2518a3a7c74f224e462aa6ac2ad05994c9e1a1859904aa4c9aa69c19d23891d562cd83d70ea9525e1ee9496a99f15ec139531da63a45e2a66c5970c69532e2a08528a8cf13f4a33452b8b2214aa8f7d1ef0c5d532612a831ca98f0cbc317475b865a1d6a13ac58507ca0f9c13a802ea98713948b054a789ca111431394a7231953060be8ea6a767045c9d94131829e04c2131d1cf04c613729c7d38f0ef152fe313859f22854cb6369878d27451d6e996875aa37f167c8df54bd810a034404f444d8b3e4b62225c5530b51098e225844d04c6161aa5cce371e3606847eb4b338b1a2ccaa59d22f023d35560c78d54a95f510c9e446418c82047a880c0e7220152b62fe8a9ca9531b043c254a789b6528e2be85de80cb0ef403244db8566136aa50c52f0bbd526e0b88165129952660c18d788c6716342cd8632a92f166c2b95495809e014429e46ab8b0a09c210cc2190d5619faa49c07f044d523e0ce84c90ae20a22a46c1e9044d522607a810a84c7099c131802ea9030f9c1f2852f005e081c16e46418c8219faa3dc59d0b5151e638d85a8a8ef13f42c98572a8eb11142ef54678b261d5218dc4cf0ae20c6aa1ec16f13a145b612d943d287645b413754278566509aa31c6250e521cbc3b1917d0ade0c7aa13c25d284d518601e803904ed4b560b28171129517c62f892d4a8bf182c3a454599d22)))) (q (q (q (ReplayFast.packedGroup 6 0x18940c884fb0bca1d8c0fe937f0c2e185439f830105fe12cc25885f307b20dd450b8863165e087ca018165167a53dc4dd43758bca54842c581f7006a1434137827706ea094c130831f015605a406792ba87b30abc46b8925264e087c59b833701f60f6432b86da83fb1894157878d0bfa005c045821502f21e44323819109f617943b1833f0a82152c2a481fd0862218459e859d01f110c60fe85fd002e022c10a81790f22191c0c885410a7e10c207cc53f0b52106c2fe878d0d8a1db43c8864706d213d427882f303aa073c0eb84b101f252ca218c2af067e162c21887910c8e286c5b29327043e16740c092910b5110c63c786fd224a10743c886470f16443410d84f5031a0c620fec5fd002e022c10a81790f22191c0c8878f11ae249459b83d712650646157895d167628c4993821f0302448c5b04179a3ae0abc2fe833f011608540bc850f0bca13ec312878d03fa1b8c2b087630862064412d859f243e09bc1068273015251842f984f704b212b430a853f0b5210043e443698a7e184c99185a88323096c15785fd067e005c0458179042a143c3c686c504de07dc31285e509f61d8c21881fd0ac21e44323878b0d1a44343c786fd0e8617cc1b4952103222492287cb8d0da225721b4c5fd04b609cca39859f0536084c17882f704de44dc10694110be6518429f83690b52172c2eb80ed0a6e0b7c1e0952488970d4c063436984b609cc137853f089505e68eb946106d213840bc43878c4e140c2d0914286d30e1c2f98369055e0cfc3c886470f161a34886878f0dfa1d0c21f82150116005c29c819184b609cc137916d013207dc1a98191167626ec2f2850f02ca4a120c8d52113b6073c0b2819109e60c7c08484ad0aca15c4964846e8a7314fc313825b04e609bc225d4730b3e16a414d80ed226e02ac281945a870f085422543698bfa1e34371878f0dfa1d0c1b4843f28c2096c10a808b11da25742f283870a72249427b81788a7354840fb826e870f2574313825b0a7e15044b185030b4252fc2d4844d04e6249420d83d50132162c1f84369a3ae07f62f382fd042a022c00b833f0bfa0abc3c686c50dc60bc49bf8619042608dc29f84b103fa24fc4ae85392482258a10ac2af0bfa0cfc0458215070e0fbc10f86550f1e1d2c1b48561258a14fc8d787bb02de154c5c843ef91ae1b4451243698bde1e3437186c50116005c19f85fd055e0bf42f3937f05e2186429f82370962486428e81fd09c607dc1b4893e870f085432a83870f22191c3c7808b002e17f439f92c5251a44541b9853f0e961bf419f82af07de4c9c10f91af0f7606043e3855316791f1e891855316c91eee2a9896287df235c50b8a1b083a0f5c1f683ef09ea06348f2473f855e27bc4769327043e060487c84f514be1074533465581160cfc2fe8573aa0e461a1c3c5e705fa022c00b833f0bfa0abc3c686c50dc60bc49bf8619042608dc29f84b103fa24fc46b821728be258a10ac08b067e17f415794d7070e08542b0ca770da223b210ac38704b609bc0fb82730116005c19f85fd055e0bf42b085e70d7e1b8c16582c70c32042419584ad096224fc2f7843d223208521c3d4d70a02022c00b833f0bfa0e1c5338597230e1e4432394bf11da45b452f8353083a47744c84387a9ae022c19f85fd055e15842f783868ac31e3499691870656165c4994387887e179c17e825b04de07dc1398017067e17f415786bf0d8a1b8c10a82c705961db417982f126fe1864270832b006605040338237096645b433991c306a6033c1c3444b84b6167c9fb826f04e60d4c1728262882310749d74369887a085635f86e323720b2a0b9c59d0895022ea8a832d065e178c19f85fd01160854968855f0b1a0da48c392c529ae1e3c29f855311961d2c0b943698b1a162448f4215a5a6237a045c21509c2022a131d32905350856157833f0bfa178c045856108624c74a8a832f002e138c1b4911524f613dc131859904aa538c10f878f0f1a1e2c3c880fb0d5e1c0c3a586c50c8a191c3b6928122f21f1c4a2856302e205d49df84371272190418082ff238a18548d784b312b2167430593c9125a0e3420884210c9a451431f8215050d13de93d94610be6167c12d921f04de09cc10680a9014e101420183fd0b5214fc30a84ad263e11bc017811322760dc21b4c32d065e0cfc47192bf02e24b4445691d70b121e3c473874b2226486429f855311d244dc8d788c506a65462045c5e3067e17f4969808a84c74bb4469417987c2189c2cf825b243e098a045c08b277610fc0bc820f26aa13720bcd515065e05e43d7808b087e4eec2fe891f09f616241b488d111950da62f9843f04b645b41ad825702220ad416f4179a1f2022e9dd9515065e178c2fe808b067e4b448eb85890f1e247c3a592c529ae14fc2a988cb02e746bc490408baa2a0cbc2f185fd222a05cc4a284fb0b121cfc46794e30f1e1d0c3a5857328060f544a3859d011616a4203853f2759022ea8a832f119e087c31282af09f6178c2fe94e30f1a1d8c07d85890f1e15cc04583690f22191c37186af0b321eec3de8017067e0c4c20d89291fee4e040bc83010d121954896854b0a92184c27b865127ea034c9884ff7833202d4275835723be38e239fd115128a1efc93d9461067e167c12d826f04e607dc10680a9014e12a47fb873f21fe) (ReplayFast.packedGroup 6 0x4a141ad82990a02140c51a8a330a824b3a933c6d1042e285267dc5db0afe0d6c1908575250a0a649338ca919da330c67d827b142a0c5462f52cf97662b6c10b8a38a5934f5461c52aba55631d295fc3b1075e349295dc5010a0a4f9a955cc630a4a320a1bec5890bd20df49405291876e0ef468052858a06141c9e852838a0614141d1417982f2295a93acadd148e0cb454e52678a06093c280855d24ae01f41e883110bb2171423782d5241949969f0826ea4af14042819247849e491a926d3c10715491e1e5855ca4830f44465520d8afe09ba8f1c07900ee232a8eec23f01be0aa28ebc401071547162818505091e0e928dfc0e5010146e6156832d058d469612491a49633140c2828b18a34703f43825197a78251ca647cc8f0a16340a8c8c5d90b8a462e1e4846c8a1f31cc5e78c4b01b2050c2875157879e232a8a1ca8915061504542512d92d2257c2a0896486eb47448c183748ecb4bec31647018eca1c043bb50e788664a0a843d0ed1c86103c87348419082211a1edd1990c8a0f6c2d7921c909701cc03784c29083214442085e310a521064289087109612b4429917b1082486429f88570bee4eac887508790a62144843877921fe215c887c5972731421e940884e9fef06847f3840f1fdd13662078dd289af135c26c42cd86624adca5482cc807b00f4a384069878601a499f475785621d5a5d3c51704ed2e961049390973f013402884aa973317448ab4b8d85a24f0a341c0510d052e1e073933d06c12d6e5ad834b069225e25adc9ff069a268259ac23f27e9137e21f84de8c6f166431b4b0b867a4aaa565c19d1c7129f68d491830a5121864308ba494530f041d246058c0a421a4a9c5f30c4e15f41f394a08ebf189ca5184de8b7713ec2c491a3241d16e63bc86308b5b16e42d685b30b761d7a465c5030a0215723c4c6270f1121864a98b5b161621842c68b350b122e6488a8a7d0a0244b439688cb145252fc5c3816f1fed232e5ad8b0b065a0ab443085891732163459a8ba7264e17fc19b8b9e90c32d6c58588cb10c1294e529877890c32e9c5ad8b0b10c22e9c5ad8b0b171a15ac565878722fa1e143184b8d974e450c3bc90ff171a461a31bc637231616c4887518ba30e16ac31b514392a62d6c9c48b0aa283180c9d1512d974a2e9c3c886d716b62c2c56582af0c060cfc46593a2a233093c18850d58222041a843c59323012d6e5d2895315962e9c301945514fa0cc42f58b5b0c5d3fde7fb84cc96b71de487f94cd16b53fde1ee8b5a972316249854b8d8c062b2a34fc62728e907ee2f9803d00760b82004c23905461adc34f8651001207ea2b3c32f0acd2d860b892d70b7a132a5aac43302e2133a59ed1d5241d149e2fd83910b26149a59dc1f70a552cbe1979256963b17ec8964b1b8b3a4f2258cc3c5074514462c485110a192c460e7927495e70d2c4fa4ae595fe005c55c4aa5802e2a924f7c9ef0da12b5e1a1897a95871e043bf874b0dc6532c17492408a4f15042934a53a1fe46b2518d4ef23591c36386842894372c1450bc017158527be00b8ad692c72bdc00b8aac92bb005c5504959a9de474249fc34d069222ba20cc59d28be14dc1098418927343fca6649218b2e1664503491f802e240a489c017134510661c6841891a705bc8c848cf8b32233a468c6b10c75233e1a1863a91970cbc4a948c593fe0cfc508487b91aa46b448045b78c7618e42b585b690c70954a4b4861867e2b2a3ebc0f50f93050ca4f47c78c0653e23ddd26523591dc62cf84368edb167c2d4475786a20c8a39fc34b15311ca68c492e90c721cb42da83da8e471dec27a462b8c56464495f863b0e5a16ac2af924c8da32c6c58c8b1d0da217dc31a878b0c8a1c8c57285e322f21624588911514a64adc4894723963a1b4458c85f724ee4a9a36fc5ef0a391b6e2d791788da32c742cb8af28d4708c48f140118cfa1aa4008468d810a02da32bd2410a821dc232ad445252919060c28f548b43489c2809207090648ca2b9c757235d15be258917a8ac310cc8b845398a7e14ae8cb85118e824a02287d1ff267513de2cf825b2a1609ca21dc629237d10de3139140886306049b243ef8c02544a1ecc627259d0dd62ff852a86d307b49a343678bd2491a19bc55324310c0619e897c85ff0f342174287867a0cec4be421f8e521cbc3b1917d0ade0c7210ac075085d07f619794c70323475407d4179867627c20bad2810e46500a07dc2af241903e612a831681670dac1c5408b815a486a00bc08b002e0cfc2fe82af0c4a08540bc819123ae0fbc287878f0f1a1e442cc8255264e087c27d85e50e861abc36286e30ec6191c07d876d01f24dfc30b861506020bfc25984b101661b440c0887b16aa13d4210806b228a193c21d82870d460d9c986851081671f5c4a58337098e1b7c32889330166108420a40f9855e17f419f8017011605e40c883ef042a143c8eb878f0e96500c31285e509f61e343b181750da203e45c84175855e17f419f80170116064410a850f02f2475c3c686c50eda0fbc3c7874b280618942f284fb0ec6087c07d92d50f22191c37187d71296258c0ba8437086616741b4864081f3167443d854b0a9203e20c8c17901160cfc2fe857321f2518415785fd067e1e34362876d0f22191c3c5910d0dc61e3c3a58743098a05e410a808b002e)) (q (ReplayFast.packedGroup 6 0x11c2a28c2902761d1c542864d002a02be3538cfe802b005464d8545185204ec3a38033008e2a1432680f306de09e4067867b079a0f046808cfd26c2066405780cb17d9005664d8545185204ec3a38033008e2a1432686a7002a33fa353c0e3196500562a28a851852326c35386f506de0f341e083cf1a0233f468484792696149400a839686df326c2a28c2902761d1c01980470cf62a1432685cd0bb6174c28185c5167a34049f7836f19fa2b649a64b3d99361514614813b0e8e00cc023867b150a19340b08b3d08ea130a59ec0f30276048456cc2ef19de2b646594a858a0614141d488a5150a34241d883a319f92a161279156914b14042818a848a8b32cc4528cef0a8a2b6606f8ad88a8b326c11988a519de326c02380330a02140c59e864d07521514a2e8d08967b050c56cc35918e52a16a2e8c90914b326c452827b1965229664d86b5196608cc4528cff01c60a9a452cc9b196608cc02380330b4e34242a28a850c9a037c4524a85828622961af8c72913f126c1d34747846632ca2c9c047046e19322a2c3a925220ec4225d1c519f9100606f82a3a4c20a8a143c0d301be2f9205cc89f01720ce467d85db0a06141c1918287045a100450a9267192a0bac56c8c22880302e444f82870676151422583390bb60c8c0bc8a3b065a1404200920f0efe1b8c94a8a388a8b0a1c9914401962e0cec519428781720ce42ed8323050e227c2ba857f0a02140c28385050e8e2a0c96d829904e2030c109822903f600e4a39802f00fe0e8c2a288a508022eac5d78b6312be181c2c992b70f021de43a587252302547c5bc93a9171d2296143844b113e02e467d8503150a29a44528cd31a260bac1c88c39025a29ba452c44b0a02140c8a144018aea02e419c857f053207ec3a38cfb0172227c22588a50aea16a42008403191d151605c833908961d1c44f8cfb0a02140c52b86d1162e4c2c452428781720ce444f8545176626d414387470aea15fc59e4bb38172227c2a283390aea15fc19e8347142a1d1c59ed4d104e1151605c83390a892a0e2ba857f0096013c15047478aea15fc28191370531112e54185030a0e08b42bf80b90672456444f874705d20bac6118ad90896325a56ccc93113e02e419d8347050226d45f181bd19491d1e2818a830a0e08b467d8c950afe02e419c9159113e4b5c3a38cc4950702e419c8cfb0aea15fc2ed85030b8a0a6489b82dc914b334c60c82eb2591227e2818ad90a022b5456d8541113e44dc906489f913e330c05c83390aea15fc14c8ca904f6280a44fcadd0a7e229205cc0b9113e2b6a452d20d0a022cec56a489f8a0602e456c850115aa150456e8b3b24190bee17d8c928ecb176ca1c4649a93650f44614543810e492217dc2ed18490be60be876484c706ec08341fb8a06141c1248228817302e4131889f19aa53c467d8cc50c9217342ba85d90afe176c28185c505f6309c17c81fb05ba0b7c89b92c701fa06640d881bb037e463c622875f18de2fa4041814901a60a6c05b8a15144e19840b7869303b10be617c89f106a632b42a180d501b62fa49948bca8a8733ec66282f905f6309c656823f0a861adc151454399f633144f88cad047e0d4c9638c07028a208c41085010ce2150c3288ced0752232c087807b01e222922a1c8211506150c32842fb85f233ec66285db0a02140c28385c5008a0bb409f8c97045208b41489137045e09245f48cad05ba33b406a88211506150c91b42f999f633142818507057a0be417d8b3d192e08a41168291226e01ec5f48cad180a2ecc6138c450112069c99c4bb381fa229259eccfb198a0bec15e85010a0e0bb46138b3d114a01ec0a7821118012cf615e8cfb198a140428185070a0a03f460093e9042233b403f852507463362452c12f033206c40dd8c4518de2fa40698d3b0cc21a4c0ec8115282d1926026804f0c91227e44f80b90bb6229491d8a35914e2a2c52b832f11dd229e453833106562c8a453c96b065a2462452ca3b13e20cc446c489f8172112a449c5750afe545a225c5030b8a33ec2ed82dd226e15d42bf8273064e1d1c14d8299011a039422545398a7216a23a3ca3b142a0cbc46c42638a062ed405c8a350e8e33541a985030aea15fc1378273226e098a3a3c5030bb648ec44986d0817302e4280874729e22c5c591874d82ea2c823a3c0b90a0615fc2ed83270da1192661382ed192d15162ed83228173227c2a28255055e0c4c281850704f208b467d8595042e1b1c8d78ca9192a32643a3874d06ba0d5c88686491926318c64b8199063e0a2c06f80f70862022434986610cf202e49fc83911632327244fc2af0a0614045d58bb5113e2cf407c489f8a06224e19789648a8b140c2838279045a33ec28092cf192a3264121835d1926318c06f8149113e15144528bad114e150c8a245458a82151444988952289227e2808503113a227c5d58bb30a924512967c255055e09e42808503042e4b3c5d58bb50bca16242b3912c99f74a141ad92ed262233ec19d92d3193133ee67d85750afe4a141ad8299264714042818a351466150451c531199f6176c2bf835b064214042818b170da24c2e2a08b20a5a70d6c28185750afe4a1414c85db06424b4c97692d7196209f45f592fba66e09ca976ccfb0a02140c56a8ad90a822b6a96bc33b24cd4b4e67d85750afe) (ReplayFast.packedGroup 6 0x4a6c1b74807833206cc31e8c310cca03dc33e936086df315c2ec857d09ba15fc2ed832706dd1e8e2ec857d09ba03ac28085050b8a0e2c055846d00fa01fc1e58023022a515462b836f86de17342ec87a302de059c25381b313511e8e68f836f02de059c57689a908f206cc618436f9a56140c283836f16a51d1e00a8c5b19d2061460a84631a4d1bd635386f5189e336c0c28c0f08c6345a383c6a7080a345a37ac50322ce103c366cc4d0d9a118c68646cd981a061466c46a78a0214141e391d68d1734642078d0e8a2317a42884689a57631ea336c15f03c9199e1df92828caf15f422b815f0816151607581e48a1b176428085050b8a0f2c926436f8a4a08a465141ffa662026a01dc04b2595005600a836f18e602e40ff803a86fb0a0499c403b8a0625848e8878b0c8a14044ad928112cd005600a8c0906de31cc2a28cfd009214340cc803b0cae34041d7837d1992112ea07920c86fb112c0a58501196608fc9e9803511060df443e444b8296005460484ef19fe112c2d38cc919663424a0780df0482506c8a246578afa176422d84dc8a1b14342a2c57525060f141e085a88a1f056ca35450d9a0a005460484ed0a1a4b1c614450d802a30242e685d9022e1514253436f8076005460485750a02140c0ab836f098a34142818505033206dc0dc81b309ca0e9c5f68c4b19de30a467e808901ee335c18a817b0d121a2c33e866726c218f4680934919fd0dbe0f291b7253a03bc2ae85a88217055c0dc91ca8077341400a8c090afa15fc2ed8d030076116c2718d010a1a33fc08584ef18e6055c1ae835f2542335c6778321199248046258c29062a0bac478410b86de00ec2808503129e254435389550bca162432b403b9a060dbc0858d05002a30242ba857d0afe176c22d84e31a02143467f83b9007612c425a84ef18e6055c95081e5037206cc659835f19ae0c9c0db8c4b19de0a7461480e319920c545f6816b05020bac4038045047e48c201dc0151812340c22d8d011a0a138c2868cff077215f420483e90cda042c28085030d4e3324a2e8073078a33f4625816f02ce00ec5f680d70c7a1c1c214403b802a302401d808d0a1e1ae607e918e8d4f00546048d0308b6340468284e30a1a33fc1dc83e9029a32cc07184290e161c7425b847509cd19b668180151812116c6828015181215d4271850d0b510dbe05c85010a060dbc4b3896112b2256a1b7c8611a0a0054604857d1a06116c2718d010a1a33fc1dc84ef0cda31cc0ab835f06ba4a846598cc919de48040a68c2906de0bac41d450d8076140c282842b0806139c1d1850d27de1a8602691a28cdb15d420d85a88a8b116c681450f99fa12b468285cd0bb215fc2ed8c29094e11e42748af903820c82286c5cd0bb213ac27383a5837a129a1b7ccff021634142818505047e038c1d28bed0a1a0dbc024804519fa227c614450d802a302401d803128362f3c9f4808d0222463a1d2ccff01c608fc021836f283600f49f48cfd28aa312c207816f10850dbe00a8c090c9e45a4366830b03f60af464d93d51911042e00a8c091a06138c22d8d0106de0e94639810b09de33fc2018bcf02fe312a225c6130b4e3422085c5010a062e0c5c28b890bd216240859280874b00546048d0309c634142be81572542079490081b9036e2fb46778c290aea15fc1af8cb3053a332414082eb13f10dbe4a58501128a16242f48503128e4a043c087430a1a15044a441ff9896060466b410b8f021d0c286854110c102be281850514510056057810b280e07fc5e780eb021217642e2801503ca098e0af846e802b0d740ff8bcf007204242ba85d90afe176c28185070a0a0054027822d053a02340d79312802b32cc00a8cc906ba33bc1b781090bb6171464d889304f60ba416f89e883ff02bc085818f19ad02be00a80af1991042e0ff8cff002a33240a28263185203cc1b7810b0d4e03cc0228cff002a33240a280330a06141433686730cf2470c1d48c91075a33f41d2847502420bb40fd8c9a84c7112c33980151992051462580f504c6042a225c1ff19fe1a9c01981ff19fe112c00a8cc9028a470c0238c9b002a3324280850f05ca322c16187a28a1f04242ed85030b8a44dc170444b87520ee41d6844b1a0107fe00a81ff0212176c2e282de8403055424584c283ff312c07a8015199202bc0a2836f021619cc33786b90d2a07fc6398cb301be07640cd819d1a0a30a45f690e904f20a9a0ffc50f1916312c07a8015199205141b7810b0cea1b3433986a1015e140c100930d193623a40ff81fb1a1107fe00a8cc9028a07fa287cc4b01ea0054664814506de042c33a86cd0a020b946598c9b228e0ba41ae8cee86df005466482638582335a057c23f1965005600a91eb189602bc5e781831966057606d9424815f312c13180af19ae03d400a866f030a042c15e82c527c2322a057c15d015e03b401c80150d3a051c09d8d0118520f348a484bb1936092c2a24263989603d400a866f18e6501c0a1810b057a4f8464582c519ad02be08480330bb2176c283850506de4a1464d8047015e32cc119835f18e6050c37a8cef0e8e09e413e8bed0096143c01c80e5011a00bc13180c48a1f0d7c9428c9b196608cc023836f0066143a3a3c36f246d1bd6119804704f648da2a2ccd726a2322a1b7c3a91149005694280331936))) (q (q (ReplayFast.packedGroup 6 0x1a862c580bb002a0d7c01f84630bb6171416f920d0d1715fc280850704224a741b782728177144405d801517ea1a2695d86f48caf11e45fb920117b9144600a80bb0b16195c5f2925717ce140429f85750afe0d745f5829d234a2f8c13d82e9140214444fe4657802a0f2c28085050716162c01f85750afa15fc02580e70b4e1a24345845702be102c8e4836f011a092432b80c48d1700542c586890a1a321a344c0e7009615fc0ab91c9049a09ba32bc35d0531162e00a865724ae1a2400a80bb17be162c32b83cb119631ac633823f18ee038c5ff81450066141428083cb0716012c01f857d0a0e09241268c6318c24f7c023868b18f2115c205808d005e03c408786730cea470c9bc8feb05da471460e468b808e319c0718bff00660ee435146578d121bd21ccc24f22a90dbe28385050096023401781e78bb2176c0d78106817700541b780bb03ce140c00a91670b9a15f42ec85010a0a0e64345865708be055c23186a10716102c075920109ba129c27346a187961bd232bc5d90b8a195c28085050d4246dc1c593c1190d1a8628191670d1602b401f85cd0bb2176c2e985c503661b9435086cd00de43ea372c5cd0bb2176c2e985c500da03ac87d46cd8afe176c28191670d1606e419086570bb217340d984a7015a00fc2e985c50d4243ec03980710f9e1eb454187b90f3a1eac1c8833b19e11a8632b850d0de9195e28191670d16140428283c9071615d42bf85db0a06171432b81b9064202e41af85a905be119c602866991d6236c00b88dc8a8f1eb43ea80170f550e6600a86a7190d0806a07827083cf140c8b3803f0b9a1764280850518ea103c63b8c7f078e4aec353838b17820fa401880d101621974338871d03ce117c63c83af04023074253847920be050449d822f0972151c4658c82840302b435041e78bb217145ff846d00ce080460e40bb86de02ec00a850322ce140400a81e70796140c2ae80ad0aea15fc1248cb5193a0a6c13e88cc83cf199c68985010a0602f6497892d0a8224c205dc36f002a1d1c1cc80bd0dea02ec2808505078e0e2c1f493330332212205dc6a717b62f1c06a83c70d4e00fc5df80bb177a069ca2886650ce219f441840bb977e022412080d5076203bc02180ad009a12ec0a8870501e203f45dd942f028a2f248a4824b178a2f0c13e81e701764d2c3568668817b02f406880d50d9a1a9c5e340bd8a0214141e5838b07d21b9432e866501621b3495d80ef0d4e2f1c3d180bd0332201a3d1c27904fa46945e246cd8a0214141e5838b015a1b32372c5010a0a0f2c1c583e9015a1b940cc93330b4e1b365e8840507e61ed4a2482490f461b32418c06701ee2eec9b088308dcb02b4372883b010a1b34424d2bb01de201a41dc0ad0dca140428283cb07160fa405d866323d602742d386cc9063117c5e9480787e60792366c5010a0a0f2c1c585750afe2f4420287b507e6233436694488dcb09e48d286e50f47327c13e8cb68dcb09e48d286a70dca00c45e2827d178d1b963d180ef04f246940218c93050232641ac8c95047e1b943368ca08f4703bc021827d050a32c43d1835919551e8e11a86e50cda32e2372c3af20390e66280850518ee0f1c95d86a707162f041f48031010a034404e93330cba19640cc8661017609e41cc91a518c609f463343998ce21b940218c8307621e8c63c845f17fe019c60e839918d60514121865087334a1464183b1071a4aac1cc8475276d1e8e1d880430bb21714256905d08da31aca078c61047a417c9638c1c8e8f0dbc20d8501125a1bd429f851112651c1e2ec85010a0a17148c5838a8d9b092414d436f802a0dbc61d8c7b08c62ffc0c28c6e8b17118c63d436f802a0dbc2c584630d9a1c1c0c2818317951c1e5dd8187180d1b365df80150b16118c5fe818f1889162e056803f0a06459c2c5807307960f248c8870501e203f403f93ed28121b3462b46f58aea16a22c5c3f30bb215f426e80ad007e15fc2ed85010a0a0e2c20580ef0b16117c62b81e501721bd40408d2703720c84420816f1062005c43c46f58b9a17642ed85d30b8a01c438290fb025a4d222c5c57d0a0214141c5840b01de0fcc28191670bb2010c056803f0b8a11b42c58071045e1c1407880fd0d9a314c5df8c4d18360ebc01880d10282190c33c8f2526c11b360218d0d17aa347c618803101a20ebc0d38141245e4d822c5c5d90afa1404282838b081603bc1f9850322ce137401f84bb01024fbc62b8d0d1a3e30c423c94f110e605bc42443f3807e1764280850500fa01ec037807502be1e8c1c5436f802a140c8b380150d9a1d1c00a86f501d602642e685d90afe176c28085030a0a0dbc22b8405071601f48db92010372129c19080b90b1618041f98aef164e2d745ab8b59065e16342f4859127790fce30083f30a062d948e887910c8e13cc2588b6687e7140428183f316562ca456f85910b121c1a1f9c58d100e1e043bc86fd21fe49b41f94807a7124a04578458b8a02140c5a38b49164a2d34576858b0b2217fc383c5e9065e4ef21b7c6f501d61404282836f08be0f240af838b24020794383819901ae130c23a8c57182230c498c911f0ea51e8e12c883a86df1bd43d1870701d6315c68f880706de1434421c15703c920ee2ec85c5070a11b40ab946902290dbe37a87a30e0e315c68f880701d6) (ReplayFast.packedGroup 6 0xa1e0cd813d2801079e22884610bbd02be057890883bf4a0448840af922a24642cb85f70c6a1e2c2f786451222018e940891680c3181c2df405fa52a23c201cc03900be30b40718c2480bf00e40ef805f080651cc5ee80d51849017e618803980c20a1c06780af02be07940cc803903be017c9a4847505f6047c33d86e9017600e41438063002a17342ec84ab036e079ca32836507d20dda17dc0f100760dba0f3ccb501aa2fba085c2ed28fd02be030801506e617642e2846880c300e414381df080651940ef80390806033c05580230bb617142e685d909c61d7ca398393050e00541b9850308de055c08a810b05ba083489b915700c202bc5f9865703cd01861c9806300c20bec06a8bf317d62f9c5fd82eb07510bee0318061197232ac66182fb0753184c9be439386be0a1a1b7ccbb01aa2fd201cc3a9050e077c01c839306de4ca21d4c1df075204442ba857f04de4fa42d443a980760e4ea108be501ae32da143c1df007e0a1c01d8bdf01aa319a143c219007e077c01192ad18f5086601f8c7701c6319a057c47501ae035465b8cb9015e11e465a41e797ca2fbc10c9420807700e428385050075077e0f381df01b603445f2803f18ce033c131815703ca06dc65f4263802a0dcca0642018b9a176410084a683bf079c0ef80dd01b632da0efc1e701b6034406783cd04c62f9405d815f0b9a17649ac81df0955098e0f380db007e319a10cc0af04030f049f741e783ce00fc5e08bd704022ee40db8219002a0dcc2ec85c504c5086601f8bc1019e07920f3c1e71772080606a8bc683cf00fc5e080cf17ae055c0efc1b703c902ee281850508b902c61b28392813b086408e403f81be038414386a1196e02349568cba802b005405d803f03ce1a8201fc015013a115c05d845f0e0e0fa40ef8201002a02740ef80bb0d4e02c41d4935f0ce60fcc331845707924714686804902aa01340a18033007e345c1d6874723862fd411791be8163005435380bb03be050c019809d08ae02c43398d17197630c40228d270f4a34341d691c3048208fc6959257199902c60ef8015013a115c61880b100cd0fce0ef80bb0cde4d7c1d4c015013a115c62b420197aa036462b935f25ee076a0f3c6a7013a115c34d80ba83bf005404e845f08ae3042058c015013a115c05d818b19c5027600a809d01620f2c2808505071610142bf88cb049a09c20edc17f291502c600a8689013b02ec0ed93e503be169c05d80b102961404282801503be0f1c1c583e903b6140c28386a107e608a41178bd5013a4fbc894868b1856028204ec0bb03b6077c2808505002a0f1c1c580b10b8a0fcc5ea8503226e079c2838229045e01ec11686a102960fa42ec846d007e03f41d7812f0106030c04e83a904010fce0ed8bd5281202ec0ed86a10162052c2808505002a077c1e3838b07d217642e2846d0a060fcc9f791290d16144405043f381760364018814b002a00fc1d78083013a47ac6958ca3077a164a100c20123fd0ea628180490086459c5f74201802a140c8b3868a81631404282801503be0f1c1c583e90bb2171423681db01762f4c06c840b0cb219840588cb907522fcc06c81fb194209f43468199034208021d4c1df002a0f1c05885d90b8a11b4280850507160fa40ed8bd30176036420591eb0d2a012c0748c53075212f409c83f3049e472225ed15f01750ea60cc819b04034b1c61740b18bb2171400a81df078e11b4280850507160fa40ed8bd30176036420591eb075200c469280b10d1632841008592881702740438c52840315fc10083f28163077c0ed8bd307521a2c6928d0b009202ec06c80310a02141400a83c707160fa42ec85c508da00fc02780b117e603a46298cb9010e090404e858b0cba4f5420582588163036401885030a0e02c432e8229081708bc12383f326ad0ea6333801483bf347c05d8d17002a140428281db0afa102c1c583a927d6052c25e84b70e3a1a5c9f280e103bd12f605d8d17002a140428281db0afa102c1c583bf07960ea403f807d0e0e34ac25e8243199a140c283940f0452321225ec4750d724fac2808507097a00c40f3940f04222f2415e861323291ae6a378c2a897b052c07093eb23861c7c25e942b27d64ffa0edc0bb002a1a9c0ed869b81c2345a286c69b18ad0ebe02686b883b7076c00a86a70de9076e00a850322ce343468f80150796143405d86a727d6076c46583af0092052c117824d187e30f401a93d30ca6066423a84790262306a0edcd1f0176005428686a727d6076c34dc18119c5076e1d780490176052c00a83cb0d4e076c465822f049a1e7464641db875e012405d814b0a02141400a83cb07160fa428184290e161c3c38e869b0aba119c25b81db045e11d423c81990ca204c401a8c208f3b00d48fe4747833a18f2372c3af23f91a8606f80d9178d162e2c5864d23d602745ea468ba57e342c1de8d128b17052c09e8c2e8a2301240238c9c87e7052c16fc1491995079e01a8031178502ee00a858b0a2202ec35080e7009600fc2ed85030a0e14142e283f30dca117c1e48081100e0d7c0f382df005e1a2c061822d04a11b96372857f0e0b4ca413946e58b9a15f42ec850309ba06d40d781b7094a44a49ee835f0bb615fc19086e5127a2dbc57e816f18ad1b969fe8d2a8d9b314c62f861318851a8e47b80171215)) (q (ReplayFast.packedGroup 6 0x2cae7f38181217122761ef8370913312a41b8428785da0a1a44bc031006e36946c686131b45223e0188035006e00cc7418d3f080a3a02166c5eb05991f362f587cc90d7082c9cb45138a26223a3bbc777230648a240dc7150d790fbe1a483ee8f9b00d4019832d29a91d063e688988a27162490787410a251f3644e886b112e178c887878b0c8a1f3495b862f10360cbca2a86d08dff4a9c37f92a88a2700d401b85e90a2521be0d4813f05d621bca3e91469653037c1434b2584660bb4160936895fb08ac116807f005a0e8a1d7d461075d254ea3089528d07518434144d7a8c2135a12cd46104b12b66a3094ae95875184a744a85a8c253da541d461274d1c9ea30872694a75184a534a29a8c252024acd4612885136ea3084da8977518425d452fa8c214ba223d461088d252ea3090f4928f51848ed4945a8c2442249dd46121ed24bea30919289535184254492da8c2463a485d4611ab52346a309148919b518489d402fa8c200ba040d46101012316a30938a87df085c1f7489f846608fc7024883918a0d241a18a9890f31764a91801490e716242f29281158646aa1f7c60523060fba265d1fb0995171e2ec85cf0baa171ca7048718aca15ac468917890df04fc08e4867831641da41cc15f10711b5e06c86d6850f03dc14345bb8c3e16ea431c5dd1731149e2f285268b4317bc2d046238c46218a432c5eb2371217e0a8920090b703d443740b1875602c2390c0d30e4121662f9929285bb17cc16e42e38be60b8a111c0450445211e2f99342905f067ca4743678be60d9a40cc6232599204e2f994348eb717ac3ad4801806e4daa1f5c5f32749076e1f581da8fdf0cbc8f743178c8a443415693850aca0c5a3f6ca5324391e8ea308389088612a48c980a7081913663ed87af254e1f521c5c19d1ba5049e305949480430084093881310c9049e0108871100220bc4454021824e216c43c802100e61fbc26c88130fda0e2c43984ed110612b42df87f689b321e446687ef10321e8c028804b009a136479147a3908e216c3f7806f00da012c0f287af039e1e8c6fe481990321fba423c85b0fde20be20e88188f4308cc3d048198096013442f47ef824e216c010807310260e2c42c87ef00de01b40f287b52822073c6bc8fef07d63f82409c8cd10f1049e43c8127108e204c3f788190bd620bc3c58645243a219c42c482fa5c620ba409c89f108e049c43c8873102613b242fcf270f4638ea409c44510be4474409485f80a22374a79885f23a21e2c32292b70f5d2376222911c913f216c42381270096013420e8f271c761e8c3f385eb243a1de487f910f0fed1e8e02887a2908f515442387eb0fd2005c3fb4847824e227c42d945500a2012c0268847083a3c9c71d87a38f463fda44fd455024e227c3f78847908e1dbc3da489f90f2227c3f688cd87c20e3a44fc85b10f2227c22288cc8f470144025804d11ba103c3d18f2291bb0144025804d1e4e1e8e0d6835d0f452336037806d009601340f2911d2422073c3d74127824e5154429c853107a005c4514127914621b409387f8914b005c3f5412790b6443c3c686e30d8a17dc43c806f00a20134038881f024e111445284a70c1620f4188889b06960bf494a82ab05e2149484c48a58bce12b430c82fd1079049e0378051009601cc2768875098612c4093489f89da21ca433c3e12379216e43c886721f221842fb94cd0f161914430885b254e221a444c14b02921862441c44500a2013492f887d8b82129a43cc4eb10e6012c02687ef1c863cb40d081ad23663fd2439c0510096421a437c18524110b862f982e09093122c951484582a604bc09a849d0df520ee87c84e682bb061c0ae4839a36e130a418c19b023d20261b283ab06f51a9635292ad08d5201e31482b127851e8e8648e37081e43320edc0d903b51e761d983bb21b1048ea3e81228f2f0a0413e903e8f2b3864705827b1c6d14e613982770af607dc29c4793876a0dda39cc141027e427a38fc261014e09c2385c9d9133a0cfc4d647078282047a36bc17f0f264cea35cc6d722fa1cb43c284cf0ac618c2358c27704e607ac10846a79be23e8413e8faa8d43518402692048d370bac68e468d81f64754881468b8b0a1022344ce1f04fa40a2333c2ad264d18de1a182550c6d162e155858a8b6f44ac87f83450b6d198e73c8eb909de3aea32cc5e92439195e237843f09c5181e17e82ab058d17b688786b1254d16fe8839117221d164e2cb93bc8b1713ec2f64533a3a615c45b04511834e3b8a238c5dd08e112f62ee846e88bb3cd46fa8ed886db39dca4c8f3c8543350c736817f1cad07fe0a48e9a810b021406881ff0d190a4e027804b0b0a15e415040b3877e02ca111c0431baa011c7778809186e30d411180e906da0a341498587288216a21b6c0431baa088c0728077008e3bbc112851703de09c2111c0431baa011c7778809186e088c0648027004a024c04a853329260e8a111c0431baa011c77788090082012461b8c35051a0a4414987191e3a161c06383d528820db42d4841b0782488c1d0853504461174437879708264c5438184ad0e7213c4444445d901211744168795067e510c205884488bb010c02484130b2e1c0c3c78635221e180c41c440b857250e21f9c0930b0d0e4e07483c1286e0e8a1b7c3bb246d0bee8b792db0449) (ReplayFast.packedGroup 6 0x117622e8c251bae06b475f4c4f989e31ba659c19b03463e0263bc14318ed32c611c823f1f31313e0718c4e9953090411c823f19424032652cca11935042e07b810a99434f5c3414c9b8476090c8024c998092011c7744c97808e010c6e14c8b808a322a648cc911eb206b47604c918356069c77a4c8d89de420a645c0431b8119ae121866a83ff30340ff4c89828a050c09d8ed4990b013c0404c29984a30a40d281a31b7d320e1808a0298c7083418682da81bb037406c80e11b0d03766b580dd1f6503466318def01a235aa63fc20505c131de0a4813d1c9131ce02580e5010131be98d93171c29318e06c80d31a61318674382851b65317e4ac837098b70e0c297486f828621ba14dc267244a0a6a627c0d51bf131361d690e4877f01441df80809897182c89b4c45828607625cfc04f173d30f60218dcc986f035406d8d2c973f14bc01781e905c521be0a3813b1dbd209609e814b1c9d1b2e00f80808cef035406d8d328cd70ef4365449b84f60a046d84469893604da1d0c0f710dd02860508c810742189c68d84ef1a4634a4271845707d2341c1d984691a220d941bb86f10cee4d7c62e446980d2346c0708c5d186e050c0be935f033652721d0cd1b182e13bc691845b1a51019e3a992ff00cd0cce1ab83608143346c3358b9f0142189c2ea85c306be0ccc1e283cb227e11a42718d231982334468383e901c608fc0a68800866715dc2d440a1973e346c313835d06be348c6608cd119d60ee4071823f029a34a427180a11a220e840ab833281430fa402488011a0e118c2028c1717b2063c05043a18c4e346c5cf8d231a5219ac1ae835f19d6138c1f48cd1029a330411f80e3077230f40f2882517f20e8492c804306c6341c01b924a987b160492c92a0904b33440a68cf90c5206bc62e8223186e0c541758a91104a12c48b44b9f8cd64d642bb83d10b5119ae675866b06be0d74199ccd118ba305c67c82c1028a0cca335cc3d258e311433585d50b962e7c1af85d70aee078c9ea808105ba09342d44c458aee16a42ea85cb07a20f142504c43870a303a61ecd290b96175425584a50cd6160c2bb8c3d0b5200f41374c3d8c4e16042718457254119ae2ea85cb02a2057c25240b1881e18f433580b095e735dc0c38f3a932f35ec79f81871fa51b862f982d30bbd1a6e34d90550472402234dc23b047e400a341c6830d36090411990308d371a0c80d823720b11a0e11a8243047e40922e3c2c1058a401a05bc1d923ea02da24ac4950b8d19d634183d124b50cce0c29489062a19d43708332860f04ec175869b28fa0c1a431c2b910c525ce5798997069225ca579c34d15e51d76150818d0eb930ee30584a698730bf410b8bc4986b06140c38d3c854335bc1504c299d8a3cd40d08de0984b30940d5819f03523702612c45d033a066c6e4400d84fa0032288cbc30a22066c6ea4bc39e7e14446ff47ad9f0a3d3c5e18f888e770ac448b8c2505621eb447889190e761e2c32294d703bd309e1c0802e984b0ac44788919119230944888c270a7e154c60886d0984f0ac461292c51221309615887ad11e22464a77873a9847443c4844c218256058a3d6cc2105620ce43d688f112320d2461188c89843308419f833b11b21f8419c8c2385660ad42ed85d7089a24bc8b64c21920a0d0c463833922da24141a188c70b3e1eac15982b50bb6175c49792d8983b0cf448248ab91560d0419e88c6915722ac19d88ae97672ecc8874c1b8a02161a60cd12b21fe0abc19f9140982b18bc2f1886098234b0c8d64c0f887a12fc2374c0d828e052c0a68e6a981303b41e394908df3145c12486f88a2306742884c078c122412600ce591e6a06246ae41f183e208a25ffc33b12092ff608b9211033606846f44bfb8c9226d25fbc4e7219d2fb6014811497d7180c2ff860115692f761568bdc97d3060c0bf8e6e82c707840b149cd97ce22e44e689ac97cf2f9c487816716052f9e0b2817112852f8e58c84a697bb0aac54a4bdb809e09240404415816a10525e9c34911911c2e385834517a524364a6890d067e23e25ebcaa7067e2d7a564cac9067e2e8a380ca91151e2a543808a8c97a72b3c19e8b0e97a32f444f4834d12fd2f461a4834b12d92f3e5e78b0f159e0cec5164bcf979e28341a48a94979f0d0c19f89fa97972f1c54e834d13292f2650a8971069627ca180c33f06012f1e1a1833b068226923a7c16f0e9d2f1630182f086df05bc1b74bc387561e825e0c1c529f603225dfcecf034237aa5ded0c721ae142c8094bbb851e48842c34bb993d60d344c045638ac616bc2644bb38f22191c8914b998bd60cb43e34b8f8656199a5c4d00f21160b0c750462b868a05c43154b85819a032c012807704492dbe01193b492a70f944a94b6589ea1dec3184b638bbe11a41b9801496c34af40174b5d85fa17f430c4b57849a093c170417982f20cfc1a489ea96a7092c13b46f985ba0acc112466581da09b4a2d86f8862f0cb418b463b81c2186430a888923c1132e2bc83fd28b652aa1b7d269155902762d585b50995004655686390c761cb4977400f84820dba006c2330022199405b800d001e02722d0c5d10c4e1682556d2e91559121e24384e6955b1e4431d87910b2e1cec556431f855e05bc18f4b4d8b7a0c625a4c16f0fdd2d1e0f181e101012cf61c18111005d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28be51989fd141e005c5174eed9dda5212777c5f7270e185a776c6270af20f949aa92a5289e199403a85a92682497c23585c10be60b6408a48d791ae543450949139226278a293cbb717022ebc5da8b6b0962149a775c35327ed3ba63718ee596ba2b7276bc6010c062ac2768ced708f23f2a39ccd690e723b82763d0c11fa213bc85e4ead9d5a3fd2760c42d0856020210ac07d04293ae612e802e9d5b43b427790ee9d4b466c9df4e9b822249ec0174e099c122c3274acaf7083a2ba2746c5a50b0d31fe1868c7e9227244c4d943298afe176c1944e87947647b45914e839f023ac40c18da09d031c7c6134e7da512443a63fc2b318fd39de0538c269cdf005c47c4711a3ba037c3884e5d973a2c2400b8ac6923f247c4b54e099c122ea272bcb0d161e1b4454a8873161139463058b1a8313062473c8d7b03063cfa6ecc017133936e64ab8d8791f6005c4874d2f9b72361c13d82811a5d361e6c38d369b73126c0c18d499a9209ec1408dd89a93378413e8f4c8937126c745827d1b7106260c48e6502fe35220c4c18902fa3592727c5a5288d29fe56682fd14fd38660d581ad1d993856059817322cd344e1e883cd0b5114de2ce85570a6d33ee6898cfa834738540d181a11c6d385678d81a51ba5344e68981a303363dfa689cecd033e3c6a50dcb9314362e5a28ac3cd0a291d6e00a83b70756344a1a0c3410eb5382e2fb85e725c60bf49594e09802e2b32224d17d0891380e721819d1f291dee3bd84f296cb163420e8b649bef08ec8a245638c62158c317477b8ef64ada6fac59f01824b6a6f1d0ff236135d690785890c461e025d0d19b233a18ba515cba114550c061808349179132466488d749baf16042044dcd802e27ea6e4c9592895370ea398dc309c5371649a89311212005c47a4dc19b8209f47684dc389ca07125e1c753023e03dc7294bbf8de60e5a288c511177e2f0a5fccc8118ba06745fc4db3a31a138a6d8c0ab012246326d2c0f7106133e667c8c8097432ea45868a7f24162e826d1cf91033e433a64dc8bf118622c400b88ae85774a7c15d41ff828607fa180c33b060120c609e8830846308c499a413b82764dca412c23f193515160ab85448f43050c41244cb8b02132a2fcc0470f410be62f582f884e3096c1384009806a002220cc60b08310d9e2fc8366801f038c0074ad98c162b62529c5f314a528a62f98a289587182c5614a858be62a126bace131b8a06a46ed4cf999f2067c62e4c13982635d463e4d9b869a0d145e44ca18386122c0e4423d994208f26c6c2eb05d23bb26c3c27d1afd35e606980df1c3132c62f79382847732c47cb823b1f5535de4418d7716420cec56d4d77910628e22a3c5470fc11c4638881dc9aeb05f462c4d6fa79e07126b5d0c51f2a06047fa4d1b9ad6346c73b81811cc5346e6b5818b1a3535ae7548fd102fa3dca6b4c149027a3c0a673cdab1f2a05fc7fa42d799ce060462c42bb8a2e08b415982dc83e70b5c15d81f304dd356e4b8830112dd1b2e16b82bb04a21b2a6aad46324fa04520f7c1ef04dd2c965928ff49a5b137c2714c37961a0cac53f40d1986e0342652cd6d1a5a35346528d68858b4dec0e242c3858a0b0a6a1c52f05c50b161628e8d057e39f261bc0df186d34fe0c181851b2d313e184852e984b30946274d33846a08c47fe4c35a0fa30d406a8e3a9a3b380c207901e993300dc01a90148f2f1e5c7648de5035a3dea3cbcc990f2e373a64cc1ab034e3c5a61acd3320f92ff60c0817d1d591d766fb8c99033a066c6e5436d8eba0db21c5cc3517fa0e2c9084797835238ca3cac7970f2a34748384b259f2a066c79640f381e62c9269ecee1035a37f269dcf8f03363c9a699cf272136410c71d8d03827e32921f1c68b0539025e1f180969a0334046818d9702fe3dca681c1811a0534c67bb8ead0306366a694c26b019134962be8406881b15f42064c27925e309c44c4b6184d2518c5b04d1f8742419268ec2852041346e0c28f3c9a3314bc8a84ab58bf617f42fc8ab4858b0b0c16282c11ff932a68a882db0bb60de2652c2ed001930f60228c3c98df1a0c6378650986b2ff4766423d994a32a47fe823d20b11d769098e6302fe351a150c75d054230d46aa8e509a1f39744008e5a9a130cac1988a9a9a0f01fc9ae4d0582922002681c18d1ac534067e88d79030e3cf267fc8e512aa0cb44874cfd92ce245419688ea99f73b847eb81a91e791e5e3cb879499e33a540c28f5a99df35d40c38f3883cf17bc280845f0a42056c8ae934503cd33b620380aa99133a940be8f6e98ef31dc6444cdb84c2032230ec17d19b5186e0ad92388b57186c2d5861c8d130bf4344904c85873ffc82582c31d1d33ae77e908b05de409a674c2d7230a094244cc899005d338ea5a85ef0421336e622916526bd335602480470086382206ec0dd19a930f60248c3c99b30eb41d98f1e99133224722813f1cd5335e117822b0d0532966548ca481bb037c06e4cd581ba038c06d8d7499a70f0c8e3479d875a1e7243cc5c510f1334666890931e2e0bb481e4cd199a23c041748eea99a30bac177902a98530bac177902e88bb30a422e44718b9211c2662ccc51d91332611f82331f4133167a793351e85330e01b80351dc932fe91682e4992f011464b4c999bc606847634c6f808a3262612c0df18dd) (ReplayFast.packedGroup 6 0x5c2f18ac91562157c316474f9dae0cbc43080170bc62ac451f82ad271e18b42c6885b066e1f22316c32f0c5a1de487f922917ad157e2c6855f065e216c3a78b2d240e2d145d08b6c8e9f1d3c4f69207243214fc3bb8b5093db54641098b2707220dd242dc5890abe216c5b9874f1076489c5c1459190c2178c197938f0b220ab42b2858d0b122d2452d8a79240e29c22c8d38f24ba0ab42c88a7a8c6f0cbc76b8bcf13da218400b89fb0c6e2d662c685890f92445472e49ed93da0ab41578a3e93db4c9c9c785eb13d92ad69ea846e880f14fc60842c5858a21848908db8858b2ad45ba8ab516b20b1468d840728e6139c6b742c5956a2d6422c84e3014e0a7c2738bc102aa130c68985770aea167c2ce93370c1a0b125d1c59d0c192dd6150845b1a012d668908ab521f20a7c17f8d911a36115c22c82a10c4e0a7c055826104de07dc048802505fe341c4308c1b24d6382472e85e310b645e429587790a7e150487f947b17462dd49148b58983752d410885a3183516b62d686329b23056c22d8d912909101e287845f02b636442034dd59c6a005c7048dd5157938d657c8b0d21ce2c0a70cce190302061473d4e199cce062c7a04bfd9eee2ff47ea4de782b6334a3ecc7d9171537568738ab09ba7481c3e44d718ba24dea6a2c22126e9300688a8b0897d330045f48d7102fa35126e8d2270156024426f4d91a96e1f0a55ac35d26922ad269bce39212e41cc78e90411a0703546814ce185020a148114ab5956a057ca5b8d36956b057ca5b93590792218467084ad1569362e7ba9067215e196c7174ab59b7216a42ce922d1c123974940877f0dc6178c55a8e570c2a0cbc2a08ac9215d33869a48ce09a7b3db475081831b213386273815f19a652dc0f181b719c234de23b832499c343e431393590792341c430815f296e1f0c37a948508b2146c6708e091b7251ec1978e5699c311dc23e886119c204041158e09179e40cc42d905b1dea389c13e8a2c99c32184670860d0b3a513a67fc7c109b933ee70e865b2095042e7b6908b1e0a42c4085903299cb362c74b81831ec533863e48bcf214932ce5c5816f161d320e69794588f83189c2bc83e1289d066e3e0819b1fb130de3d0886f1ce9211e0f5884697973dbc85481a91e152d8e64386e104ed2d4e2e285db0bb22d8a599cb331c6e3c6c0d38f7e966738646f481a91ba520c64188b331e32069c71a4b33835206ac6e8482f905e1c840d48dd4959708fc924455b81b608fc0ae45598ab6156404048319bce3df40d68eca905f06ac390465b811206ac1be415d8cb605723e1c5790b511f060cd8ee28e4338e47c081a71e390f2e1e58bda8dcb05040a3814d1c911b4e06d80d51a6d0d1e1a38bca89d3011c0218e0c89b709ec11992368993100c050936e834b06940cf8aca834b3e040d28dea8337066c6598ece8903533c2d444778af616a20cdc19f03363c7208ec20303e903d607a811d09ce349a08ed1cf01eb11dc08e80f5127647046b58957126e1f0c3e088fb1286498c30084330b320d248c3878f0f1a1e2c357871723323e547fa90ef21a613240a583510ae222e408d819d105e120414580df04661b92262c4a9252e00ba23bc0f5023a35ac3de425789b645420bdc16f1ee5047627380f502f6047412b94bf1e3d095e99b8d010f7905ee49d912109d1047608e80f5279e346c3de411d89ce13b40cc80f5098a095c7b990c11fa233846728f0f1c5a052c06981dd01ee022434986610cf21a14390811d26c220c40bd80fb055e42e430484770da649643b185e124bd095e07a88b70f7a346c088843f09ba161412b4b299c12218254fd0e71285068e0d18d3d297128ce2f492d0916f33fc61b8cff065e0cc4528485b8b122cca3ecc01715791f265708b39002e2a7a3decdb910c11c2e3858b0f135a0d2c54a47b786c22d4c188469982821a623d9c24326ad1a660a68ed48cbf00dc01a8f9a850f320c7da8dfb1f823b7c6818fa481eb3c9475690c5146603d40cc8d6b210a3e547fa90ef01be052c0ec86950d3247ac0ae8dab1812169c87090f1006e0ed412091c30f6e1f7c3ec87bd1d4a1eca07acf25050e4edc6b58131218a42147ca8ff51d7a428c06f80f510b60b0433987c90cbe06740ae8e43265236aa3ccce3b1c7d0a1e79290c5050e434c0e38d6b19f642147ca8ff51e5a230c18a8b29116212be1a4939d24c50a1e792835b210a1e641a98d6b0e722c947ca8ff521de3cb485180df01ee0a1c0ec90490d261a6428b8679203220c4257934e8f332c946b58f951fea43bc79690a3116e1e6406f84af047e123263ec2d718f93b8e79f81a91dc53c9651984e69c7738ec2778dfc9a13458c99d493f86960d14478493d83e6177a455c8ab127d1a8e351893c927f232449f8f2491ef180430188f695ef0cac57b49e9a4ea342451e834313d1229e4538a57065e2a2a51ecd0914793c9e1398e1784b60d5a641cc8301be034c70b4c839f6a03546fd4bc999062f22523cbd102f2291a335c14d0cd52fae5f586389e4b230c1a389049e4709941a7847c9e3f167ca1d835309d93c5e9a98ec09e030f1c1e08370840b081416e4eed85ba4e4c2ee895309b90e662ac839892bb2ba44ae8b3e923f245c48f896695af2b5c77689b29deb178c9734eed869a284a56bc34515ad28ce21f911d1dd9)) (q (ReplayFast.packedGroup 6 0x194e6c98f6f02fe3f3231fcf331be63f240588fca8c7707a40f745f999123f322dfcd03206916ee2dd81810316397a2ddcf39030a39ca2b7ce2d14e23c3a2b0ce1917f9153603484571131149e1dc865288ff011c0218e0488933d8c74b817d1f7510d63a78a66884b03542fc44239ec633ec84543fba79a38421fccf751d56060c6cc43f183063aa21cac46d07f211ba006ce1d1dfa00348134305a782516c1824319a90e3a3a182c4a904ba161c13183fd07f611aa181d45b0d490b9e27390c4858f167c12d8a78843f4764a8f41f9883a42fa0ebc4b116b905a685f80fb89de3f4a045c08b01f6298c5368a6f2242293419789ed14d503ee04580fb14ce05a454592290f1646642b090f914ed05a604580fb15160b145338a5f24521e44323910709622a1a07dc08b058a05a40fc80fb1d4a48a43c6878b0dc6191494090f914ea29cc2f1939f163903ee162808b02d207e44118821151217ec2f184b12242229c52b92f90efe1de43c186e32256191c58e861909e213cc0eb83bb048610840ea89f101f650fa0fcc3e914d2205440b860114ca178c258927309e213cc31d876b24e21da20b4c2c5011607e410f92290f1e1e2c3c886fd0c8a191c0b48a5d13da0cbc8908a48843f2984544821b8bc615ba0fcc61f14d2205440b8a5914ca18042c692a70bc612c477a877f0ef249cc27884f30e2e1b8c87f84250846075458e861923a2090ca1f864305ce0bac3798435072a11fa0b4c58d02d105b6891818d224905a689292f1031a448a045c08b02d205b20ebc4f10c2a106c29f876c82db2e045be912115c905a6045912102da4adc3bc90ff02d22874576416da56e1de43928b01169e547c5b890f9058a4adc5a78b0116fe1dfc35f87810dfa2cc420e83d70b1a0fc404c816d143e09c40fb886505fa2aea0b6c2ad256e1de489587810662187c2cd8255299216eca3b818316f22dec166855303ee1b7a0b4c5971479027615582fd058e07dca05408b858a027404591210eee48a43c6878b0dc646642b0816d02d2179c2588b1d0a7e0b14914878b233215843c886470c0213c420d876d21f228920b6d2290f1e1c0c0b684b10b7e25720b6c5970c021d9459f8353243602b49154169a1f22e4a04ec08b176e448445385fb16d62c8c10f8b97058a12c404e853f02d22d0c0b681d70ee6191c278841b28f5075e16284b10bce3b920b6d2070a4d05a625885e7083a13c47748736813b17ec10f8b970962179c58e87730c8e13c420e90f91685022e162861f0bd60cc4045860124e64adc3bf87790d7e1b8c87f912b2452474431a856b224202742588b1d0c322d7427984f106060c140eb83bb151e0ab43e6831d086a05a40b6817d059a20b4035864d0e2a18fc0fc854c813b2bd43e38aaa81170b148908449066217ac95b877f0ef21b8c392856101162a9404e408b858a4adc3bf86e3224211242f58a45256e1e0c323877922561e0438186fd01720cc459082ad0436532418c831d14720ce4129856b0ee211f40458b40843743e45a0858d04352a962588b5d158929162588b5d22f643e455144498bd64adc3bf86e316d212c45ae8aae81f30d0c22480f88acf0cec12a82af0acd28062f38b5c813b2c84156809c90332804509409d972a2edc522843302de18bc04e88188ecb1d9458f48d791ae0cc419789ea944b28945c78b0495070d442f84a7b98e2311c66f817f09de2f342018cdc94f313241394a71a0ca340c81c4a3d947a18d252dd0671f7206047b04a4b9eae06040c68d56947b180451e4a45951217ac5db4a3d8bee180c55b4a37a3d23a1a50bcb93142e2e5a510c15326f528765528b4a8f47444c8e682090f4528665228017150d28065008017146d27b63e4910e92c717dc97e485b943a286400b89f68b5b0cbc2d647c98f16191497c45b9867e180c2dc477792c62d9a2dcc2af065e30642dc421f886605bc10f85608b7347942dc4765950e2e3c51b476389f635d23a7c331065e292a39ec331065e293a355c32f14791a369159519089a51cc89b86aa8cab44ac392865509ff05bc18dcb4d063510d627f84350ec5195651080fb157918de1bc84088c6748644a7460986a648aa162d121058a1ef21aac441252d0a4e3b2840b06aa10ec1348293125d0b1689082c48be34f145414591a51a118c2f8421f855a179c312821e8abf17345a942c58abe0b145868af90b2222dc1a9916d29ae37d496e886110762bbc5848dd10bc616249dc8b028b23157c162859115f22184a6b8b0d161e182472e4591858a29445ee8b0d0bd62a5457c8b0f10c20bf43048b090bde16443bf86bf0dc6195416346098e7a483a2afc2c5141a2c34587855f152a46b43c5864510c2178c3f6928118021f222c8c8611baa440c6e9455f858a28345878af90c022c345288bcf260e4bf2162cb290c12157c16283530b222182304c55f159e2ddc19782c510c216443048b9d0bde30543bf86bf0dc618cca6b8a808c670bf494a944510c918262f18609055e0cbc31284fb241e1dfc3b18433171618b687c916c8b23178c567832f145a2f3c12a868d16921f245c5859124662e722c8c4fb21f22d7c3198b388abf157c19c832f1dae218400b85e31baa43e43e4858d29b649722afc55f1dae18dc1978861002e178c5538597277a535c42d455f8c6e1d3c76b88610b22) (ReplayFast.packedGroup 6 0x3c4c6a78efd00624172101d121011611d40cc88b7114e292c21a91b10552165c3c886b72612191c33e818d030213c43838d4a81f701949ea808b1b860194232845b27aa118c20180a9050e03eca7281c3266e3bac1cc836081f70194231845b08ca100c14393d506a607bc07d81c12a0105a60b490c283df493c28b81ee81f7022c03293d5038a0d6c19c846308b6119420182870b4602a41fe83e9224210f40cc80fb09322c6451f88170272149c45b88a7086a080c2cb8c5103024c22293ca7b195e31c43888cc6840722dc101852709de060462a4527983e2f846368d0318c9080e0f68c6881f7325c0458c2506b60ce489084750332129c07d85cb0b9a22dc453843506f207542cb820319321eb49844203883e080c31f8527047518fe15491450d6e000c9908cc2840707b411d8202850f0fa489093d5011610f423a819914ce11dc2d4876d2a0215dc2c78575266e070c612833906b608f41378817197e126407d88b7114e04744f99308823b075408e81ed04073ec44008fae83db13bc0c08f5c83ab1a640ea8286823b0aa435b871d0cfa325c8a2881100061d3c08f84ef03023b2a07dcc25104616fc34c83b9105a1c3431f406585420194045918d07ce0f949d484e5087a03eca80941108b204b489c802f0ebe07b49c840658542022c10184c108ae01941e884e30b4e168c21e847503320ff405380a917b61d841ad85bb023a1224243848b038230f444e853d18ee30944478a1d14b629ac889826f0aba0974038802f0e6e08bc57a47378e6e219c0c08e5294d74fa41bc4a5b94d631a250ecc77127a0eb2447d413111e302c1bc493d847e2a2a08ec0650116138c10183fd07a213040548bdb0ec20d4c0539121266e13040e2804d025a2c9c04081f304ba04723b0cca12a324cda101c2a101f701942d3853f0116080c2728a83231a4ea46e8950107ca0f9ca089473267a04b40ff802f272216ec5d281f726820b9407d88b7086a107c52d8aed1992149e2778af681f7112407d886114fe14ac72e420380ca168c04584e3087a098c20283fd278217042e185c926de516c423888f224202a4226825d0406493c99b835b03fe022c61083390b4e16ec29f8475184a1d840df84a7020e325c1c688cd12b208bc1958a4514b2149c2778a188ec330942dd8475094223341178761116e10d420f8aec8ec316ec5228a5701f6149a101c361049e03243b040fb948a03ec2dd40658542022c53c80652242022c23a819909c6115c22c84c1097e0fa490c840307fa029c05484770b521db406485770aea2874612823d0b7609bc79b8cbf0102080c59381c518ee325c2448487127a1e7450c8af50302062c6874af595ea00cc01b8ea2964f04b42a640658542022c0328a7989ca46346e880ed0f850196890808b09c60fa42028403014e02a423b876d019209bc65f806506b6092c3b0c761038501962dd8c2514ce022c23a819903fe0d84341806515da06fc64b8a1909de29140c0818b1cc1286650c873714f24512576c5bb184a13a45938aed19192c9e7e9873715db29948a2406583fe22dc3868064859b2f741664a199f5a2bb4736432b914e1d44368832b065e286257bc233047e40b257acc9700320eb42df4aed806645121d6c2a9228a1adc1d683b319b219f43a98eb290df3f6c8a28c6918ce3a323d0c7c308111aae3d0886e8b5735dc2d5876b0ed2191487f8ac925f24adc0bc86aa95cb1cd4399864521fe18bc564d1e7146e3a1c8d68a128e9f3f947de86e7050d0c1e09f8e4a85873bcc1618e8f060e412a21ac74f15ee10d2526cd031bf101965268fcf1cda3eec7ea803300c92aee9b18eb280cb090c30980652406010c6f943f19b2e0fc47b94ab7a1223a740c28f6895633b346f48f5f1a063d42555d0711c6e425478d8d03207d0e961d284a094d337f47d38ee11f86340c7db4a6194c229a479f81871af529a653084ef03023e4a437c86f186e050472240658c260192533ca6914ce43ac1db90da954b25641164a8b846645ca53cc033006e39c239bc7371e5d29de53b8fed076a3f7253bc3b907663f7a535cc4102fa300a534c3b914d107fe0ff8c0d14d529ce116822b004a01dc0644a45948a3f3a34cc14b0d3120867e788211ee1042e6bb810a94e3182c6e443e3a6e20f8a537cd29064929b608590ab2116184c8584a6b9f8205140a48e7494d30ecc1dd90de94cf0ed41de90dc9047208c8314a65806600dc75a4a63808a010c6e3493d84a2080c223893c94c33f4c27790c294bf3dc46ca81831d4d29365268e6d028e3f3a52cc3b9076642ca52bc0470086381a526c14b02863a9a522d4c11ee128fe91c803d147b160c1374a2590c22a0451f801714a1287e6238c7102fe2f3250ec35b06be32824f9c18113e33b246f28f671eb6340c7a745bfa11a3c2c83085bf1c5100368458ceb001a35dc25a8bce92bb184c6bb47ad830237943d68f5a905b13bc31f4823a11e3c347158d03206d20860bf8d94902f457449e48159d86377c6818f4a8f9b39540c08e6a8f8f0cac28b828119a227ca320c2c10c810a0614085170ee735240c2849a85031dcc14085c78b8e39fc15f8e988ee71dcc16082bf1b5d1dce6ee81851b691d967138f051a0640ca26dd23709b617e61408e068b7716ec2fc4737830a39a238ac65319de1a960c0818d1abd))) (q (q (ReplayFast.packedGroup 6 0x129a006c08b00ca07840f1810b001a138c22284e5047a168c1248bdb0796233468993b10946170455a423d81160034271810b00ca0d740f184e5231a16143e19465085e01fca8183c10456128c0d7847c801b042c006806506ba078c0f0808b04a206bc11e85a30b4e09241e581f507c608aa128c08b021601941ae81e303c208f42d1824917b607d446684bf094606dc91f912e847b042c006921905ca09da101c86125f238220f9cbcf047a13d2085c00d0116080c04580650216168c0fa85a7001a07ca0fac60b2a0652542ab8b4683e709dc13984670d15042e00692dd0215051613d85f88217022ca2f8065087a05142d2810b036e06bc1c984a30956172c2e6851507ea0fcc376410b828a022ca2f806506ba078c08584e309ca46340e59465085e488c9ea83c7181e17049d8410b828a106c0068065021606cc9ea81f307f1042e0a2841b00ca0d7c341800d06ba066408581f30632339469e88150cb636dc0c18d3483e707348908179916e229c21a81790b2e17dc6bb9308821701941ae8c9706be05141ff808b0856106c21e868328be00340f181e1039a0664084845b2796355401594690746094425381f70bea05e41388a6d1046006408584f501f60df444b8ae509b6184433b4179916e229c21a84f512721cca0a2c00d0901041e0f784770b5209bc8a6859d29190246845876520b5004e6bb814513d1003603281e3011600346d884e2801b01941ae800d035e48ac045806503c60d7487e8091002614fc2d1800d009a06cc09693d507fa07bc08381e1035e101405381f302f24d6c2a6824d04ba07d20bcc43d08de170425088cd045e362a083c43d039a22dc45384350b1e029c0508597095a24b4182936f0b82178412e84a115860e340bc400d880a022c0488013087a01941ae81e303c200340839519009e09245ed88cd26b621f460741078116024400981ef020d08f63998ae51aee43fc2f18ac8820f0664032835f0116024408393370b7e325c1ae81cb001a10141fe93a90026168c29f81e321fa078423a888f047a12b422c848705861ac4195823f060e0eb2195c5ab21150b0e6578019195a07cc241423d8b7e325c21e847504c611bc4118a590b82170c37284a706f2233411782c30d6218fa083c08b0122004c2d1806503c60d740f0810704b6487c2ac93f6820f01941ae90fd001a022c04880130b4614fc0e681ef0116029c4538405087a10d42c78597095a098c23785c10b8617242f084a726de041c1c6825d158605e61958d7713d23bbc0a2c2fd02f1003620283fd0116024400985a3087a01940f1835d21fa0d7c0f0845b27961194014801d01e21564775924f028a006499b84750332072c64b88230b7e1ac452c800d047a08fc0a684a70c7e172c2e68378828b0fa40e69337114e22dc2d1808b08ea06640e58c970b1e10d42cb823d094e172c2fa85cd06f218d43c8864709ea0ee4210814506fa18fc1ccc239047e08cc7fd437d829a050429341458772129c2e685cb06f2325c25c8d1d1a66051211ec499163228fa0a2c475094e05142e585cd0e0e0de433f9433238600d480041459dee200477c4091a55a100c0488db280270df4045843d00ca0d7487e835f039a1f0c8c684e3080a16a43b685770aea167499b80130366335c11e85c108b212845338afd09d2295c211867907321ac48a2814d028a3a9a33cd05b20d2257483144e9916e10d42748a650b1e19e4365914501aa038c71e46cb829a051c74f4679a0fe4224811905720e6108430982e922ed08f6096804d087a4f046079139168e33a42ef401381161f0c8c684e30eda4cdc2d4859d080a0fa423b837d087a01940f1835d21fa0d7c0f081cd033208f42e08459094e335c5338afd192e0e94009826e874b208c2118a6d0216184c7bb83a520d1004e0458475033222dc21a858f0dca004c1cc914501aa038c7108e331b9e37943e383a0873300cc01b8dbb1d5e196c72d401399e210840098033006e3a4a009c6e50732190c009867924962f0c77b423d839a08f2358c0d501c638a2183c145060d0b0e161905a847b022c3e1918d266e072c21e93c1090e16a42ba8577090612b411e8c0f08ee11d40cc826f197e1b2c2c78019084616fc07188150eca2bd432d81451b6d163e45b88a7086a13cc73e87331aee378a1bec08b087a01940f1835d21fa0d7c0e6819927aa116c9e5846508c6008c078851b047a4ab40558a6708ee16a477583e904de15dc2c785750b3a4cdc65f8817039617d424c837d0032208c211810b14da205430983a58cb638c21becc97011611d40cc88b7114e10d431a87910c8e13d42798421074a0aa435b867d0e0e0df40a68527896a35dc77f437d85521adc8a288110002372c1be8f14874b325c68e83a507330e6425cc14d02823bc21d2c0370e8241d42929078873301ac32187130cf212e408f8efb0c263bc2166c159223103ee1de83b5216d019607d808b00ca080e27192a52319019607d806508c6080c2d38287a54a1022138ca25059a28aa101c0650116118c07d846508b64f5421e87a1085a0fd4100820303860a1c65f871f04e21bb2143d45f2a320e4c06483a50126172c74642038f42106c91693d5011611d40cc833906a60d6c11e827704e61ac465f826100f61bb408a80d1192e03c4101882100320aa435b867d0e0e) (ReplayFast.packedGroup 6 0x115410890f9097108461fd80131a36134c058835b03d64cf407f8627001a0844a1682270b76309413894790ac2092c28b824107760c44350813908ba325c16cd1450066126c3f142718c4e07ac99e85a3049e0c62113c1eb0249084612d9265089907ae03e807f062103fe00980ff06be05641ad87b681ff0d7c15040aba1f211bc1e3842e810f0eac1da8d0a80270fec00680ff010e03ac0f2821109a2004c0f5813910be4ca433691b7253a0734276835d2456089c138838728f643e4055428186620cbc4c040ab8d060034055802707460a0464883a519e2229c45b84351226107419789a685031a0c00682d91aee291c38584b307c60e9414088d687c7325c0068797068e038c46b842b228a0f2c20e882a85b30b6446b842b1c4e429c048840f17950e1e31385a30633232c87c944e8607389c78281a71ed90b666a4849b030a389c04881a71e0909c6418858f1045089e31d822728f614c461d4211a39e1f041c741eba36e0fdc1c7812588064f8a07fc00d010e46dc94e81cd00260fec95292dd299e09dc13981eb042203fc240817306ba136c423914f024a134423784ad26b219b4245858f1a7a0f2c6bb870b01ce0c645018e7d08550496010894481ff003404392dd039a004c20d91cb02be15642d380ff114e22dc46b859926120d0c56b8331177103fe1f18d3d14be257469840f1a62e02c415486bd0e1e1e740008428819f168c5354001a62e02c415486b30cc2451450c8033006e00046dd81cf157502c639b8fad20ee3a3a043c01307f643e404380b105fe03b415040b18b4a189c13183030541027e1dd83b91899021e1b083fb21f2004c3138d1b09a613a42cf84f7089a07ec2d4401994ee33248a28037006235ca009c54d070e0fec006855b039a4a741ae8157108604548e580cf01ce03fc078802927aa0424313894b25ba09dc95282d9090207dc10894850b8217d426d85090aa6469c22d860d08ea124c0098019047e08cc7a49027030e35f200cc2a90d6e1ad433e86eb23d6006413883cb010e0484092837d1061021e78388091e110066006858f114e22dc21a837d0b2e18d43c88647224613d44b98087077220446ce40138032324404f80130161156e1c383610ab30034793454da1f20fea1c3c3fb001a0e1a293c07700f64fca1c3c38700ee01ec08a90f927f50e1e2a283610c4e149c281859d070e513c03a80ed022a05cc014821126aa549a1c3c38706ad149e2a2836121f20d5c28cc4f704b6537a28ace7709c5144e4108af3031a06046b044e9801a0d5a26dc2770a3209ca22ac0eb29cd0b6607f8029190e09dc22a82d919c50f8e1f18ce486330034697831928b231843208a46897348f4011933d01550fee00684ea828b05141fd44678bee4e8430c44499eca3a640c2908a84a3094422443cb879633ac78282ed20651166115822d00f62fb2144c599051110ae42d8a06884721cc44044219f463ecc7df8a4d1db90fd603f842e83eb16740fa92c0813f027c82940b1a0da41bc7ac8e13016241aa04fd0511eaa383c058904e810f52f404f80871bc1080e5e7886104061de487f865525ea2c3a1f9c51311410f8e1f18187031e39521f1cd41030a35621e5cceb05d60ba4773432b865606340c08d4a865735340c38ebe811730d41958a68803b122430d400d801a022ca61801c875b30a46c68f02872713040b1432ba1021e642778f29208a340c84f4307a49e51ec1164179848e0bea08fc8191475035e5588f68803b035c1ae90fd001a035c1af811f059a0d7400e92dd02f10b368488f69030e363a08fc0d706ba047c0d7922b001a047c9ea80d706be2adc1ae801d02f3431400990d2823f007406b835d278a078c0f081cb28e64cdc2cf951927ee096c2ac914d1d8216a2083c5592431035e00e800d01ae071c9ea8d1a81af007400680fb1a364f54a80401da24200340cc801d01ae0d7c1ae81b7036648ac0e6817908362adc08382cc81af00740068d1a803b003406b80fb023e07340f081e3022a00a400e92dd02f2106c13b8481049a1564108411f801a340207dc35d1a01035e9ea80d728e603ec0e181e103c64fca07dd473001a06641ae835306b603ec28b826f27224c94927847681f7047c07d856e81af4f54006819901ae07341af835d036e48ac0bc841b020e0b3455590551ed2388c81782d78466196a0bcc17903e642b2166caab0f2a36340098d7723ce05ae4fb89ed1405035e9ea80d703860d8499b82cd24323baa06bc3e927aa022c006819906a60d6c0e0811f01ae056c230845f0912121c08a8e4f00524f2411680fb003208fc40a8b2b05ae05ac30d42d7802a31ec01c8d0481f72ac40c08a6881af00341ad811f01ae03ec0b5c2d718e103ee006835b023e157c07d411fa1223f0c0c08f6881f707041ad800d01ae03ec4308a2505fa3dcc55e816f152903ee006808b08ea066476385a50b4e302433288250e72430407d8a6320ca38b47e880d30c7d035e0e0835b06a60ce4045800d08ea0664453843523621e2c8cc816b27b6047c0c086811f6e37f40bc86bb047e035c154416b8e7a286a08fd3db0e7205ac0c0811f1dc10b0e22284a3094a182c3ba423d858608f46b64305949606042ad8ca4858706040c68d5884bb392474482ef1d3109463e6818b28ad08f60c38f30821717742534065887a)) (q (ReplayFast.packedGroup 6 0x92c510808f05c5016e0098019037e013400082a11a02053c231805b0c4e138c78b8dd680b7004c00c8d010542114c0df80010be6016c24e85df00eb0b441b0405ba79e0a8200cc013000217cc00c8629258e211442c401984e2016c00085f3002621149639151056a11a424a80191a364ca40268405113a313a02dc013003200042f98845258e454415a812f00ea513c2cf833280334b1c15040138002027c3ab809f0032004c63e862709c6100c2c18577000216a402d8077243e0d4c0e183612a324d4c072830f0c7610a203bc5cb18fa189c27185d70baa4cdc0e1835b05ba4544089845b094e02a401e40138026027c00c807701620d4c2cf951903860a349b740b18032027c058933706b6070a058c0130162116c00081130222006403b8403013e0d840e08c2501ba0d4c19c81ed087a11d420283fd21f20fa40cc927b0152029ca7a830701e2075406b80f50dc20de430584990b46335c533811d13e2060421040f5860e11d415e939307c651e438d84a715b20f1446683a3045e0d8c07a8a770c7e492c7d740d78be605e406b82d3092503c643082031cba38242c4832f1dea2c3a058c09f06c2070406e8353000207b4009801900ee100c20285f322a202c41c9921704a231dc2dd8c0f056608fc6698e5107d253d4631855d01e107b641d807681eb060407a826d1f0a0ed47c640778026027c03b84e509c501de009809f058a0064a3981c3033200041a984e309a613441ad807681eb193434e818101ea45140f640f59e864c347a740d7904616fc2778ed1105901dea39823d184a037493d830701ae118c22d928d03aa03d4a2783790b5201e403b83e30aba148c0bc822b047629dc32791450d5a3b4c7cb8f9f04623eaa115c181045607b47ad422b87320aa48a286b70d5208ac136c4ef07663e1a115ccc51ecd05e61f18c25104616fc52c84ef1bee3eb207ac59d0e36183437040d7a8e6309406e82bd195202c416d825118ee16ec2ce85a3127a083c2b082a907761adc8a286c90e820c2c2a0860f0c262174448917b10d1023e5d1837881170b541b04013813e006400980011a3604442f9808f0116012c99b808d0382546431d81790989022e04f81c300020064009808f07d2346c088819906a6035c22f8c09071210f42f9927b014e0c1c26280511876022c21140d7800200640098d1b013e06642f992531bce120c24482b305a60b4458d869b0576035c5348b2b030235e46b488012169022e1ad808a811f000400c8013013e13942f9947303860d4c07a9411087a346c0cc927b060e05e49298e15094e30ec2e8808f04de0b5406b8a6901160604101408fa4f6023c1368477167a491c16e4179800249ec08885f31bce117c24182d326aa09bc047889881eb03b460482ff24a5004e68d817901ea004c273417990765042068c9c1070e266204fc00128aa09c400c9329045648ac068822b09da006411e800106c24ca493d8179013e13ac87c8274813f309422e80dd0be615ec2d1871b24d60da416a8483092602c42dd86ab0ac2027c12082d884eb504493d945b0b52513c03c827528ba4a3462d859084eb17cc1ec82b515b108f62d281a2845703441ab844d09a613aa0d1c0ed0806513a06ec0450086298c64581811b7d034663e800109da346c0888019265203741ab836126a62e3411580d081bb0374010927b089a09d427540dd8b3e03b41d2944e81a354640d1401980020a8400c836105aa09da02dc62709cd0066000945500b612041508d0108c6016c00c8f2709ca0a1c271401980020a8402d8d0108b6144c1ad869908c6037418c84ed03820d4c16286f9192e006427786a50ca5016e00094551a020a8422d851308c60c6400085f3057a0d6c2d3823d0d32146c11f827705a6126c27184eb07d2139c0cc81c106a611d40688517192e016c50f849307e5016e64b80d10d320cac18284650cd6184c02d43f3897219ac30983f2897342ec40090b689370a8413b8d0108b6144c1ad8699047a118c18c862709a63a3425c84ed0382034424d44b989ca385a24dc23f0b4e0d6c00082bd09da0d4c1628517192e0aa435b86c9061612cc44b865088cb359c0c68f4088472184443888b10fe108c41941a38f2a068c4b7897112fa005c4bc44298102540c11443fb80e601c446543f78b1a3bd209dd2ff02750f8e01b80351932197c2779016878f328490b43879352005c4e242718c4e13aa125c5f31ae1048e091914683ff12a4236401388a20a7c67f4001802653c400983c704960034000936d0c52097ca0583270b921744231838700f601d460d87c109d500062a68000819f168ca2d40018026097c19385c9078e138c26984d1049643f48e08629001a4ca4276940b229611d428b859d1d1a0d6c1ae80cf184a16ec058856119ae0aa41dd86b703fe212422b84c119a60f8c63b8c97000209c20ffc0b1184a0aa435b871d0b760eec12881ff08de385466a914500661b9c5228e75030239821f1c84908ae13046698c770eba00dc63743c7878e00341d243c78026092ca08893b07f50e9627588dd09d909c6006899d13ae2624138897713aa085c1989026870f119491c43199496360a138c99d10c20bf44c4424ba9fa004a11ec23d2a21089e11385fd0c062792113c9a10bee2692108cbd1132503fe1e0812480270fec006801301fe) (ReplayFast.packedGroup 6 0xcbc0bd439784c23ae20cece791b7a067473243938336494405c43898bc64912078c649123203c458343878d8a0d1a1bec37911b22ffc48c4379837a23c41a188c6810f2f245e38087136902f605e83450e7e26c21b4c20705b90d369e79150868f17f49754095812a07b20dfc1bf120d0cce11e835686570d3420a42dfa3be0a5416f432989fa09542b941a382ce05bc4d94015802a068a067c015019d0c6600a910080270054009424b802a092a00cc01500310b1e00a82c6803b005400e4315802a1a32185c01509910c1600a86e085f300543b842e3802a3a3214dc01505350b7e00a8bba85b300543324287802a132a13ac0150f1109c600a944e84db005434f4263802a10ea128c015297d093600a8436847b0054226423b802a50c211bc0150e3108d600a945a84630054972422b802a1bea10cc01507d5082e00a92d8840700549b74201802a43ca0fdc015229507b600a858683b700542ef41638256044c187816283ab17cc1058520838708cc9fa41c19cde25220dfc8f3002e248a0dec33f17a506962fb860312010576013802d07ca242a0a6c16725aa2c12098c757001903e64f78bb481eb4a3458940f182ce2fea076d28d175903765cf942681af031c28840d39326279417e89a4817b26c419f89a081772f1c4ca40b98172069479f81ab1bfd02e60d28fd8816f307448c40b18b3203e2051c313146d027e0be87d6807f0aac01f408f8d9e204a043c199068d006e03e801a8083313c8a8403f869230e201dc0d3016d00e619882f8803701fc33a4015803600fc01d8879109611d41fd80510eb6013401c804f0082005401b83730a02140c6188ca31a1a34ac11b83650a4a22341cb8c8f0de6503c321813f1999016e6c38860807f00fc01d815f095a073400d857500b634ac68985a9083603bc8e5835f01020d741948ccd241a091405c8cf51946224c5e7888305d213e42fb860f24e6479a02dc01b007621e401f857f07a2169c0518272808b036c0ae403f803631ec01f85d30036157c425847507f601443ad804d0072013c020801b002a00dc6188ca31a1a34ac09e823706ca14945df8642807f00ec00d8015006e0dcc63d803f10f2056c0438d2b076e016c692840d079a143c07684750102315c117808f1862011409e922f1b49023e00d848b1a4d016e01d805b079a4f8c643405b803600ec43c801b1a2e056c0438d2b18f61404281808f1a4e1e94686809f083a016c05e409f802a0d9400d8d171a560edc01f83770dd21bac384865d084e103c5fa947318ae076c5ea408f803634ac2869414810f006c63d803f002a00dc280850323c60f449208cbb28ba2f6c1178ccd194605240239145003600541d583b31a1a02ec68b405b8036143201dc5d30abe006e01d83fb003615d464392ad0b5100ee643857500b616a4043808f01d6055c2ec803b0bb617142e6875f0a0e48349f4803d02221452047c08708b6016c2ba85a90076348404385cd0bb2023c04f82c4810f15fc13980870dea016e076805a810f1404281920d049a15741e8826280b700ec2018dd109c500ee0de85750afe176c281803b039a055c02d80870836116c07791cb10be0d7c0dc8327036e080414e82c509ea1ccc87f80b923a22fac36881f31aee0c5436640878aea16a402dc1bd0076116c2bf82730a06169c06e835f0afe176c19385750a0a03ac2a2885f033206e40db80b1058a00e414e94bb03f630ac90693e9057a021c02d837d1972314c6798ccb074230ba043c14d192608fc64a405b802a00dc32191450cc232dc65a8c3f0c7a2f9201dc1bd08b615d401d81bf00b616a405d80870aea16a400a803706e615f42bf8503190e09bc9568403011a03c428c80f501ae319c5ef80d510dd03d6281822f291a502206bc03f002a00dc9fa8651195a32ac61f8be50d2e10c201dc1bd0b4e037410c81bf00b6035c02d82190a0214fc643920d03ee093407a803b0a02140c2ae83c50432037400a80370262507c63340d78a06140400a80370bb6000416e824d0aba0f1406b81c10092451411f942918d50706a118c74837f112c0dec263037a15d468985a9024a321a0dec2630bb6140428183d1119651745ab824d00023014280850311da23ac47388e911b621cc05c4179835e4b1a051c01506e634940af857d0afe03ac67694830a4e008c1378c87041a504404080a3125903d64a7852b12a900ee0a6803b18d608fc633403ba7d25064088803b01ea067404480b703b209e458c8693234a198464e8747193d053611a8233195504c606e8015006e50642468131075e053c04680a3119a03d407894d2826330b42778c2e823b01cc036842e81eb2f7c5f884ef17e5021e043801480b7016c16f8c7881e301240218bee81bb00541d983b51a29035e6568c3f0302319a058c5cd0bb22f8a047c5cd0bb2023c098809f96321282047cd210b9a17642818505094a52ec9ee93290a22271a03bd1e7146e47da02dc14d029631aa00cc0130032016c03b862718fa138c2c181bf00020d8404782d504dd023e20281bd037e00042f983c7265501de0098077003206fc000808f093a01d4972408f80264f3c03bc05b002600640de81bf0002346c03b840507fa100c2f98361078e054c510824b0c1a0b8c2ce863680ef016c00980191a3606fc00085f306c2138c0a984d309ca)))) (q (q (q (ReplayFast.packedGroup 6 0x4c040405185da0bbc84b404f991a41fa026c3f52139012e86884ef219d00860b787790e4a44ac18d401f835a3b3a009c01306ba007c037806d00264f140f2401f80de01b400981e50372013c273806f004201b400981e5001a1d5c098806f004201b4009810b009a0794006801f00a239440cc804b06be0f34197885710a2210441486d110e6017491a884e809f0084037806d0026079487c83ae8027004c027888a8027012c026848500e21444009802080e31fa4098802108d21f948d6878b0c8a4adc3f39455114a1fda027c48502620084037806d009601340388073024e013c19c80130a221ff43f487f72352005c3c587eb0c8a4adca2a87e6809f1214025804d08ba1fa4037807100da01cc3fe802100a2004c3fb80170fd6013c4318322809f1fdc037804f009a01cc3f884c30962119479582ef208d049e098848500de01b4028804f009601340388073091211743fe87f50fd214ec199859d024e180c3fb853f0fe61fc42c4839089130084098848500de01b4028804f0096013403880730672004c28882270ffa1fd43fb853b0b3a049c2f1853f0fe24c7458e44858042013402580130389120e162809c8263120c0108131090620f40258f23101e22a4436940b0ff244c4244889b090a228a244c33328aa3cda242c78d0d8a00fca2a881e8907214c45443d987b213aa23ec5f7271d11a612d859f243d1196028804d21963c7423c90d0866701440278332872312c41c443338aa614ea085c04f00960a5a02ec051009a174408540218fb6008402e833306ba4f12199c05d0042012c02681c480bb0084037806d009601343cd81e50a210086010806f00da01740f2402180421e6c02ec7c50fc201743e791d10f16191426c87b50faa178c3c686e30d8a1e3c3a585ff00de01b403880730a8e1eac19984e50f7e467c2c482930f9644540f9803f0f3d0cce3ea87c500de014402680730f72130c25883910c0a18641768f2080bb1f84028804f0a76167429e853f0a8e1f5409385d10bc61eac3dc8b1d0ed250e487f91ad03e500863f08051009e1f1401087cf0a76167429f87d5024e178c3d587b925c64c3c58e40218096013422e87c5033213ac2768627088a008426983330fc21ed48e8878f0e06066413181f3255201743d74021a23a008222fc16f0da906460c8862e88a717cc29781da85070cbc0c89388810b16342cb861f243a1e043bc87830dfa1c0c87f8647224a486c8d892870c6a021414185b30ea9113612d828ba5ba4ca423e41c3816a166c95881c30515112e2268a75151223ac006898f08961e2c8cc941d150d1136544844d0ef2114c543444d889a23aa229c8eb103a00049138a5d0b1a4e243938a54889b003487f844b9486263a21dcd9b010d10de0738842834f46bc94a88e8823b3d9477f81a71c3d008608e802088631cac3c7911a878f0d2c47d419d8a224b1c0ce434f9e7e3dd40c5818d1cca359496393290a2105ce1e38491254502764ec8861013a37644d6409d90c222e404e94551312179c4eb83310c5e1e043bc874b21fe05cc1a7409d93a626744eb809d146225da04ec8b9013a0cc4218409d90c21794907877f0d7e4ae404e898888634ae44c4434f886225da0b9c2630b3e09941a78f2324420a643b68173042614fc29489d4886346b44ce43298b2a0ca2213c2c51171108e0a881b108434b1c8f9812e882b1a1c3b3440f8cde1a54622440d8296546a1fec2bd00190fee89c848503b50fde12788cc87eb13bc850436f82de0dbc55685b50b7a1cb497985710ad21b621f7c33f0c0647c21f5c18f24910f8e1ca820a878f08ac8fc413b82761d4a09bc22b026d0da61b484e5078e255c5678b8b17520c4c6598730878f005c553801709ca0c4c8878acd157a361c197864a86d30c4c2f18e08860b162451942fb868a0cb42db83170ef21e2c8884095a4fe025406641f391b207cc46441e7a466079c65841f3918e005c46a40ab85660da2051c0190372003493e81b3036e06640f1927b014645b417d916d01560d7c1e383cb0b7e10ac4fd841d13e902ae8b681cd08360d7c0f980908147003400c81b922da49ec055832f014649f408f81e3075e06dc1f5862709ca0fbc26882fb07c618341f983050ee63a440c28f5887e709dc38d827087df45b41af87950a2e3bb21f5c4e3142e05bc7bf40ab801a00640dc916d24fa0734055811f161a2c8c03b85991d2a4c22055c00d003206e48b6927d015621845e78ae107ee2c3a055c00d24f600640f181b922da49f40db81cd0156138c1f582fb0f290fae2158a11140a2ecc50a40ab80320d7c006927b0032078c0dc916d036e02ac17dc2fb07ea0c1a055c019037245b400681b309ca189c0f183af24fa17cc1f1860d0da20fac1388277254a08341078945168e0fbc2688d130a720c1405543eb8af6169438d926b03ee0fac1f785e90a8235dc573913516410fbe54b8a2f15f62c5c1f78af087d71c042958cd115c6107457843e383c600342ce827104ee08345a385550b520f0429d43af803206e48b6800d24fa06cc0db81cd033201cc036941104ee07dc10783af09ca10bc16284810a7e0d7c1e683e30a560cbc42743e390ea22a443688a3096239f21e6c04f078e0f2c40243c7828a0d7c04843af809e0a5c2718795101a202c0bd880e873323dc603894082f7) (ReplayFast.packedGroup 6 0xe6c0174301893a0cbc08f41b98372137a174c83b087a12fc1ce8c3a81f303e45d840878602021a12ec25d05d23a2c1768e4c85d30bac1748e4686a30eb41b242cf8b9212f215cc32305724a3a166c5c717110a4e96391f3251d06a67888f75035242ba140c28108a5068e2fb83430f924bf20bccc59034632f208ac179022a0a4c16690d3022a05e414982cd059e3e52166c1b705990b3e08a81790526003416782bd059a06dc796835f06a10b36166800c859f5134166cd1b266e022e045951c85274ca408a41a398660e84667418f80fe12fc12c414d829a068a0bcc11529fe4ca208acd0102f206dc08a4179831e10dc68041159f2a34041ae8d0106be063c08a8d0102f20af416682cf0526061c68f90ac86cb40fc1d68f1b05da425208acd01031e00340738157022a008c96e80c4859f0b3c6a94351a10a0e8485142cf830e3c3a0d1c1a3139d063e0c783f11a7e061c6a3418f9cc6358c0848099031e0fc2149cd531b12358c6cf83a11b1d043608683fd021d06f6207810c831b0ad416e411d86ca0eac1bb40b3a08e390479590831a064282032c09d00b606f4000806524fa023c059816515f22a5408d8f05030e06140c08d511c9a151476c40b380b63db405993291aba06340c78f35086e3962059c05b037a0004032808f0be6218404e80b308ba20e441882930a8a115408e91510c2617748dd8f8308de033ca58429380b606f40008065011e3b1404e845d107220c40a08de11eda3574018818f1cb22ccc089846323963d647bc8797076610947a692dd174d06f604e805b037a0a4c16780b9253a46dc0a881311d0502ce314862701650b3e04e81bd00b64ca45f482cba53a46dc0a89305251d0a4e39093291d0506f6963819b1086039c390406590c2016c000806502220064963927d1c12027402d85451086039c181832f25ba4a941678277041e533c5878b0905a6081c56c92f506ce1b42032c05b000217cc21e80650032039ca73885f0cda45448cb846f0ba20ad4253836b072e09ca032c05b0032016c430800100ca174408cc35f22a1019693e870b0be610f404e806504da076c059cbe71891019693e8e090e164a7402d82b3056a4a3c0328d3d065e48ac2548225190501962f9843d236e4a7422a839105b64f042398065041e02ca04bc43d094a12ac25f83a280e31a2c04b40418702010202dc957037a0f1c430805b121e01c44728119236224aa08cc9550bc606f43c686bf0d8a1b8ca0588fb03ee0aac17e8347252a2804165811902364cba038c86100b6243c4aa92b903e623ec8d6878b0c8a0a4c4038937153e255443085e300e213845cd429389a623ea02dc31300b506f62688943013a109c1a8892b12ae11d44aa861f10c217dc1b4910f2312243c3c6891d0d8a1b8c47d840b11ca4a54500853f077a11ec2c58439052622140de92ea881721841b49455121d0d4647d895706a207cc0de840b09a7254410b895510c2178c4b18a7d0f1614fc2a08645243a11ea205c4270f7a23ec4ab8351037a10f4301860b100e2394205878d0d8a1b8c43092eb27662802205c8fb12ae06f4301951312550d463de809d06a2109c2cf8f2304ca102c06180c10532134ca81937714e235140958c8489a744dca0544d192ae0274213805b09ca0792038c07100b5132e12d827304de02a4106805c88f718cc48e44738cae11aa1c4cb9911e9086e2f1821b08e62c7429f83b1071111ce2f1876b23321914239894d25161d12239c76b0c8a4a9c87c8926843710cc10d894c876316342c489272432257a1c4c5e322f217ec258877f0e2e11ec2f191790bf612c41c4877f0dc6186412187830c8e1c5c3ef87dd076212c42fd84f308e64abc278421ba1f2249c10d893489931a8c4a044c587020e5a25cc1cb038e039c06444a99426284424e8a090bf612a43bc90ff142a248431a44a9942212a49539281140a445450744a9893a28245088a0d096227ac0f9800d12e2073c3bd8a12893b284c50a84a913d613143c58645093912a62548a0b0992283c2c484b8899312a450584c52312445450244a9942217dc2f18445098a1e343c586e30c8a4a9c50284e1239a12a2262ca11221e281a25cd19f140d12a69408a0e893b4adc0f9449b830a3f4a24ac0a7024d124e01a866a809b01347e24453915e230446184530ef243fc30186350b2e22d2229c495116a22fc461809d08a64a0445d85e30bee443c3c686c50dc64be424988c3058e53d40f988ad065a22c4314825f29fa080c457859d007e22f2229c4eb08a6125645992a7117d114e22992f9117d114e24a8337117a230c8e8878d0d8a126c45684530b3e07cc457803f117d126e24a849b0af649aa24dc3e103f6326a24ad2811175114e196823b1161004e00984528927004c3d144918026294a1cbc013072d0576009815c891b004c5b042578026095a214c013085107fe00981fe820f004c083448b80262d1a244c0131d3512160098e7688d3004c760446580263a02223c0131a310106009804087eb004c6a143cd802622621d7c013184d0e4600994828667004c4a9431b8026135a12cc01304b10bbe0098a8483cb004c39341b9802628a20d6c0130a5d04c60099448824f004c462410b80264722040c013088d01ce009894680e3004c49d406f802624ba036c013095100be009802e80bb)) (q (ReplayFast.packedGroup 6 0x3fc47c88179217d02be1fd93ce809f013c7dc409782d216ec1d1818b030a3cfa049cb3701c10246162801b86ba073400d800d04ce024c2728091012e248c4938925123627b419690fd120d025e006805b015e43f404b40af815e24cc4948dc511ea12bc39440afa2462ecc39a894907b6259a04bca3512d62d9449a4091812606dc00d8267001a0d7c1ae803503c2078c0cc90fd123e48ac0f9837d012e02441b3868919f9025e1be81f30a2e0b3422c82e90c162f6c13782770b06080405782ad25c20cb405883b08127006c1ae81e103c6024c9fb95192a3a0824091409383c6078401a835d06be006c00681f304ce0664049809706fa29bc13d4097a08242bc84b8f1d1a6e41cc07980c927e23ac2049c517012642bc84b82bf2025024e1be848d04d2518c013822d044a2a94305853680370af41af835d006a07840f18199003613940db927d012e035407f814b012608c41598429048a0fca07fc0d5012e10f41ae801b24fa06dc27282bd06be00d40f081e30332063c02e81a7090e14dc1b5814b01260aec009859f046d035604b843d06ba006c93e81b709ca0d7c01a81e103c6138c08380d5123e48ac93d830906fa07cc099805d041a318c16e818d04ee09bc232845b0e76256407f84770a7e05148858961002e23fa0a2c90512d225940ba895e81ab07840f1801b09ca138c083809706ba49f40db835f006a48ac93d830902660174106818d04ee09bc23280d512b203fc23b838d143601dc08f80f90a7e1d4456e845f164504ce21e84bf070a129c98f836481ab49ec9158199031a1c6c13b846512b203fc55285a90a7e035404883cb028a05ac6bb40d586020cbc36880d518221d3458b40d581c22a745499255151d025e21e835d003606dc272835f006a06642e893930c1612648a891370222025c271836b040e12140934097a4fa024e14b8aab06a21e541be91e7095205ec4fc401b86be0d7401a81e30396024c16d91510ba2177400d81f5012e04cca1b409386ba00d415e835f08ea0664049843d01aa129209fc2b30409024e1ae835f2726182c0498133a26e5462049c03506ba072c97d80930971035622d80d48247091421440d59e5a434c851908505d604fc0914035826606bc0d880d5006a06cc13d829703e600343ab827b03e609ec180903b1c5e3dd416b906683df35247a382851bb504ce0d781b101aa0a5c01a81b303c209ec0f9800d06be092a06ac0d50a2e00d40d881e10c7608b4112824702660df4006839705b6175c2ee824b031a4e4c5b1871b046a2b62099c32528c615ec1358ad9026503560d881af245501fe04084a0806b0d7c01a4043895237345164035806a00340f0824b035e06c40218035036601fc7c0800d0eae124414b827d095205bc4fc8a27002e288a03fc043006a0034a1381b10366434c01a849f025a010c0d881af0366066406a807f20b63d640c38d8480ff07bc11981f109c60ebc041807e83e3057426f83e7005d07be7a69033030e35fa06ac035001a17448a88463093e172c09681af0362010c0d98199050e0f3404180cf0d0641cc03fce3904fa4ce2021c035001a07bc0218c4b2725010e0f781b1006a00340d781b3087a006c16e82b30086123c006922b16360aea021c1e103c606cc0f78035001a10f400d82dd00fe2f6c0d781b1057a38e483990972026435c868804301aa124a03fc43d00fe12fca8481f08037091428b91370916006ca844035806a0d7c0f7c1b10366078484b90af03de099c125c24b069907be15e82c127aa3ac201ac29b06be06c40d781b31c7241cc84b90af00860354915851720261c6c01a82bf0c7607bc133822d21ae4e4c33593c9091e434214dc1b1035e06cc14b827d03e503865698ad515a217dc2f180e1157e23f4882829b001a038455f816f0eae2a5a070cad501c22acc14d84e5075a2a0c54b43ad91fa0cbc14d8ad1034627f412883ab86a645b214dc99f05362a5c56a876f11f90a6e14d88fd06625154520429b95522b544f68ad081c32b4c5638ad511fa180441a883715a2178c258829b24e613c493c86e31622222407086150c32267c1dd8243001a0af4a1f43a38836198a1d0cda31fe1098e91080e904c6032a187c30f061a017213dcce11c1a09ec70d4397848e091416e429d81d609c205bc93f016d0a6e3bf878d24dd099e00680728277142c2a8406782760ff4033423784ce0a6c11b829c86ab35247ac4337931a25b44c98c1112fd07fe1ae90fc83cf03bc336419d83320d3c0ce817d0935012e0258fd8837f06fc49341798302114a0a5c17919ed022621f86270b42079a01dc089029600ea0b8c17125f244cc3bc87250a65069e2f983550be649ec0d38261072e04440ff41a7a4f609bc139820d014e02a4036825880e70e8c19b81a703e6098c039923a866f237c47083a111c623bc8d088ec834f23841d088e311de23b40d391a111bd069e1d088e311c223bc4768431233e1d2c2c488e70896443c3c69219066e1b8c29f81a6874323b487c83a0874719a447743a1889623bc47085970bee178c93b921d11bd069e0d388da80cb1c2c032439d97561b445da85890bd2159a13ed04120e609f471c407780ee3a1a1bbc5e70c0d058e0cc843a828f13040b1410f828e043a1b5c3df2729092e2eb824a803701e400d436791e2236c196890286cb) (ReplayFast.packedGroup 6 0x1640348497093e348c03a81da80b3088c02480530332002c0d781bb000e031415e80090be634448718075015d002600480691f16027c75b40099f26027c75d400780f6026c00582790332014c02a8057000e00341514007808e026c06184ad0446001c07e93cf00fe01ec00582790332014c02a805900ae0af400484011e8a0604808407fa26e07a4305895900fd001e0238223035e06ec04d80c30092001c60b8eb7018a17cc065913703d214d411589590181032e15e807b013609e4029805500b2002474240c580f6026c00582790332015402b800d0801001e03d809b001609e40cc805500ae01240038f8b02fa1002003c047044606bc0dd809b0016030c0cc8053000e0314060c3610446091c0a994d9005604141d3853500260c42003c0470446026c00580c101860664003805300aa125c095849f018a032c468839b002600340de40cb844606bc0dd8360818b187462e407b808e088c0d781bb0136002c060819900a6015402c804920f601a41b0908302a623441e0804f03ba1a5c38e84b708ea120a005c223035e01247f480691fe6011c04d8fb9018209e4005800700a6016402b807b048e054c1fb83bf1ff23f8c15386b70ce21bac9b3837b057a142c08780f280f7088c0d780491fd201a47f9804701363ee413c81bb00a6016402b8fc5018a01f403d815f227a454c2918ff90c2605aa062c223035e01247f480691fe6011c04d80c100a6016402b8fb904f203141108249048a459c7fc8f9d1fc6184c153881b024503167dc88cd077e3fe47f18613054e1adc37b854f0246148c89b8f9c8137031499b8223037606bc023851714e6032c298809b001a0624673927d279e118c28f81b705de2ef444a884d06de21da04dc22303764cdc0628199000a014c02a81d90d2a47ac066809b1ac90336029805503b21a548f586930d0a001c0028177062606dc99d8da0819701247c590cb033e369a062c223035e06ec7ec90fd036d011e1118269018a011c7d48269044609ac0668b6f019509ae0238269266e360411181bb1ea641040cfc19f062606da134c269044606eca8c419f82fe067a134c04704d2408c9948d811ea6011c7d4827900ae05fc2a142698596088a12dcc8118ba05fc5ec419f80a601540cf841522b5031601a80e7251e008c062425188a61f7c1a587a8836f200c0db8827068620fa0dbc80306920cec42a4185830a12a20afc12b038d0076230801c827f04fc1af8839001a057c9ac83c9078606dc227836b22a20ad4116415f827e20e40f1815f05fe4d64a5b835f001a0f240db84e303c6028c23b8dd104e506de238915081b71b4c06d81b71b4108e60b18d5a846f139c83942358b0a53b210fc21f063d03464e189c501a2114a0f7c5b908a503464e0899901a207bc4ba821b9e464ca4a7e41ef8bc617dc3f691ad069226dc3c592d10c8a162495b89bf222a26120b7c72f0f0a158a0a2c645256e114a09dd1990c8a1b6c8b8413382de234c8ba814480c7018c2644123876e04ea08dce031fe9018e02d806303de06644b4896b0bc611d41cc805f0c4a241405b811b024604cc4a680730c4e49ec11a835b06ae08f41f383e5043508d604784ed1e3908b693d8495005d086e0178111088d018e02f806303e60d0c3008599230e1e2c48f831700e6083632281df2502038400b895a83bf4a34107926b0706098424483f480c7247c0ef860100be18e43c6878b0d8a191410684530c56114c12d805f0b3e09cc994950f04262c2c48088f9254e018a106c05f03be016c30086390f1e1c0c3048dc5015a3a942cb921b037e09440e041df84b6017c19c834508a6167c6fa891f04e609d402f833f11ea3a94486406385f206fa02fc919122e2454484805f0bda241a02fc9151846077c039878b0c8a1e34371806300bd077e3c58645122e44540ef405f9222486429f805e841321ec4b442078be605ca102c32f08a507d60fa8a8c84030ad486a41f5920e07d45748201066229243688aeb15d22b9c4398ae329ae4b1420384a883eb241c0fa8aeb0c062ba41008331149245b4a6b8339060a2b8a100caeb15be2ba44f68ae683eb2bac25483490c062b7c2cb8ae9230e1e2c32281f50aa608020facaeb09520d243018adf0b2e2ba48c3878b0c8a07d4100d28115c507d62ce85ef0a361b7c28b945f2a0904fe14f9349108604fc228835d02ae130c22d94b70732016c0cc84ad039a1f0c90a84dd091a132427987350e66466487f81ef0c6a48a42b48745125107be4b5821b12d104fe1ae866d001a07bc228845b09ba0f94088857907ce00bc689813e83df116c08a803509ce072a0b0c3d102c201720e7c3c50a5906ce0cc92c7071503769e084e2804b009401480dc836302e40cc932903364b1c1508cf906c2490c0118103018e0c8c5c380e9016e17cc0b9804b00c9068611f82392015063e08a838a831b1e340d0838681131384044418b9f263aec0c18da8830b085c368417b89aa0cca0bcc1ef06a905ae153881b0a9d056e00081cf1fa5052e1988452827f009409f830f02b6111a040c02f0102317a09fc05d061e04fa0a2c62f0c6216bc2d885650d720c72077c3cf01de0172091c2af067a048a099c3170d860d1a091c4330ada2d54219912681ff09ec13e401f905e1c8400f8dea81e739e416a8f9c815f03f405740d58742))) (q (q (ReplayFast.packedGroup 6 0x533c2c18319005612ec0088357000e0c0c641811f065e12a2015c00b299e09cc13b820f04c200fc94e91b724f616a41af835d000e15742238e8300562b64276403f80164a748db80110be610dc0ab92c70a8a472c13b8481041e0b4c1ae80070aba1c841ec84ec807309cc04c81950326050c433810d01be0a9433940238336071c008400b80a600fc011800b0022056c02980230016004401c816500020d3a029c35d00a600fc7ba80230016004485781a903564f54717932907f1014e0008022807f008c000803f0016014c1ae844c80a7002c0088023086a00fc46b9301016a37ac0c380531a7203ac6e8403f80460004011800b002200fc1a78053802205940b3814d0662293a01cc039161900fe313800b0012008c005819d002100e60058023007217ac008803f055a1c2c0b28b2f0aca1fba01fc011161e4c1c9718a9480730044528876f1501008e005801100be01cc1568039123e17ac196802305f605c44b440239292008c4a6403980be01cc005891f002200e41a081f2807301cc005801100be247c17d89690bd6189c02f82ad002202dc48283170bfa0bf4361876b05e2185c11e82130a7e0f9c11a87590f85008e1a2847c8017008c006800b00b5008e006826700be0cb448f400b801a247c006805f0016099c5cc8023007e23d2005c2670bd6003402f890500a6008c0068dc5007e002c1a98361001a008c01c8dc503d64cf49138927085e07e201fc2670bd6003402f8b99010a003403193a911e5008e006805f0046099a01cc00d00be099c03184e50047008c49a83891265008e005805f055a066401c896b007e0d8417b80b112060cfc301802305e62f147e3905b027a08cc200403f86a6240c0f986030ccd00e60cc85eb007200fc1a9890500a706440f9403f807225341ee85eb055a0d8417b816f256a1b043bc82c90e4a133401f84e31fa2419406f861c807f21940fb911312be1d8ca8e81f280732e845cc88f8802300444d28053132600e401f85eb0022114c198940b136a0644a8e897c8073014c008803903ee264c01f85eb00f645e43bf86bf002226940298993007e27940a5837680f700fc2c4858d13ba02244de40398022014c4d289e5044e034c0088993007226f44e8803f0bd6027406884eb010e1dac94a853f243227742a089e103ae16744e585a9083601ea043c0111326051401f407b813a00fc00889930bd61fec3ff853f243227742c485410a96152409d805713c21dac444859d0c161d249fa85a905ca3304842801504ed00e604e803f00222744155858d254e1e043bf87790dfa1b8c3928a01096a034420e912500ae45ac06c80391a120762029c01100a651544da4053807e00444f285e3062626941578453065e4be40c8877912fa1c94895805313a203c427f831d0672094c1454053807e114c00889e5065e4be43c086fd013a00fc00890f9137a03442c6912501324b72008c08700f600440ef803f044e081401f80e10bd21624029408780f607bc01f407b80225154008807b087e26c4229808703ea0f8491384e100324a749e3866d04b1021e01f85ed01a101fe2a992c480f701fc01f807b03de266a03dc08700f600fa043c03f040a01fe008807f28aa26aa03fc01128aa00fc0ef89af0b12467c4d440538b260342008c03f002217ac03f862f0ef243fc02980d113da02f48d8407f807e052c008407b8266114a029c07b0022014c4cd80d1007e052c5d0407b807e004404e8453256e1de487f87810e0601ec1328f2305f202b40688597221e486c4dc407b807e004422992b70ef243fc06891b1221e2d6a029c03f0022114c95b877921fe01fa008c09d007e021c4b680530022261c4bf91ad0f22191c3c586450f1e1bf4940898b08a602244c1858d00f500460438211007e1ca400889830f161914940898b243214fc2a98336810f014c01f821b0501014e225803f13da034201fc053007e51544c8403f934600fc4dd80870f1a1b8c36289e313ce0aac2f382fd252a14fc90c89db013a15040eb89df13921674a2f85a90426098c5e28f23069225ea043c9e700ff180ca6680d080f705b4068403f93ce268c10d897b0692180c97e878d0d8a1e3c381825f01a2279c4bd8599013a10441c6832712f6278c4d189e70ba20ac415b8b1b132200fc4ef4075842644dc294853f0a39019e2f185eb089501668d889f680af04ec8da40458486011202ac6250651008e19f8022800f058c00340539226279a027c443040101360cc80668097093c0b0404982922cd2023c199072501161de83a880471b0c362910d0f1a1e1c2b5939a8017006c0314009a6524a94a67820b0129001e04380bb047100160238007170a011c1488279000e4ca4111800500ae4b1c00490731b423ac41f590ae8013001c11192c726520024947818904a100260038223258e011c148828d04f2002c00484ad265200140118103018e529419080e903120354385804f09de01345658d7a801700242568047000e4ca4111805500ae490c5c2802302060a3414880c7294a0c8407480d500161c2c02784ef1af63cfc0228168801736847c08fd900961b5a004c047000e4ca4111800500ae01249638b8504f2002403490831b52062c9244009a58e41ec75b8da71f16060c92440078446014c0248199035e06ec0058007018a0af42f98009279e) (ReplayFast.packedGroup 6 0x382017c027002200bc47c801d001624fc0d289010c721e2c32292a7037e00cc94080e080670f84a7a838e805f009c00892e30f161914017801d00bd00be0138313002e002c4a490f9037e19640ef895a804f0074005802f12ca01fc4af85892502002c93d802f12ca018c305859d09f6009c29f85a70a5614e40fb8a3d2a3a08640678ad8804f1e0c32387790e4a1e04381802f12ca018c305805f00b61674013894d0b52040420d8935071a0f7402b8623099a13c420991d3007500be00e800b03be007402f852312d2178c013894d0c3e257c8968589167654740f9890500aa1b5415784c700c1009e017805b12d2178c2708927254e1dfc3c186e30c8e00cc031894109622c7429f84f1083611dca298026806700bc313801d001600cc29f92c5225a182c9e1859d2a06040415a85a9073e0494093403392d2007400589050bfa00bc02d84e1124e4a9c3bf86e30f021bf43a1858d0bc6185c17b938d12be54840fb82770132449449a4027804e01ca017c02922c225a42f18029126a016c272802f039a00cc49383e1278e007433681a7001500ce90e841d0e4500be01484e5002225a42f1893500b600bc1f089270b1a487420e917b0f021e0c25686fd0c8e0fb427a837324a611ac2f993d50366002c1318d3a805f00a422284dc80530074031402794022412011c5570aaa017200fc5f72959003e869800f09c634b41f383e5001217c4005804f005e13542c080130396008c07380c900524ddc306400f8012489c0e5819907d200a4869802304463c747c090d101ee050400790cb26c211e433d804d0dd23ac408e8463218d003e86880e707d2496486381e1046e00cc013836301921e4c13c86ef0de21aec0078403003e036c153400fa1a2496486383b5006e2fdc071800f00d6435c1af803d034100cea6283a727b251ea014c0090036008a00fc22f048203bc86b40098012014c271803f008e011400e800b0052007c01992c700824ca415040418be608ac92181370082485a029c03f003e00a4963801106da4ca408d403f803a002c2f98033003e011c1158045258e0024031929900c6002c2f984e3087a11bc06e839507fe00fa023c045003a002c2f98029003e4b1c00480110b9e011c029811b01ba3c9a029c01f008e011400e802900664b1c00493290542173c00585f300b60d5c147829500a63ab491082e280a70f8c2714047805206c40084045803a002c2f9801f006605ca014c01f00520d7415c4029803e00cc0a882cb253a46dc0058131258e004409a812f0052040c9e18229008a0a5c07f81f302c63a0a022c359084500ce00486290baa002c022803300222fe40088cf9008a03a48ef9329018e09e41488bd904b6020c6608ca704664922022c629001202844e68c5c806717cc8e581e7022611bc23683ff09c5007e019801d0016013c004801106ba0d7c00f80e7086e19b48a891bb059e138c1c0822c806700740088009006601142c187050a21011600880230a22002c027932905be4a9401fd4cf081213140f6403389c62c92004c4df00ce189c008803300121442019c03303ca023c005403382ba0f9c03381e5001606b42f98053007e15e42c2862700224f0c13687c3039e128c963804516ae00a4094822900660a64023406780a600fc1f3815d0c4e004494e91b7294a0794a36800b02f60a1c0d6806705864f0c24f92c7008a00a4114823502c60d5c76d8da11d6210ac6e2818302f1019e1f394a5260600441ae801e80a70f9c033805300220a7c41c80d680a7014c25f916108ae019c22d83e702ba189c0d6804f278600bc01f87c303aa31fc2ae40678c4e0794103800a807f488401f404582ba0f9c01792c7248604bc8fc807d008a014e00e800a808b0f841f385f3035a0b844358472807f0f8410a8011239602e4288803386b60794210800a803b515400e800d002200040ff94fd2652067200ec1ff04be51540399121043607cca0585170c5209cc99480331156004402d803f00a6019c6ff8def1be637b427584ed058211d46d693d5003a37046fd82ed008a240c47a89011c021bfc2d1823b11e5019e0f9945500e6074403d82fd12ce1f4410489690fa624c4033878f034a1abc438877d0386085c20f8961065616741ea81fa80f707440e9890311ea1ea43d38901120a019c2cd81a525be1e3c3c686af0e061b8c03d8871051101ee8ee80490d6e12cc20f86150f66105a029d45500e6016c890801104be086c45581f32816145c1399329006600fc189847f1c1e37c47128e051c3a227c0e981d109d613b413f82a90d6a1b7419a806700a61e9c4808905228a12cc2334053a8aa019c13f807304be085c029896912622584042859d0476248a029c1d305521adc0e880530dfe01ec4b289270b3a093203dc5fd03a6382c777853f081a10643a040538f6224d48a284b31c1500fe05a88f5126a24c417e92df031a1a9a019c35b21f900ae00b8184800f000c0f181e10016318c8a8848b0bba0ad400392a50902049c1e2810b06e1001e001801b006a4cdc0e5883b0145000e005927b002246dc94e8225007e00ac22a942d02620e4414982db22a204e464b85d700a60d74003879710621c84648844901c60ee4276823f0552451423a86b70066000c33e8e4d04ba0482029c5a505b100ae01f800b24f64a7411291b704e6)) (q (ReplayFast.packedGroup 6 0x240028273000e515400080030146010a000c00b001200042f9945518c6000c00d848b027e00341bf844108dd00360008009000a09cc05380288017003400480050002167c11e91c104e6002c14e80a707be00a2006c6290016175c004800102310026008800f0aee0064004800d28aa00140208021061609ca008c00f0b0200640008d2d1825003e002800f00320024000804109c609cc017947306b60722007c00f0af2167c00c8009001a01042f98005000209cc012803b014e1014a809337005a07240348155079a0d6c096824a801f000468d8005040609ca003c00d0066002a002c5850af6160c000801d0016001468d82a10032008400a8ca91a5a025c2d480a9009500160058c630b06161411e82610006122c1af835d000e454422385dd1e01000600280090032001401b8009000213842754001800a0d74008800100710016002835f001e003400282d102b2011401b8757061a00841ad81c7279e124411884e308d20282007c00d000a0b4416a8159006e011422d85f30b96044423185210eae0c34010800f06b6071c0e493cf093e4f0c009945d0b4601e400b8a610e29005e13893910909004e3e183d31a5a31cc204400f801a0014022830d05aa00dc0ac846926aa34b2002c045000a00d41ae81cb001e078c96e8cdb04e5003e0068757006e011422d8005012200d41438d2d00260b1c6bb835d001d004e0228037000a0a1c6968099001a1d5c22d8091006a055c0e681090026065c348835d0f0a003c97c82c700ed004e00687570122006c01a8013003e12c455c8aff002e2e0200fc2871a5a100c0068199058e02ac03b8307001e06d40594013850e34b400687570122006c0f180350bc60cbc00f8013080607340068199058e02ac18380b324f2411c79581b500a22a72009c32f0bc612c45808a91020e0b1c57d84a90b121eea002c045001a1d5c01b801300420014072808d28e60b1c0644005808a265c0068757004600840098037008a116c015817f1ed605fc01880051f263d842598048805701146b281811b31008e022800d0eae00dc08884630056008c01f803d008e12a201fc03d023d00ae0068111008a1d5c015803d86a60d82015cd770055004e022800d0eae00dc0e281c91ade045c07e833906a6118c0268013004600ae56d8a9906de06e45604023804600ac59091ad0f16191494080f480570a0c2dc858901d9008e5db8b1f07de06e450b4013806e01146b781c5022e03f40e4833906a60134006875708c6053c02780530026095400b82af004600fc50d4023801a1d5c0f882ef03aa03e45d785410d8d004e01b804508c600343ab804d009e17f459192fd0f1e1e343c5874b0d8a466400981f105de075407c94031629004e2fe800d0eae008421e8045006e138c50d877722e216f417a82130056517c2ce80230c1614f4216803d073e02840094053806e01146b781c501fa072419c8463001a1d5c08b8353009a013c2f181fd00a61fb40fa8309045a02ac1d7839f071a1b44015837480a700dc0068757008a0134231804f0bc607f40ef80ab03722c5c2718175061201bc040839c809f00343ab804f15ba2a742f1825516922b149138aaf0b5a2a8a027c00d0eae17dc97e878f0f1619140278a9b06de285c913918d03e22a841ea81d50125013e94081df01c1013600687570602047c254804725f21dfc3bc86c50e4a43fc89584ff009a0164501404d8bfa005c15782f5144e084ca1381f0808f28e42dc89fe808b006402280a2806f00dc02085450036011c2738047008200dc2a290f90145011e02080370a8a00d41ae81150395010e01a94730439010600c8d6a806f340401b80430036011487c8040808b43e400d84e6808700dc1d28008806f010c9638011031e0d7401b40439a02006c0518115279e03ec0e5404185ce36ac0c38f94807f087c5b5403d814a02fc038403b89c2346a016c4e301ba029c0364025805a009201bc115166500ce0008010804300ec008803710c238242f18021161e2b3c1978191075628b2010c03f10c200f419792f90ef21c9400b802100662f5a01fc03b0906002c430803d00220cbc0d1804306a6189c1778037062900f643080370076120c2f181f5243a1e043bc803d00162a543f6801109520d4c57783d70e9616342f982ef152a1884368946710e6094c72e807522fd00f601b81f516064684577403b8332002401d835d003100ee0cc8064807345b4001403790c2382401b8b0f21f22c0c0058aef16b2467a01bc037067243e4010c8611c120cbc3ec802125f100de4308e09065e01941628369244e4be43bc8725225600dc27f87d8806f2184704832f058a0da497c87830d1e1de48958725244e2f3c13c8bd70066005c1578cb317160c741ee8253099e10e401c4033aa3e2af2017c0270012095c006402986be111a000c35d004e49f40cc80010011009e013801d123d009e0148027005e0074005805f0be618ac008801b028e00cc1a98037067e1ca40df84cb0116310a01bc02f003a009c0d28037299a371201bc00b0f16462432281bf250244540704033804e017c00581f3119e08343c5402f803a00bc013805f03821394005805f004e49ec18d82ef006e077c01d8017006623fa01dc02712c22e444ad4037867218b41bc403380be009c00b85e3001644d45c881bf29ea) (ReplayFast.packedGroup 0 0x270016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30458 : (runProg 6 (evenMask 217) (s30458,get4 s30458 0) p30458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h94 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s30458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4120 u127 127),(R Z7504 u88 88),(R u1 Z4 1)⟩,⟨(R Z890 u22 22),(R (R Z5220 u91 91) u126 126),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R u57 Z3011 57),Z6944,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4656 u112 112),(R (R Z7678 u46 46) u88 88),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z5402 u112 112) u127 127),Z1137,Z1137⟩,⟨(R Z2215 u47 47),(R Z6340 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3428,Z7087,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,(R Z5558 u127 127),Z1404,Z1404⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6610,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3683,Z7242,Z3683,Z3683⟩⟩,⟨⟨Z655,Z4938,Z655,Z655⟩,⟨(R u106 Z1743 106),(R (R Z5816 u126 126) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2749 117),(R Z6815 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3877,(R (R Z7367 u47 47) u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4309 u127 127),(R (R Z7574 u46 46) u88 88),(R u65 Z27 65)⟩,⟨Z950,(R Z5285 u112 112),Z950,Z950⟩,⟨Z2039,Z6178,Z2039,Z2039⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6986,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4721 u124 124) u126 126),(R Z7724 u47 47),(R Z254 u22 22)⟩,⟨Z1181,(R (R Z5452 u91 91) u126 126),Z1181,Z1181⟩,⟨Z2236,Z6430,Z2236,Z2236⟩,⟨Z3493,(R Z7128 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z517,(R Z4844 u78 78),Z517,Z517⟩,⟨(R Z1495 u94 94),(R (R Z5585 u124 124) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2611 u118 118),(R Z6678 u47 47),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3730,Z7273,Z3730,Z3730⟩⟩,⟨⟨Z710,(R (R Z4963 u91 91) u124 124),Z710,Z710⟩,⟨(R Z1813 u103 103),(R (R Z5845 u112 112) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2845 117),(R Z6853 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3986 u78 78),Z7412,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨Z88,Z4376,(R Z7602 u47 47),Z88⟩,⟨(R u4 Z989 4),(R Z5321 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6248 u77 77) u88 88),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,(R Z7028 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z315,(R (R Z4749 u78 78) u126 126),(R (R Z7759 u46 46) u94 94),Z315⟩,⟨Z1300,(R (R Z5485 u91 91) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2272 106),(R (R Z6484 u47 47) u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3570,(R (R Z7176 u77 77) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4875 u78 78) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1567,(R (R Z5706 u124 124) u127 127),Z1567,Z1567⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3778,(R Z7305 u77 77),Z3778,Z3778⟩⟩,⟨⟨Z751,(R (R Z5009 u103 103) u124 124),Z751,Z751⟩,⟨(R u68 Z1851 68),Z5970,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2930 121),Z6902,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4021 u78 78) u112 112),Z7439,(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4505 u126 126),(R (R Z7646 u88 88) u94 94),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5362 u127 127),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u106 Z2178 106),Z6294,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3382,(R Z7063 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4788 u78 78) u103 103),(R (R Z7812 u46 46) u47 47),(R u4 Z352 4)⟩,⟨Z1338,(R Z5525 u112 112),Z1338,Z1338⟩,⟨(R u106 Z2379 106),(R (R Z6553 u46 46) u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3603,(R Z7198 u46 46),Z3603,Z3603⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4895 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z5741 u103 103) u126 126),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u53 Z2722 53),(R Z6774 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3835,(R (R (R Z7340 u47 47) u77 77) u88 88),Z3835,Z3835⟩⟩,⟨⟨(R u96 Z790 96),(R Z5050 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 Z1905 117),Z6044,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2946,(R Z6923 u77 77),Z2946,Z2946⟩,⟨(R (R Z4048 u78 78) u127 127),(R Z7464 u46 46),(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4199,(R Z7518 u46 46),(R u1 Z10 1)⟩,⟨(R u86 Z897 86),Z5226,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1973 u118 118),Z6138,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3015 57),Z6964,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4671 u112 112) u127 127),(R (R Z7685 u47 47) u88 88),(R u1 Z186 1)⟩,⟨Z1153,(R (R Z5416 u124 124) u127 127),Z1153,Z1153⟩,⟨Z2221,(R Z6362 u94 94),Z2221,Z2221⟩,⟨Z3445,Z7096,Z3445,Z3445⟩⟩,⟨⟨Z440,(R (R Z4815 u78 78) u103 103),Z440,Z440⟩,⟨(R Z1419 u32 32),(R Z5566 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2560,Z6622,Z2560,Z2560⟩,⟨Z3690,(R Z7250 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z663,(R Z4945 u112 112),Z663,Z663⟩,⟨(R u106 Z1755 106),(R (R Z5821 u112 112) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2758 53),(R (R Z6825 u46 46) u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3881,(R Z7377 u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u91 91),Z7579,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z5295 u112 112) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2056 u56 56),Z6202,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6995 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4732 u126 126) u127 127),(R Z7735 u94 94),(R u86 Z270 86)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R Z5458 u91 91) u103 103),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨Z3501,(R (R Z7133 u46 46) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z523,(R (R Z4851 u78 78) u103 103),Z523,Z523⟩,⟨(R Z1499 u77 77),(R Z5657 u103 103),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2635,(R (R Z6692 u46 46) u47 47),Z2635,Z2635⟩,⟨Z3737,(R Z7283 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z717,(R Z4968 u103 103),Z717,Z717⟩,⟨Z1818,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1818,Z1818⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),(R Z6875 u47 47),(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,⟨(R (R Z3991 u78 78) u91 91),(R Z7420 u47 47),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4388,(R (R Z7627 u46 46) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5328,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2125 121),(R Z6260 u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨(R Z330 u103 103),(R Z4770 u78 78),(R Z7778 u46 46),(R Z330 u103 103)⟩,⟨Z1311,(R (R Z5489 u91 91) u112 112),Z1311,Z1311⟩,⟨(R (R Z2316 u46 46) u47 47),Z6502,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3583,(R Z7182 u77 77),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4880 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,(R Z5720 u103 103),Z1571,Z1571⟩,⟨Z2680,(R Z6745 u47 47),Z2680,Z2680⟩,⟨Z3787,(R Z7321 u77 77),Z3787,Z3787⟩⟩,⟨⟨(R Z755 u77 77),(R Z5027 u126 126),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u68 Z1859 68),Z5986,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2934 121),Z6908,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4027 u78 78),(R Z7445 u94 94),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4529 u103 103),(R (R Z7650 u88 88) u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z5372 u103 103) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2183 106),(R Z6304 u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3388,(R Z7070 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z367 68),(R Z4794 u78 78),(R Z7834 u47 47),(R u68 Z367 68)⟩,⟨Z1346,(R Z5530 u126 126),Z1346,Z1346⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z6558 u47 47) u94 94),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩,⟨⟨Z605,(R (R (R Z4902 u78 78) u124 124) u127 127),Z605,Z605⟩,⟨(R u1 Z1677 1),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u53 Z2728 53),Z6780,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3858,(R (R Z7349 u46 46) u77 77),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z840 65),(R Z5193 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6062 u94 94),Z1924,Z1924⟩,⟨(R u57 Z2951 57),(R (R Z6928 u46 46) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4064 u91 91),(R Z7471 u47 47),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4251 u127 127),(R (R Z7528 u47 47) u94 94),(R u1 Z15 1)⟩,⟨Z914,(R Z5232 u124 124),Z914,Z914⟩,⟨(R Z1998 u47 47),(R Z6154 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3068,(R (R Z6972 u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z208 65),(R Z4685 u126 126),(R (R Z7693 u46 46) u94 94),(R u65 Z208 65)⟩,⟨Z1172,(R Z5422 u91 91),Z1172,Z1172⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨Z3458,(R Z7109 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u106 Z476 106),(R Z4820 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5572,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2584,(R Z6644 u47 47),Z2584,Z2584⟩,⟨Z3697,(R (R Z7254 u47 47) u94 94),Z3697,Z3697⟩⟩,⟨⟨(R Z674 u46 46),(R Z4950 u126 126),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1782,(R Z5830 u126 126),Z1782,Z1782⟩,⟨(R u53 Z2817 53),(R Z6839 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3885,(R (R Z7385 u47 47) u77 77),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4340 u91 91),Z7586,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z5301 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R Z6218 u46 46),Z2083,Z2083⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6999 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R Z4737 u78 78),(R Z7739 u94 94),Z290⟩,⟨(R u121 Z1268 121),(R (R Z5474 u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z6458 u88 88),Z2248,Z2248⟩,⟨Z3543,(R Z7142 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z541,(R (R (R Z4856 u78 78) u103 103) u124 124),Z541,Z541⟩,⟨Z1519,(R Z5679 u127 127),Z1519,Z1519⟩,⟨Z2649,(R Z6719 u88 88),Z2649,Z2649⟩,⟨Z3756,(R Z7296 u77 77),Z3756,Z3756⟩⟩,⟨⟨Z737,(R Z4976 u124 124),Z737,Z737⟩,⟨(R u4 Z1828 4),(R (R Z5866 u124 124) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2918 57),Z6888,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z4005 u78 78) u103 103),(R Z7427 u88 88),(R (R Z4005 u78 78) u103 103),(R (R Z4005 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4412 u124 124),(R Z7636 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1018 u88 88),(R Z5333 u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u106 Z2166 106),(R Z6272 u77 77),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3353,(R Z7053 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4777 u78 78) u112 112),(R Z7788 u47 47),(R u4 Z335 4)⟩,⟨Z1317,(R (R Z5496 u91 91) u124 124),Z1317,Z1317⟩,⟨Z2322,(R Z6524 u47 47),Z2322,Z2322⟩,⟨Z3591,Z7189,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4884 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1582 96),(R (R Z5725 u103 103) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2692 u56 56),Z6755,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3799,(R (R Z7328 u46 46) u77 77),Z3799,Z3799⟩⟩,⟨⟨Z765,(R Z5035 u127 127),Z765,Z765⟩,⟨(R u68 Z1864 68),Z6006,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4037 u78 78) u124 124),(R (R Z7449 u46 46) u94 94),(R (R Z4037 u78 78) u124 124),(R (R Z4037 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4552 u103 103) u127 127),(R (R Z7656 u46 46) u88 88),(R u68 Z162 68)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5390 u112 112),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u106 Z2187 106),(R Z6312 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3415,Z7074,Z3415,Z3415⟩⟩,⟨⟨Z387,(R (R Z4799 u78 78) u91 91),(R (R Z7849 u46 46) u47 47),Z387⟩,⟨Z1363,(R Z5536 u103 103),Z1363,Z1363⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6574,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3641,(R Z7227 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z615,Z4923,Z615,Z615⟩,⟨Z1706,(R Z5795 u127 127),Z1706,Z1706⟩,⟨(R u53 Z2735 53),Z6784,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3862,(R (R Z7357 u77 77) u94 94),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z851 65),(R Z5207 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),Z6078,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2981 121),Z6935,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨Z4088,(R Z7476 u47 47),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u103 103),(R (R Z7561 u46 46) u47 47),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5265 u103 103) u124 124),Z938,Z938⟩,⟨(R Z2003 u47 47),Z6162,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3075 u64 64),(R (R Z6978 u46 46) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z228,(R Z4701 u126 126),(R Z7714 u46 46),Z228⟩,⟨(R Z1177 u88 88),(R (R Z5428 u91 91) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨Z3472,Z7119,Z3472,Z3472⟩⟩,⟨⟨Z505,(R (R Z4825 u78 78) u127 127),Z505,Z505⟩,⟨Z1470,(R Z5578 u124 124),Z1470,Z1470⟩,⟨Z2602,(R Z6662 u47 47),Z2602,Z2602⟩,⟨Z3725,Z7260,Z3725,Z3725⟩⟩,⟨⟨Z705,(R (R Z4955 u91 91) u103 103),Z705,Z705⟩,⟨Z1790,(R (R Z5840 u112 112) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2821 53),(R (R Z6845 u47 47) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z3973 u78 78),Z7400,(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4359 u91 91) u124 124),(R (R Z7593 u46 46) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5311 u124 124) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2102 57),Z6226,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7006 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z303,(R (R Z4744 u78 78) u112 112),(R (R Z7750 u46 46) u94 94),Z303⟩,⟨(R u121 Z1280 121),(R (R Z5479 u91 91) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u42 42),(R Z6474 u88 88),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3548,(R Z7160 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z546,(R Z4870 u78 78),Z546,Z546⟩,⟨Z1553,(R (R Z5692 u112 112) u127 127),Z1553,Z1553⟩,⟨Z2661,(R Z6728 u47 47),Z2661,Z2661⟩,⟨Z3761,(R Z7301 u77 77),Z3761,Z3761⟩⟩,⟨⟨Z741,(R Z4999 u124 124),Z741,Z741⟩,⟨(R u4 Z1836 4),Z5954,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2926 57),Z6892,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4016 u78 78),(R (R Z7431 u47 47) u88 88),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4472 u103 103),(R Z7641 u88 88),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),(R Z5352 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2174 106),(R (R Z6280 u46 46) u77 77),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3372,(R Z7059 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4783 u78 78) u127 127),Z7801,(R u4 Z345 4)⟩,⟨Z1334,(R (R Z5502 u91 91) u127 127),Z1334,Z1334⟩,⟨(R Z2344 u77 77),(R Z6542 u94 94),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3596,Z7193,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z586 68),(R Z4889 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1638 96),(R (R Z5733 u103 103) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u120 Z2704 120),(R Z6768 u77 77),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3806,(R (R Z7334 u77 77) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5041 u112 112) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 Z1877 53),(R Z6020 u47 47),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2942 121),(R Z6919 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4043 u78 78) u126 126),(R Z7458 u47 47),(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4640 u124 124),(R Z7665 u88 88),(R u68 Z170 68)⟩,⟨Z1129,(R Z5397 u112 112),Z1129,Z1129⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨Z3422,(R Z7079 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4805 u78 78) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1396,(R Z5552 u112 112),Z1396,Z1396⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6592 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3647,(R Z7231 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z621,(R Z4934 u124 124),Z621,Z621⟩,⟨Z1735,(R Z5806 u127 127),Z1735,Z1735⟩,⟨(R u117 Z2744 117),(R Z6789 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3873,(R Z7362 u77 77),Z3873,Z3873⟩⟩,⟨⟨Z873,(R Z5214 u91 91),Z873,Z873⟩,⟨Z1955,(R Z6092 u47 47),Z1955,Z1955⟩,⟨(R u57 Z3001 57),Z6940,(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4116 u126 126),(R Z7486 u47 47),(R Z4116 u126 126),(R Z4116 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4195 u91 91),(R (R Z7508 u46 46) u88 88),(R u1 Z5 1)⟩,⟨(R u86 Z891 86),(R (R Z5221 u91 91) u127 127),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1965,(R Z6124 u88 88),Z1965,Z1965⟩,⟨(R u57 Z3012 57),(R Z6959 u88 88),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z175,(R (R Z4665 u112 112) u126 126),(R (R Z7679 u47 47) u88 88),Z175⟩,⟨Z1143,(R Z5407 u127 127),Z1143,Z1143⟩,⟨Z2216,Z6342,Z2216,Z2216⟩,⟨Z3430,(R Z7091 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,(R Z5559 u112 112),Z1409,Z1409⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3684,(R Z7244 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z657,Z4940,Z657,Z657⟩,⟨(R u106 Z1746 106),(R Z5817 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),(R (R Z6819 u88 88) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3878,(R Z7368 u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4311 u127 127),(R (R Z7575 u47 47) u88 88),(R u65 Z28 65)⟩,⟨Z956,(R Z5289 u124 124),Z956,Z956⟩,⟨Z2041,Z6182,Z2041,Z2041⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6988 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4724 u124 124) u126 126),(R (R Z7727 u46 46) u47 47),(R u86 Z257 86)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5453 u91 91) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2237,(R Z6434 u46 46),Z2237,Z2237⟩,⟨Z3495,(R Z7129 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z518,(R (R Z4846 u78 78) u124 124),Z518,Z518⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z5586 u126 126) u127 127),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2613,(R Z6680 u47 47),Z2613,Z2613⟩,⟨Z3732,(R Z7274 u46 46),Z3732,Z3732⟩⟩,⟨⟨Z711,(R (R Z4964 u91 91) u126 126),Z711,Z711⟩,⟨(R Z1814 u103 103),(R (R Z5846 u112 112) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6858,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z3987 u78 78),Z7417,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4377 u103 103),(R Z7619 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5324 u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6250 u77 77),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3327,(R (R Z7031 u46 46) u47 47),Z3327,Z3327⟩⟩,⟨⟨Z321,(R (R Z4750 u78 78) u127 127),(R (R Z7760 u47 47) u94 94),Z321⟩,⟨Z1302,(R (R Z5486 u91 91) u126 126),Z1302,Z1302⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6486 u88 88),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3574,(R (R Z7178 u77 77) u94 94),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4876 u78 78) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,(R (R Z5707 u126 126) u127 127),Z1568,Z1568⟩,⟨Z2669,(R Z6738 u94 94),Z2669,Z2669⟩,⟨Z3780,(R Z7314 u77 77),Z3780,Z3780⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z5010 u103 103) u126 126),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u68 Z1853 68),Z5974,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2931 121),Z6904,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R Z4023 u78 78) u112 112),(R Z7440 u46 46),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4508 u126 126),(R (R Z7647 u88 88) u94 94),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R Z5364 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2180 106),Z6298,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3384,(R (R Z7064 u46 46) u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z353 4),(R Z4791 u78 78),(R Z7824 u47 47),(R u4 Z353 4)⟩,⟨(R Z1339 u94 94),Z5526,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z6554 u46 46) u94 94),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3613,(R Z7199 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z595,(R (R Z4896 u78 78) u126 126),Z595,Z595⟩,⟨Z1659,(R (R Z5742 u103 103) u127 127),Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R (R Z6775 u46 46) u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3837,(R (R Z7343 u77 77) u94 94),Z3837,Z3837⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5054 u124 124) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1907 117),Z6050,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2947 57),(R Z6924 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4053,(R Z7465 u47 47),Z4053,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4200,(R Z7519 u47 47),(R u1 Z11 1)⟩,⟨Z899,Z5227,Z899,Z899⟩,⟨(R Z1974 u118 118),Z6140,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3039 121),(R Z6967 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4672 u112 112) u127 127),(R Z7688 u94 94),(R u1 Z193 1)⟩,⟨Z1155,(R (R Z5417 u126 126) u127 127),Z1155,Z1155⟩,⟨Z2222,Z6370,Z2222,Z2222⟩,⟨Z3446,Z7098,Z3446,Z3446⟩⟩,⟨⟨Z461,(R Z4817 u78 78),Z461,Z461⟩,⟨(R Z1420 u32 32),(R (R Z5569 u112 112) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3691,(R Z7251 u94 94),Z3691,Z3691⟩⟩,⟨⟨Z664,Z4946,Z664,Z664⟩,⟨Z1761,(R (R Z5822 u112 112) u127 127),Z1761,Z1761⟩,⟨(R u53 Z2759 53),(R Z6829 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3882,(R (R Z7380 u47 47) u77 77),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4321 u91 91),Z7582,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z5296 u112 112) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u120 Z2068 120),Z6206,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6996 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4734 u78 78),(R Z7736 u94 94),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z6450 u88 88),Z2241,Z2241⟩,⟨Z3503,(R (R Z7134 u47 47) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z526,(R (R (R Z4852 u78 78) u103 103) u112 112),Z526,Z526⟩,⟨Z1506,(R Z5658 u103 103),Z1506,Z1506⟩,⟨Z2639,(R Z6694 u46 46),Z2639,Z2639⟩,⟨Z3738,(R Z7284 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z719,Z4971,Z719,Z719⟩,⟨(R u4 Z1822 4),(R Z5856 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7423 u88 88),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4396 u112 112),(R (R Z7633 u88 88) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5329 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2126 121),(R Z6262 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7043 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z332 u103 103),(R Z4772 u78 78),(R Z7779 u47 47),(R Z332 u103 103)⟩,⟨Z1312,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1312,Z1312⟩,⟨(R (R Z2318 u46 46) u47 47),Z6514,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3585,(R Z7183 u77 77),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4881 u78 78) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1572,(R (R Z5722 u103 103) u124 124),Z1572,Z1572⟩,⟨Z2681,(R Z6748 u77 77),Z2681,Z2681⟩,⟨Z3789,(R (R Z7322 u77 77) u94 94),Z3789,Z3789⟩⟩,⟨⟨(R Z757 u77 77),(R Z5028 u127 127),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u68 Z1860 68),(R Z5990 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2935 121),Z6909,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4028 u78 78),(R Z7446 u94 94),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4533 u103 103),(R Z7652 u88 88),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5387 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2184 106),Z6306,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3390,Z7071,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4796 u78 78) u124 124),Z7835,(R u68 Z371 68)⟩,⟨Z1347,(R Z5531 u127 127),Z1347,Z1347⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R Z6560 u47 47) u94 94),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3635,Z7221,Z3635,Z3635⟩⟩,⟨⟨Z606,(R (R (R Z4903 u78 78) u126 126) u127 127),Z606,Z606⟩,⟨(R u65 Z1689 65),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6781 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3859,(R (R Z7350 u47 47) u77 77),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z843 65),Z5194,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R u57 Z2953 57),(R (R Z6929 u47 47) u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z4068,Z7472,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4268,(R Z7536 u47 47),(R u1 Z16 1)⟩,⟨Z917,(R Z5233 u126 126),Z917,Z917⟩,⟨(R Z1999 u47 47),(R Z6156 u46 46),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3072,(R Z6973 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z213 65),(R Z4689 u127 127),Z7699,(R u65 Z213 65)⟩,⟨Z1174,(R Z5423 u91 91),Z1174,Z1174⟩,⟨Z2226,(R Z6402 u88 88),Z2226,Z2226⟩,⟨Z3469,(R Z7110 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u106 Z482 106),(R Z4821 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1447,(R Z5574 u124 124),Z1447,Z1447⟩,⟨Z2585,Z6646,Z2585,Z2585⟩,⟨Z3701,(R Z7255 u94 94),Z3701,Z3701⟩⟩,⟨⟨(R Z676 u46 46),(R Z4951 u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1787,(R (R Z5835 u124 124) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2818 53),(R Z6842 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3886,(R (R Z7389 u47 47) u77 77),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4344 u91 91) u112 112),(R Z7588 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z5302 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2095 57),(R Z6220 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3183 u46 46),Z7003,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z291,(R Z4739 u78 78),(R Z7743 u94 94),Z291⟩,⟨(R u121 Z1270 121),(R Z5475 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R Z6462 u88 88),Z2259,Z2259⟩,⟨Z3545,Z7145,Z3545,Z3545⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4857 u78 78) u103 103) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5687 u112 112),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2658,Z6720,Z2658,Z2658⟩,⟨Z3758,(R (R Z7297 u77 77) u94 94),Z3758,Z3758⟩⟩,⟨⟨Z738,(R Z4977 u126 126),Z738,Z738⟩,⟨(R u4 Z1831 4),(R (R Z5867 u124 124) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2920 57),(R Z6889 u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4007 u78 78) u103 103),(R Z7428 u88 88),(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4416 u126 126),(R Z7637 u88 88),(R u4 Z144 4)⟩,⟨Z1023,Z5335,Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R Z6274 u77 77),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3355,(R (R Z7056 u77 77) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z339 4),(R Z4778 u78 78),(R (R Z7791 u46 46) u47 47),(R u4 Z339 4)⟩,⟨Z1322,(R (R Z5497 u91 91) u126 126),Z1322,Z1322⟩,⟨Z2323,Z6526,Z2323,Z2323⟩,⟨Z3593,(R Z7190 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1587 96),(R Z5727 u103 103),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u120 Z2693 120),(R Z6760 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3800,(R (R Z7329 u47 47) u77 77),Z3800,Z3800⟩⟩,⟨⟨Z767,(R Z5036 u112 112),Z767,Z767⟩,⟨Z1865,Z6010,Z1865,Z1865⟩,⟨(R u121 Z2939 121),(R Z6913 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4039 u78 78) u124 124),(R (R Z7450 u47 47) u94 94),(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4592,(R (R Z7657 u47 47) u88 88),(R u68 Z163 68)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5391,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u106 Z2188 106),Z6318,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3417,Z7076,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4801 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,(R Z5537 u103 103),Z1364,Z1364⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6582,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3642,(R (R Z7228 u88 88) u94 94),Z3642,Z3642⟩⟩,⟨⟨Z618,Z4925,Z618,Z618⟩,⟨Z1712,(R Z5796 u112 112),Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z6785,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3863,(R (R (R Z7358 u46 46) u77 77) u94 94),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z854 65),(R Z5208 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),Z6082,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6936 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z4100,(R Z7480 u47 47),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4293,(R Z7567 u88 88),(R u65 Z24 65)⟩,⟨Z940,(R (R Z5266 u103 103) u126 126),Z940,Z940⟩,⟨Z2030,(R Z6170 u77 77),Z2030,Z2030⟩,⟨(R Z3077 u64 64),(R (R Z6979 u47 47) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4704 u126 126),(R Z7719 u46 46),(R Z249 u22 22)⟩,⟨(R Z1178 u88 88),(R (R Z5429 u91 91) u126 126),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,⟨Z3475,Z7123,Z3475,Z3475⟩⟩,⟨⟨Z512,(R (R Z4838 u78 78) u103 103),Z512,Z512⟩,⟨Z1471,(R Z5579 u126 126),Z1471,Z1471⟩,⟨(R Z2607 u118 118),(R Z6664 u47 47),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3726,(R Z7261 u46 46),Z3726,Z3726⟩⟩,⟨⟨Z706,(R Z4958 u91 91),Z706,Z706⟩,⟨Z1793,(R (R Z5841 u112 112) u126 126),Z1793,Z1793⟩,⟨(R u53 Z2822 53),(R Z6846 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z3976 u78 78),Z7403,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4360 u91 91) u124 124),(R (R Z7594 u47 47) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5312 u126 126) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2105 u42 42),(R Z6234 u77 77),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7023 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z304,(R Z4745 u78 78),(R Z7752 u94 94),Z304⟩,⟨(R Z1282 u91 91),(R (R Z5480 u91 91) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2267,(R (R Z6478 u46 46) u88 88),Z2267,Z2267⟩,⟨Z3550,(R Z7164 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z548 4),(R Z4871 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R Z5696 u126 126),Z1564,Z1564⟩,⟨Z2662,(R Z6732 u77 77),Z2662,Z2662⟩,⟨Z3762,(R Z7302 u77 77),Z3762,Z3762⟩⟩,⟨⟨Z748,(R Z5000 u126 126),Z748,Z748⟩,⟨(R u4 Z1837 4),Z5958,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2927 57),Z6893,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4017 u78 78),(R Z7434 u94 94),(R Z4017 u78 78),(R Z4017 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4488 u112 112),(R (R Z7643 u88 88) u94 94),(R u4 Z149 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5356 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u106 Z2175 106),(R (R Z6282 u47 47) u77 77),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3373,(R Z7060 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4784 u78 78) u91 91),Z7803,(R u4 Z346 4)⟩,⟨(R Z1335 u94 94),(R (R (R Z5507 u91 91) u124 124) u127 127),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2345 u77 77),(R Z6546 u94 94),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3598,Z7194,Z3598,Z3598⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4891 u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u120 Z2705 120),(R (R Z6769 u77 77) u94 94),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3823,(R (R Z7337 u77 77) u88 88),Z3823,Z3823⟩⟩,⟨⟨Z780,(R Z5045 u126 126),Z780,Z780⟩,⟨(R u53 Z1879 53),Z6022,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2943 121),(R (R Z6920 u77 77) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4044 u78 78) u126 126),Z7461,(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4641 u126 126),(R (R Z7670 u47 47) u88 88),(R u68 Z171 68)⟩,⟨Z1134,(R Z5398 u112 112),Z1134,Z1134⟩,⟨(R Z2210 u47 47),(R Z6334 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,Z7080,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1397,Z5553,Z1397,Z1397⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6594,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3651,(R Z7236 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z625,(R Z4935 u126 126),Z625,Z625⟩,⟨(R Z1736 u42 42),(R Z5810 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2745 117),(R Z6790 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3874,(R Z7364 u77 77),Z3874,Z3874⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5215 u91 91) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R u57 Z3002 57),Z6941,(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4117 u127 127),Z7490,(R Z4117 u127 127),(R Z4117 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4196 u91 91),(R Z7510 u88 88),(R u1 Z8 1)⟩,⟨Z892,Z5223,Z892,Z892⟩,⟨Z1968,Z6126,Z1968,Z1968⟩,⟨(R u57 Z3013 57),Z6960,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4667 u112 112) u126 126),(R (R (R Z7682 u46 46) u47 47) u88 88),(R u1 Z176 1)⟩,⟨Z1146,(R Z5411 u127 127),Z1146,Z1146⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,⟨Z3441,(R Z7092 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1410,(R Z5564 u126 126),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3686,(R Z7248 u94 94),Z3686,Z3686⟩⟩,⟨⟨Z658,(R Z4941 u103 103),Z658,Z658⟩,⟨(R u106 Z1749 106),(R Z5818 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2751 117),(R Z6820 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3879,(R Z7371 u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4313 u91 91),(R Z7576 u88 88),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z5290 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2045,(R Z6186 u88 88),Z2045,Z2045⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6989 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z258,(R (R Z4725 u124 124) u127 127),(R Z7733 u94 94),Z258⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R Z5455 u91 91) u103 103),(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨Z2238,(R Z6438 u47 47),Z2238,Z2238⟩,⟨Z3498,(R Z7131 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z519,(R (R Z4847 u78 78) u126 126),Z519,Z519⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z5654 u103 103),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,⟨Z3733,(R Z7275 u47 47),Z3733,Z3733⟩⟩,⟨⟨Z713,(R (R Z4965 u91 91) u127 127),Z713,Z713⟩,⟨Z1815,(R (R (R Z5850 u112 112) u124 124) u126 126),Z1815,Z1815⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6861,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,⟨(R Z3988 u78 78),Z7418,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4379 u103 103),(R Z7623 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5325 u91 91) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2121 121),(R (R Z6254 u77 77) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3331,Z7038,Z3331,Z3331⟩⟩,⟨⟨Z328,(R Z4768 u78 78),(R (R (R Z7763 u46 46) u47 47) u94 94),Z328⟩,⟨Z1305,(R (R Z5487 u91 91) u127 127),Z1305,Z1305⟩,⟨Z2295,(R Z6494 u94 94),Z2295,Z2295⟩,⟨Z3575,(R Z7179 u77 77),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z560 4),(R Z4877 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1569,(R (R Z5718 u103 103) u112 112),Z1569,Z1569⟩,⟨Z2674,Z6739,Z2674,Z2674⟩,⟨Z3784,(R (R Z7317 u47 47) u77 77),Z3784,Z3784⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z5011 u103 103) u127 127),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u68 Z1854 68),Z5978,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2932 121),(R Z6905 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7441 u47 47),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4512 u127 127),(R (R (R Z7648 u46 46) u88 88) u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R (R Z5370 u103 103) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2181 106),Z6300,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3385,(R (R Z7065 u47 47) u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4792 u78 78) u112 112),Z7825,(R u68 Z361 68)⟩,⟨(R Z1340 u94 94),Z5527,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2440,(R (R Z6555 u46 46) u94 94),Z2440,Z2440⟩,⟨Z3620,Z7207,Z3620,Z3620⟩⟩,⟨⟨Z602,(R (R Z4897 u78 78) u127 127),Z602,Z602⟩,⟨(R u1 Z1663 1),(R (R Z5745 u103 103) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R (R Z6776 u47 47) u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3839,(R Z7344 u77 77),Z3839,Z3839⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5055 u124 124) u127 127),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u117 Z1914 117),(R Z6054 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2948 57),(R Z6926 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4056,Z7466,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4224,Z7520,(R u1 Z12 1)⟩,⟨(R u86 Z901 86),(R Z5228 u112 112),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1975 u118 118),Z6142,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6968 u47 47),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z202 65),Z4676,(R Z7691 u94 94),(R u65 Z202 65)⟩,⟨Z1167,(R Z5419 u91 91),Z1167,Z1167⟩,⟨Z2223,Z6378,Z2223,Z2223⟩,⟨Z3452,(R Z7107 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z462 u42 42),(R Z4818 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1431 96),(R (R Z5570 u112 112) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2581,(R Z6638 u46 46),Z2581,Z2581⟩,⟨Z3692,(R Z7252 u94 94),Z3692,Z3692⟩⟩,⟨⟨Z666,Z4947,Z666,Z666⟩,⟨Z1765,(R Z5826 u126 126),Z1765,Z1765⟩,⟨(R u53 Z2761 53),Z6831,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3883,(R Z7383 u77 77),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4327 u91 91) u103 103),Z7583,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R Z5297 u112 112) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u120 Z2072 120),Z6210,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3180 u64 64),(R (R Z6997 u46 46) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z281,(R Z4735 u78 78),(R (R Z7737 u46 46) u94 94),Z281⟩,⟨(R u57 Z1242 57),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R (R Z6454 u88 88) u94 94),Z2242,Z2242⟩,⟨Z3505,(R Z7135 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z532,(R (R Z4853 u78 78) u103 103),Z532,Z532⟩,⟨Z1507,(R Z5673 u112 112),Z1507,Z1507⟩,⟨Z2647,Z6716,Z2647,Z2647⟩,⟨Z3739,(R (R Z7287 u46 46) u47 47),Z3739,Z3739⟩⟩,⟨⟨Z722,(R Z4972 u112 112),Z722,Z722⟩,⟨(R u4 Z1825 4),(R (R Z5861 u124 124) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2916 57),Z6886,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3996 u78 78),(R (R Z7424 u88 88) u94 94),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4399,(R Z7634 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z5331,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2128 121),(R Z6266 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4773 u78 78) u103 103),(R Z7783 u46 46),(R Z333 u103 103)⟩,⟨Z1313,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1313,Z1313⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6518 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3586,(R (R Z7184 u46 46) u77 77),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4882 u78 78) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1573,(R (R Z5723 u103 103) u126 126),Z1573,Z1573⟩,⟨(R Z2689 u56 56),Z6749,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3792,(R Z7323 u77 77),Z3792,Z3792⟩⟩,⟨⟨Z758,(R Z5029 u112 112),Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z5992 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4029 u78 78),(R Z7447 u94 94),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4548 u103 103) u126 126),(R Z7653 u88 88),(R u68 Z160 68)⟩,⟨(R u86 Z1108 86),(R Z5388 u126 126),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2185 106),Z6308,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3412,(R Z7072 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4797 u78 78) u126 126),(R (R Z7837 u46 46) u47 47),(R u68 Z373 68)⟩,⟨Z1349,(R Z5533 u103 103),Z1349,Z1349⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6562 u94 94),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3637,(R Z7223 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z607,Z4921,Z607,Z607⟩,⟨(R u65 Z1698 65),(R Z5789 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),Z6782,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3860,(R (R Z7353 u77 77) u94 94),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z845 65),(R Z5201 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),Z6070,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2955 57),Z6933,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z4076,Z7474,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4269 u103 103),Z7540,(R u1 Z17 1)⟩,⟨Z928,(R Z5234 u127 127),Z928,Z928⟩,⟨(R Z2001 u47 47),(R Z6158 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3073 u64 64),(R Z6976 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4691 u127 127),(R Z7701 u46 46),(R u65 Z214 65)⟩,⟨Z1175,(R (R Z5424 u91 91) u112 112),Z1175,Z1175⟩,⟨Z2228,Z6406,Z2228,Z2228⟩,⟨Z3470,(R Z7112 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4823 u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1450,(R Z5575 u126 126),Z1450,Z1450⟩,⟨Z2600,Z6654,Z2600,Z2600⟩,⟨Z3706,Z7257,Z3706,Z3706⟩⟩,⟨⟨(R Z677 u46 46),(R Z4952 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1788,(R (R Z5836 u124 124) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2819 53),(R Z6843 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z3931 u103 103),(R (R (R Z7392 u46 46) u47 47) u77 77),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4345 u91 91),(R Z7591 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z5306 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2097 57),(R Z6222 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7004,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z301,(R (R Z4740 u78 78) u103 103),(R (R Z7744 u46 46) u94 94),Z301⟩,⟨(R u121 Z1271 121),(R Z5476 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,(R Z6466 u88 88),Z2261,Z2261⟩,⟨Z3546,(R Z7149 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1524 u22 22) u32 32),(R (R Z5690 u112 112) u124 124),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨Z2659,(R Z6721 u94 94),Z2659,Z2659⟩,⟨Z3759,(R Z7298 u77 77),Z3759,Z3759⟩⟩,⟨⟨Z739,(R Z4978 u127 127),Z739,Z739⟩,⟨(R u4 Z1833 4),(R (R Z5868 u126 126) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2921 57),Z6890,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4008 u78 78) u103 103),(R Z7429 u88 88),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4419 u127 127),(R (R Z7639 u46 46) u88 88),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z5337 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2171 106),(R Z6276 u77 77),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3357,(R Z7057 u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4781 u78 78) u124 124),(R Z7792 u46 46),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z5498 u91 91) u127 127),Z1328,Z1328⟩,⟨Z2326,(R Z6534 u94 94),Z2326,Z2326⟩,⟨Z3594,Z7191,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1593,(R (R Z5730 u103 103) u126 126),Z1593,Z1593⟩,⟨(R u120 Z2698 120),(R Z6764 u77 77),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3801,(R (R Z7332 u77 77) u88 88),Z3801,Z3801⟩⟩,⟨⟨Z771,(R Z5037 u112 112),Z771,Z771⟩,⟨Z1871,(R Z6014 u46 46),Z1871,Z1871⟩,⟨(R u121 Z2940 121),(R Z6914 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4040 u78 78) u124 124),(R Z7451 u94 94),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4616 u126 126),(R Z7660 u88 88),(R u68 Z168 68)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5394 u124 124),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨Z3418,Z7077,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1367,(R (R Z5539 u103 103) u124 124),Z1367,Z1367⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6586 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3644,(R Z7229 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z619,(R Z4926 u103 103),Z619,Z619⟩,⟨Z1718,(R Z5797 u112 112),Z1718,Z1718⟩,⟨(R u117 Z2742 117),Z6787,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3866,(R (R (R Z7359 u47 47) u77 77) u94 94),Z3866,Z3866⟩⟩,⟨⟨Z859,(R Z5210 u91 91),Z859,Z859⟩,⟨Z1952,(R Z6086 u46 46),Z1952,Z1952⟩,⟨Z2999,Z6937,Z2999,Z2999⟩,⟨Z4104,(R (R Z7483 u46 46) u47 47),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4304 u124 124),(R (R Z7568 u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5267 u103 103) u127 127),Z941,Z941⟩,⟨Z2032,Z6174,Z2032,Z2032⟩,⟨(R Z3078 u64 64),(R Z6982 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z250,(R Z4705 u127 127),(R Z7720 u47 47),Z250⟩,⟨(R Z1179 u88 88),(R (R Z5430 u91 91) u127 127),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨Z3489,(R Z7124 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z514,(R (R Z4842 u78 78) u112 112),Z514,Z514⟩,⟨Z1472,(R Z5580 u127 127),Z1472,Z1472⟩,⟨(R Z2608 u118 118),Z6666,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3727,(R Z7262 u47 47),Z3727,Z3727⟩⟩,⟨⟨Z707,(R (R Z4959 u91 91) u112 112),Z707,Z707⟩,⟨Z1799,(R (R Z5842 u112 112) u127 127),Z1799,Z1799⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6848,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R Z3982 u78 78),(R Z7408 u47 47),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4364 u91 91) u126 126),Z7599,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z5313 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6238 u77 77),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3237 u47 47),(R Z7024 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z306,(R Z4746 u78 78),(R (R Z7755 u46 46) u94 94),Z306⟩,⟨Z1288,(R (R Z5481 u91 91) u112 112),Z1288,Z1288⟩,⟨(R Z2268 u42 42),(R (R Z6480 u46 46) u88 88),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3551,(R (R Z7167 u46 46) u47 47),Z3551,Z3551⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4873 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1565,(R Z5700 u126 126),Z1565,Z1565⟩,⟨Z2665,Z6733,Z2665,Z2665⟩,⟨Z3763,(R (R Z7303 u46 46) u77 77),Z3763,Z3763⟩⟩,⟨⟨Z749,(R Z5001 u127 127),Z749,Z749⟩,⟨(R u4 Z1838 4),Z5962,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2928 57),(R Z6898 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4019 u78 78),Z7436,(R Z4019 u78 78),(R Z4019 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4489,(R (R Z7644 u88 88) u94 94),(R u4 Z151 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5360 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u106 Z2176 106),(R (R Z6284 u47 47) u77 77),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3375,(R Z7061 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z347 4),(R Z4785 u78 78),Z7806,(R u4 Z347 4)⟩,⟨(R Z1336 u94 94),(R (R (R Z5508 u91 91) u126 126) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2346 u77 77),(R Z6548 u94 94),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3599,Z7196,Z3599,Z3599⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4892 u78 78) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2716 u124 124),(R Z6770 u77 77),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3830,(R (R Z7338 u77 77) u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z783 u32 32),(R Z5046 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2944 121),(R Z6921 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4045 u78 78) u127 127),Z7462,(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4649 u112 112),(R (R Z7674 u46 46) u88 88),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z5400 u112 112) u124 124),Z1135,Z1135⟩,⟨(R Z2212 u47 47),(R Z6336 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3425,(R Z7083 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4807 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R Z5556 u124 124),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6602,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3675,(R Z7238 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z653,(R Z4936 u127 127),Z653,Z653⟩,⟨(R Z1738 u42 42),(R (R Z5814 u124 124) u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2747 117),Z6807,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3875,(R Z7365 u77 77),Z3875,Z3875⟩⟩,⟨⟨(R Z887 u22 22),(R Z5216 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1959,(R Z6106 u77 77),Z1959,Z1959⟩,⟨(R u57 Z3003 57),(R Z6942 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4118 u127 127),(R Z7501 u88 88),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4197,Z7513,(R u1 Z9 1)⟩,⟨(R u86 Z895 86),(R Z5224 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1971 u118 118),(R Z6130 u94 94),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3014 57),(R Z6961 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4668 u112 112) u126 126),(R (R Z7683 u46 46) u88 88),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z5415 u124 124) u126 126),Z1151,Z1151⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨Z3443,(R Z7095 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R Z436 u77 77),(R Z4814 u78 78),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1415 u32 32),(R Z5565 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6620 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3689,(R Z7249 u94 94),Z3689,Z3689⟩⟩,⟨⟨Z660,Z4944,Z660,Z660⟩,⟨(R u106 Z1752 106),(R (R Z5820 u112 112) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6823 u88 88),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3880,(R Z7372 u77 77),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4315 u91 91),(R Z7578 u94 94),(R u65 Z30 65)⟩,⟨Z966,(R Z5291 u127 127),Z966,Z966⟩,⟨(R Z2053 u56 56),(R Z6194 u94 94),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6992 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4727 u124 124) u127 127),(R Z7734 u94 94),(R u86 Z264 86)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5457 u91 91) u103 103) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2239,(R Z6440 u47 47),Z2239,Z2239⟩,⟨Z3500,(R Z7132 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z520,(R (R Z4848 u78 78) u127 127),Z520,Z520⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5656 u103 103) u112 112),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2634,(R (R Z6690 u46 46) u47 47),Z2634,Z2634⟩,⟨Z3735,(R Z7279 u46 46),Z3735,Z3735⟩⟩,⟨⟨Z716,Z4967,Z716,Z716⟩,⟨(R Z1817 u103 103),(R (R (R Z5851 u112 112) u124 124) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z6866 u47 47),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7419 u46 46),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4380 u103 103),(R Z7624 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5326 u91 91) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2123 121),(R (R Z6256 u77 77) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4769 u78 78) u91 91),(R Z7773 u47 47),(R Z329 u103 103)⟩,⟨Z1310,(R (R Z5488 u91 91) u112 112),Z1310,Z1310⟩,⟨Z2313,(R Z6496 u94 94),Z2313,Z2313⟩,⟨Z3579,(R Z7180 u77 77),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z561 4),(R Z4878 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1570,(R Z5719 u103 103),Z1570,Z1570⟩,⟨Z2675,(R Z6744 u46 46),Z2675,Z2675⟩,⟨Z3786,(R (R Z7320 u77 77) u88 88),Z3786,Z3786⟩⟩,⟨⟨(R Z754 u77 77),(R Z5022 u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u68 Z1857 68),(R Z5982 u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2933 121),(R Z6907 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4025 u78 78),(R Z7444 u94 94),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4528 u103 103) u112 112),(R (R (R Z7649 u47 47) u88 88) u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R (R Z5371 u103 103) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2182 106),(R Z6302 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3386,(R Z7066 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z365 68),(R Z4793 u78 78),(R (R Z7827 u46 46) u47 47),(R u68 Z365 68)⟩,⟨Z1342,(R Z5529 u124 124),Z1342,Z1342⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R Z6556 u46 46) u94 94),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3632,(R Z7217 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z603,(R (R (R Z4901 u78 78) u124 124) u126 126),Z603,Z603⟩,⟨(R u1 Z1668 1),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2726 53),(R Z6777 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3854,(R Z7347 u77 77),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5056 u126 126) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),Z6058,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2950 57),(R Z6927 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z4060,(R Z7470 u46 46),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4248 u126 126),(R Z7522 u94 94),(R u1 Z13 1)⟩,⟨(R u86 Z908 86),Z5229,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨Z3067,(R Z6971 u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z207 65),(R Z4681 u124 124),(R Z7692 u94 94),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z5420 u91 91) u103 103),Z1169,Z1169⟩,⟨Z2224,(R Z6386 u46 46),Z2224,Z2224⟩,⟨Z3456,(R (R Z7108 u88 88) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4819 u78 78) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1432 96),(R (R Z5571 u112 112) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2582,(R Z6642 u47 47),Z2582,Z2582⟩,⟨Z3696,(R (R Z7253 u46 46) u94 94),Z3696,Z3696⟩⟩,⟨⟨Z669,(R Z4949 u124 124),Z669,Z669⟩,⟨Z1770,(R Z5827 u127 127),Z1770,Z1770⟩,⟨Z2806,(R Z6835 u46 46),Z2806,Z2806⟩,⟨Z3884,(R (R Z7384 u46 46) u77 77),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4328 u91 91) u103 103),(R Z7584 u46 46),(R u65 Z34 65)⟩,⟨Z970,(R Z5300 u124 124),Z970,Z970⟩,⟨(R (R Z2078 u103 103) u112 112),Z6214,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6998 u47 47) u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4736 u78 78) u91 91),(R (R Z7738 u47 47) u94 94),Z289⟩,⟨(R u57 Z1248 57),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R (R Z6456 u88 88) u94 94),Z2247,Z2247⟩,⟨Z3540,Z7137,Z3540,Z3540⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4854 u78 78) u103 103),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1510,(R Z5678 u126 126),Z1510,Z1510⟩,⟨Z2648,Z6718,Z2648,Z2648⟩,⟨Z3741,(R (R Z7295 u77 77) u88 88),Z3741,Z3741⟩⟩,⟨⟨Z736,Z4973,Z736,Z736⟩,⟨(R u4 Z1827 4),(R (R Z5862 u126 126) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2917 57),Z6887,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4004 u78 78),(R Z7426 u88 88),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4400,(R Z7635 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z5332,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2163 106),(R Z6270 u77 77),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3352,Z7048,Z3352,Z3352⟩⟩,⟨⟨Z334,(R Z4776 u78 78),(R Z7784 u47 47),Z334⟩,⟨Z1316,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1316,Z1316⟩,⟨(R Z2320 u46 46),(R Z6520 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3589,(R (R Z7185 u47 47) u77 77),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4883 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),(R (R Z5724 u103 103) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2691 u56 56),(R Z6754 u94 94),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3795,(R Z7326 u77 77),Z3795,Z3795⟩⟩,⟨⟨Z762,(R Z5034 u126 126),Z762,Z762⟩,⟨(R u68 Z1863 68),Z5998,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2937 121),Z6911,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4032 u78 78),(R Z7448 u94 94),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4551 u103 103) u127 127),(R Z7654 u88 88),(R u68 Z161 68)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R Z5389 u127 127),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R u106 Z2186 106),(R Z6310 u94 94),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3413,Z7073,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4798 u78 78) u127 127),(R (R Z7843 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1358,(R (R Z5535 u103 103) u112 112),Z1358,Z1358⟩,⟨Z2472,Z6570,Z2472,Z2472⟩,⟨Z3639,(R Z7224 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z609,(R Z4922 u91 91),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5793 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R Z6783 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3861,(R (R Z7356 u77 77) u94 94),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z849 65),(R Z5206 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1946 u46 46),Z6074,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6934 u88 88),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R Z4080 u103 103),(R Z7475 u46 46),(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4271 u103 103),Z7541,(R u1 Z18 1)⟩,⟨Z935,(R Z5256 u126 126),Z935,Z935⟩,⟨(R Z2002 u47 47),(R Z6160 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z3074 u64 64),(R Z6977 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4697 u124 124),(R Z7702 u47 47),(R Z225 u77 77)⟩,⟨(R Z1176 u88 88),(R Z5425 u91 91),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,(R Z6410 u94 94),Z2230,Z2230⟩,⟨Z3471,(R Z7118 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z493,(R (R Z4824 u78 78) u126 126),Z493,Z493⟩,⟨Z1469,(R Z5576 u127 127),Z1469,Z1469⟩,⟨Z2601,(R Z6658 u46 46),Z2601,Z2601⟩,⟨Z3719,Z7259,Z3719,Z3719⟩⟩,⟨⟨(R Z678 u46 46),(R Z4954 u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1789,(R (R Z5837 u126 126) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2820 53),(R (R Z6844 u46 46) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z3971 u127 127),(R Z7399 u88 88),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4347 u91 91),(R Z7592 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5310 u124 124) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2100 57),(R Z6224 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3233 u64 64),(R Z7005 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z302,(R Z4742 u78 78),(R Z7746 u94 94),Z302⟩,⟨(R u121 Z1279 121),(R (R Z5478 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),(R Z6470 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3547,(R Z7155 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4869 u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5691 u112 112) u126 126),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2660,Z6722,Z2660,Z2660⟩,⟨Z3760,(R Z7299 u77 77),Z3760,Z3760⟩⟩,⟨⟨Z740,(R Z4991 u103 103),Z740,Z740⟩,⟨(R u4 Z1834 4),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2922 57),(R Z6891 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4015 u78 78),(R (R Z7430 u46 46) u88 88),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4420 u127 127),(R (R Z7640 u47 47) u88 88),(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R Z5339 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2173 106),(R (R Z6278 u46 46) u77 77),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3359,(R (R Z7058 u77 77) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4782 u78 78) u126 126),(R Z7794 u47 47),(R u4 Z341 4)⟩,⟨Z1329,(R (R Z5501 u91 91) u126 126),Z1329,Z1329⟩,⟨Z2342,(R Z6538 u94 94),Z2342,Z2342⟩,⟨Z3595,(R Z7192 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5732 u103 103) u112 112),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u120 Z2699 120),(R (R Z6767 u77 77) u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3803,(R (R (R Z7333 u77 77) u88 88) u94 94),Z3803,Z3803⟩⟩,⟨⟨Z773,(R (R Z5040 u112 112) u126 126),Z773,Z773⟩,⟨(R u53 Z1874 53),(R Z6018 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2941 121),(R Z6917 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4041 u78 78) u126 126),(R Z7457 u46 46),(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4627,(R Z7662 u88 88),(R u68 Z169 68)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R Z5395 u126 126),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨Z2193,Z6326,Z2193,Z2193⟩,⟨Z3420,(R Z7078 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4804 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R (R Z5540 u103 103) u126 126),Z1394,Z1394⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6588 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3645,(R Z7230 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z620,(R Z4930 u112 112),Z620,Z620⟩,⟨(R Z1734 u42 42),(R (R Z5801 u112 112) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2743 117),Z6788,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3868,(R (R Z7360 u77 77) u94 94),Z3868,Z3868⟩⟩,⟨⟨Z864,(R (R Z5211 u91 91) u103 103),Z864,Z864⟩,⟨Z1954,(R Z6090 u47 47),Z1954,Z1954⟩,⟨(R u57 Z3000 57),Z6938,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4112 u124 124),(R Z7484 u46 46),(R Z4112 u124 124),(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4308 u126 126),(R Z7571 u88 88),(R u65 Z26 65)⟩,⟨Z942,(R Z5284 u127 127),Z942,Z942⟩,⟨Z2035,Z6176,Z2035,Z2035⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6983,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4707 u127 127),(R Z7723 u46 46),(R Z251 u22 22)⟩,⟨(R Z1180 u88 88),(R (R Z5447 u91 91) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨Z3491,(R Z7125 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z515,(R Z4843 u78 78),Z515,Z515⟩,⟨Z1473,(R (R Z5584 u124 124) u126 126),Z1473,Z1473⟩,⟨Z2610,(R Z6674 u46 46),Z2610,Z2610⟩,⟨Z3729,Z7265,Z3729,Z3729⟩⟩,⟨⟨Z708,(R Z4960 u91 91),Z708,Z708⟩,⟨Z1805,(R (R Z5844 u112 112) u124 124),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6852 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R Z3984 u78 78),(R Z7411 u88 88),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4367 u91 91) u127 127),(R Z7601 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5320 u91 91) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6246 u77 77) u88 88),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,(R Z7027 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z309,(R (R Z4748 u78 78) u124 124),(R (R Z7756 u47 47) u94 94),Z309⟩,⟨Z1299,(R Z5482 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2270 106),(R (R Z6482 u47 47) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3566,(R Z7173 u77 77),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4874 u78 78) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R (R Z5705 u124 124) u126 126),Z1566,Z1566⟩,⟨Z2666,Z6734,Z2666,Z2666⟩,⟨Z3775,(R (R Z7304 u47 47) u77 77),Z3775,Z3775⟩⟩,⟨⟨Z750,(R Z5006 u103 103),Z750,Z750⟩,⟨(R u68 Z1848 68),(R Z5966 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2929 57),(R Z6901 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4020 u78 78),Z7438,(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4496,(R (R Z7645 u88 88) u94 94),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5361 u126 126),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u106 Z2177 106),(R Z6286 u77 77),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3376,(R Z7062 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z351 4),(R Z4787 u78 78),Z7810,(R u4 Z351 4)⟩,⟨(R Z1337 u94 94),(R Z5521 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2347 u77 77),(R Z6552 u94 94),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3601,Z7197,Z3601,Z3601⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4893 u78 78) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2721 53),(R Z6773 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3833,(R (R (R Z7339 u46 46) u77 77) u88 88),Z3833,Z3833⟩⟩,⟨⟨(R Z784 u32 32),(R Z5049 u126 126),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1903 117),Z6042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2945 121),(R (R Z6922 u77 77) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4047 u78 78) u127 127),Z7463,(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4652 u112 112),(R (R Z7675 u47 47) u88 88),(R u68 Z173 68)⟩,⟨Z1136,(R (R Z5401 u112 112) u126 126),Z1136,Z1136⟩,⟨(R Z2214 u47 47),(R Z6338 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3427,Z7086,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4808 u78 78) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,(R Z5557 u126 126),Z1403,Z1403⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6606,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3680,Z7239,Z3680,Z3680⟩⟩,⟨⟨Z654,(R Z4937 u91 91),Z654,Z654⟩,⟨Z1739,(R (R Z5815 u124 124) u127 127),Z1739,Z1739⟩,⟨(R u117 Z2748 117),Z6809,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3876,(R (R Z7366 u46 46) u77 77),Z3876,Z3876⟩⟩,⟨⟨Z888,(R (R Z5219 u91 91) u124 124),Z888,Z888⟩,⟨Z1961,Z6110,Z1961,Z1961⟩,⟨(R u57 Z3010 57),(R Z6943 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4119 u127 127),(R (R Z7502 u88 88) u94 94),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30458 ok30458)

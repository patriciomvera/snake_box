import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33976 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473779) (lf 140750240546878) (lf 155653)) (node (lf 2751782949) (lf 1035945568885194780) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 918836584605384762) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 2097379) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 102265185689658) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1026932875830526028) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229187940496) (lf 9372081008709192351820) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 17181032462) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 1026932874152804428) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1135009369000722476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 9298185957018279116896) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 87971265249306) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477269) (lf 6040158236) (lf 33537319477269) (lf 33537319477269)) (node (lf 175926021685280) (lf 9371873826633658515502) (lf 175926021685280) (lf 175926021685280)) (node (lf 8707908163813707907236) (lf 1022425977802244128) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 127554087092256) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3441021) (lf 7969930291925018607676) (lf 1597587)) (node (lf 1400875) (lf 1144040757645852700) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8486457139288823463994) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 84671790792716) (lf 17114718439) (lf 17114718439))) (node (node (lf 79174300680324) (lf 138549069406332) (lf 79174300680324) (lf 79174300680324)) (node (lf 483379) (lf 1144030864188883028) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 8486511193479468286030) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072827) (lf 1153009475469443092) (lf 2072827) (lf 2072827))) (node (node (lf 954862087250813060) (lf 1035944471454072916) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 1144027563506122796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101255839) (lf 1022435872064864268) (lf 15101255839) (lf 15101255839)) (node (lf 3277079) (lf 108861986488346) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1135002771930857500) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 9371954891426951331886) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274597) (lf 1022435873809694758) (lf 7047274597) (lf 7047274597)) (node (lf 3375445) (lf 140749837746214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 2953019397) (lf 17181425726) (lf 1171591)) (node (lf 26941055082509) (lf 837765198806204462) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758518798) (lf 9298167921729048674362) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 811059) (lf 846777894411141132) (lf 811059) (lf 811059))) (node (node (lf 7600842271574514024582) (lf 138547391594540) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973740181) (lf 1144039660281905252) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 1135023662652145748) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089087) (lf 107762072190996) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 1135030259721961479) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 139646433181740) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769312) (lf 1022413882368851988) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260711) (lf 6936768493214165762080) (lf 3260711) (lf 3260711))) (node (node (lf 123156108083344) (lf 963872580610506780) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 918833286070501428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 124807724597316) (lf 892971) (lf 892971)) (node (lf 3490139) (lf 103365904662576) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 125351036682245) (lf 17181573200) (lf 1384581)) (node (lf 97318524510351) (lf 1144013272002838580) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465229) (lf 9298113888429124780108) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056518695862450) (lf 1153049057351761932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1026919680013271092) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 927840484519739436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 9298167937122211463254) (lf 14430134423) (lf 14430134423)) (node (lf 17249059068) (lf 6494001593950499291158) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404368996933625331722) (lf 113260301500444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8523341883) (lf 7822257252446690033710) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1044959918186889238) (lf 811075) (lf 811075)) (node (lf 3473719) (lf 103364830920736) (lf 3473719) (lf 3473719))) (node (node (lf 8412526037914533249156) (lf 963883575726948380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 8265105214304626065460) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 15235317828) (lf 1958059) (lf 1958059)) (node (lf 3424615) (lf 118759067680816) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 140750777417798) (lf 1138821)) (node (lf 7046766629) (lf 125351037190172) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 9371864826031473524794) (lf 13758980291) (lf 13758980291)) (node (lf 138554371768524) (lf 5903597691702104670220) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624270987) (lf 116558836834388) (lf 13624270987) (lf 13624270987)) (node (lf 401449) (lf 963883580558852174) (lf 401449) (lf 401449)) (node (lf 6107619411) (lf 8412670173988967317582) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 5903651739295679725588) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 963883578881130574) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559987) (lf 963882476215304236) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905638600) (lf 9298194966416557129828) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162383) (lf 96767358402586) (lf 3162383) (lf 3162383))) (node (node (lf 88521357615247) (lf 138546786959388) (lf 88521357615247) (lf 88521357615247)) (node (lf 4765294659) (lf 8412670156396781273134) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371846) (lf 1044959918857977888) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375437) (lf 8560081973902582349860) (lf 3375437) (lf 3375437)))) (node (node (node (lf 172037) (lf 3359103) (lf 8560262131081817030716) (lf 172037)) (node (lf 3959808043) (lf 102265185058860) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 8265105217603160948794) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 6936696424625011425292) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 95666571690028) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 1035945572643422294) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 9298185947122674466894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 828759098391920660) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 1008923973201428566) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124061) (lf 1026937269984591916) (lf 4094124061) (lf 4094124061)) (node (lf 17114521807) (lf 1022399588314824718) (lf 17114521807) (lf 17114521807)) (node (lf 3244315) (lf 8560226083593100328986) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 927840484519739420) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 7527109350565335220276) (lf 125907840344261) (lf 125907840344261)) (node (lf 860261) (lf 1022424879364341808) (lf 860261) (lf 860261)) (node (lf 3490133) (lf 1153035864956862502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 139271) (lf 95666571690012) (lf 127556503011396) (lf 139271)) (node (lf 90673421238059478307651596) (lf 963865988372807726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858267791) (lf 9298194943326812946490) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007267) (lf 140749837533196) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 837765192095219756) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 1720444884832075838) (lf 118757188632596) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805780629) (lf 1035953267681312868) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 1035953265466703916) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821465) (lf 1022435872601735188) (lf 17248821465) (lf 17248821465)) (node (lf 3440941) (lf 8560081971703559094304) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 1035930175722176540) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 7822347327737772490804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 118759604838488) (lf 909355) (lf 909355)) (node (lf 3408225) (lf 7969849220534656024624) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646737) (lf 126450682527751) (lf 17181769832) (lf 1646737)) (node (lf 105015240155279) (lf 963872585442574394) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223437) (lf 8486466156383682871372) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 87970459942926) (lf 958549) (lf 958549))) (node (node (lf 14027071633) (lf 102263507599418) (lf 14027071633) (lf 14027071633)) (node (lf 170428463464486) (lf 1008905279020367916) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777753) (lf 9371972927815693402198) (lf 1777753) (lf 1777753)) (node (lf 17249042656) (lf 12349259798) (lf 17249042656) (lf 17249042656))) (node (node (lf 86871821664394) (lf 123155906297884) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866543) (lf 8412553062806469427246) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 124806919045146) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 1153025968949411872) (lf 3473723) (lf 3473723))) (node (node (lf 6912532515) (lf 1035941170838618140) (lf 6912532515) (lf 6912532515)) (node (lf 14027399367) (lf 1135006070466101300) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 1153049059767681072) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 14497022040) (lf 1138823)) (node (lf 12416524455) (lf 1026943867054456860) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 8265069188806141919290) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909391) (lf 828743704692031500) (lf 909391) (lf 909391))) (node (node (lf 1155085) (lf 10604290138) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 1135020366399242318) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 8412679181188222074958) (lf 14295916739) (lf 14295916739)) (node (lf 25233883240) (lf 1153006176934510612) (lf 25233883240) (lf 25233883240))) (node (node (lf 83417800140907063963435012) (lf 1026933973664432206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 1135019264605519916) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 1022399588180606988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326223) (lf 12349292570) (lf 3326223) (lf 3326223))) (node (node (lf 105014166282383) (lf 918829986595848220) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624729795) (lf 9298122879135705120814) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022425978070679588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 114360215797796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 3473791) (lf 1153030369009254462) (lf 1220741)) (node (lf 11745452195) (lf 117658348077100) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697804) (lf 9371909862027747311674) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657385143260479568) (lf 1153009474932572172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 96217938927759) (lf 102258474057735) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661834773) (lf 138549069316186) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530389) (lf 8265105231896812109908) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 855785094202769428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191810515078) (lf 1135024762902249558) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064438813) (lf 1008923970718318636) (lf 33539064438813) (lf 33539064438813)) (node (lf 139653010866382) (lf 124806918946830) (lf 139653010866382) (lf 139653010866382)) (node (lf 3211553) (lf 17181130778) (lf 3211553) (lf 3211553))) (node (node (lf 6509830169) (lf 1008905279020367900) (lf 6509830169) (lf 6509830169)) (node (lf 8412670170696942895236) (lf 837768492777685044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 15235153968) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178841) (lf 882806693846089776) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598041) (lf 102263641554972) (lf 1153035867104346182) (lf 598041)) (node (lf 26941189349391) (lf 1135002774213197870) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 7896134317226884448332) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 963865983540641836) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540279456911474710) (lf 9371972926716181774420) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 141304358887615) (lf 5903651740395191353366) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14563942553) (lf 1135033558861054054) (lf 14563942553) (lf 14563942553)) (node (lf 16912982196) (lf 1144052852273938476) (lf 16912982196) (lf 16912982196)) (node (lf 17248821409) (lf 1022405086409916438) (lf 17248821409) (lf 17248821409)) (node (lf 3375413) (lf 882806692772347936) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 954875276826345500) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 8412643138097551884340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 127558584041576) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3514795) (lf 1153029268558086192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 139646432673797) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1035930179480633402) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 1026932871938129996) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 1135009369739460666) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 918836583665713196) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288983) (lf 1135030259721961562) (lf 6510288983) (lf 6510288983)) (node (lf 3449251) (lf 114359276273686) (lf 3449251) (lf 3449251))) (node (node (lf 837756402512576650) (lf 139648580960284) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044462) (lf 7600977388355065577518) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 15234973722) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 8560181050895361425440) (lf 3375425) (lf 3375425))) (node (node (lf 127005338443943) (lf 116554273030172) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9371954894725486215220) (lf 14564270277) (lf 14564270277)) (node (lf 1024109) (lf 1044959922079203408) (lf 1024109) (lf 1024109)) (node (lf 3441009) (lf 972880885953790012) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 140753059119208) (lf 1204363)) (node (lf 15637749925) (lf 1035953265466703900) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 7896161328929044070458) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1153002877862707212) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 125354929856612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1008922875367522388) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 1026933971449757774) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1024123) (lf 7674566191972782178324) (lf 1024123) (lf 1024123))) (node (node (lf 117110136316053) (lf 963886877416013908) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029098) (lf 113255738097708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547386998810) (lf 1022413881831981068) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3293461) (lf 103364428267546) (lf 3293461) (lf 3293461))) (node (node (lf 105014032031895) (lf 95663551791132) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 1135002771931217966) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1044959919126413348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490127) (lf 96768163708966) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 10603429893) (lf 1153035866567475262) (lf 122887)) (node (lf 12550758539) (lf 126454441230380) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1135009369000984634) (lf 44535523139599) (lf 44535523139599)) (node (lf 1657384043480219696) (lf 7674638245168773726220) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6420178585566483398790) (lf 8926216236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716799950764785684) (lf 1135030262003892320) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771093) (lf 9371909876321398472788) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445872513900345131196) (lf 103364025614356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972893719) (lf 138547525812314) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 123151745499180) (lf 8389107765) (lf 8389107765)) (node (lf 139652339712158) (lf 15234875406) (lf 139652339712158) (lf 139652339712158)) (node (lf 3227941) (lf 6494001599448057430048) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821472912) (lf 1144013269854748700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 47834057990211) (lf 9371783757939645825076) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108407095464) (lf 103366441852988) (lf 128108407095464) (lf 128108407095464)) (node (lf 3359067) (lf 1044936280431722544) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 8926216220) (lf 1153049061244076102) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 927840489888661556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 7896161338824648720460) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 1153035863212032012) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 1135002772535476270) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1135002771930857516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 1026938369496268886) (lf 16577667287) (lf 16577667287)) (node (lf 17114718399) (lf 7674566193072293806102) (lf 17114718399) (lf 17114718399))) (node (node (lf 50031738724379) (lf 95668115193884) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 8264952088618760306734) (lf 8523341883) (lf 8523341883)) (node (lf 141302345375905) (lf 124806919012374) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 1044936279357980704) (lf 3522869) (lf 3522869))) (node (node (lf 125905424130211) (lf 1026932871938015260) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286983) (lf 8265096207105371308084) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 1022435875286089788) (lf 1941707) (lf 1941707)) (node (lf 3457381) (lf 7969930285327948841008) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1812062219) (lf 10604306476) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 954875281792467020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8265082710607389065360) (lf 9298167931624653324364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 12349194254) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 954875280114745420) (lf 10134659219) (lf 10134659219)) (node (lf 12416516248) (lf 102260621656108) (lf 12416516248) (lf 12416516248)) (node (lf 6510288969) (lf 1144039658134208602) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 6493974574551758274586) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 112155286667292) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228358177) (lf 9371864819434403758126) (lf 4228358177) (lf 4228358177)) (node (lf 134705812644037) (lf 1022413883174158368) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522881) (lf 1153035864554209312) (lf 3522881) (lf 3522881))) (node (node (lf 1035920284480454790) (lf 1144030862041055260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 9372080995515052818484) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645)) (node (lf 3539313) (lf 936853188446388286) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 13154844740) (lf 286725)) (node (lf 3288670247) (lf 1135024762163740700) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 8265060181606887161914) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 2097275) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 112160790339660) (lf 13624254603) (lf 13624254603)) (node (lf 401455) (lf 1135019266887614540) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 1153049057485979662) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 1135019265209892940) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1144016568389681196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764505) (lf 9371972933313251541088) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195149) (lf 8560009910810986151962) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 123151745122332) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441185969645944864) (lf 7896161322331974303790) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003056068993060733092) (lf 1022431475360464928) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 17181179936) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3473789) (lf 114361826410556) (lf 1597603)) (node (lf 3154485291) (lf 1144052852273938460) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 9298113878533520130106) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 139648581017726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 117658348109910) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 9298167932724164952142) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 828752501322055700) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1135023663256404052) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 963886874261880876) (lf 1548349) (lf 1548349)) (node (lf 17114603727) (lf 15234859020) (lf 17114603727) (lf 17114603727)) (node (lf 3326231) (lf 8560181047596826542106) (lf 3326231) (lf 3326231))) (node (node (lf 10671546511) (lf 1144009971319816220) (lf 10671546511) (lf 10671546511)) (node (lf 125907840311491) (lf 8486529190285791756334) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 15235072038) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 1153025969352065062) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 8925839388) (lf 1153030369411907652) (lf 1237127)) (node (lf 33538124849165) (lf 918829992099020846) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920480632667160590) (lf 9371954898024021098554) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 139646903238700) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 1144040759793533030) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 1144030862041104468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210015244730478) (lf 7969930269934786052116) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10805780631) (lf 1144037459580928096) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 1026943867054456876) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556703776) (lf 124806918995988) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 7674638256163890004000) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 102260621656092) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 8265060178308352278580) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 124808529903696) (lf 909411) (lf 909411)) (node (lf 3539291) (lf 8560136023695180660784) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 125353251864604) (lf 1153049061915164752) (lf 1646725)) (node (lf 105015240155303) (lf 918836589168787514) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465225) (lf 9371900864724097204300) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8559982882616152113166) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 4228276263) (lf 954862082686615596) (lf 4228276263) (lf 4228276263)) (node (lf 16577650887) (lf 9371954913417183887446) (lf 16577650887) (lf 16577650887)) (node (lf 141304291885280) (lf 7305658333195195957270) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 102815008776339) (lf 116558836432924) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 1022405086678351898) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 1153024869437767712) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682161262724) (lf 113255738097692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047094345) (lf 9371909858729212428340) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787)) (node (lf 3457383) (lf 8560262124484747264048) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 972891881070067792) (lf 1204357)) (node (lf 7046832169) (lf 126450683035676) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 7822347331036307374138) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 116558836850772) (lf 11476885643) (lf 11476885643)) (node (lf 401425) (lf 113260301598798) (lf 401425) (lf 401425)) (node (lf 6107586627) (lf 9298113889528636407886) (lf 6107586627) (lf 6107586627)) (node (lf 139654554501334) (lf 828747003763834900) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 112156226453548) (lf 105016045559979) (lf 105016045559979)) (node (lf 8265118743802991411352) (lf 9371981942711529554020) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3211535) (lf 1153018271965249562) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282395) (lf 139646432804892) (lf 105014166282395) (lf 105014166282395)) (node (lf 13356277955) (lf 9298113871936450363438) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209916567371814) (lf 140752723378208) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391821) (lf 846777896021753892) (lf 3391821) (lf 3391821)))) (node (node (node (lf 303109) (lf 3383707) (lf 127555966140476) (lf 303109)) (node (lf 3154468875) (lf 112160789856300) (lf 3154468875) (lf 3154468875)) (node (lf 1062963875027697860) (lf 8412679170193105797178) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040714415) (lf 7674566187574735667212) (lf 16040714415) (lf 16040714415))) (node (node (lf 9961448974183116652550) (lf 98964972404780) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1135024764445753430) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 9371972923417646891086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 96766955749396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7895918115861830975622) (lf 1026938371710943318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 1135023662652096556) (lf 8389107771) (lf 8389107771)) (node (lf 14430101663) (lf 1022405085873045518) (lf 14430101663) (lf 14430101663)) (node (lf 3277083) (lf 1153035864151556122) (lf 3277083) (lf 3277083))) (node (node (lf 2214830105) (lf 954862082686615580) (lf 2214830105) (lf 2214830105)) (node (lf 125908377247941) (lf 7600896326860307644468) (lf 125908377247941) (lf 125908377247941)) (node (lf 860233) (lf 1022425978875985968) (lf 860233) (lf 860233)) (node (lf 3359063) (lf 17181229094) (lf 3359063) (lf 3359063)))) (node (node (node (lf 139269) (lf 98964972404764) (lf 17181474884) (lf 139269)) (node (lf 90673421238057828838834188) (lf 95668115554350) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 9371981919621785370682) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 7969840193544191967244) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 927837189676056622) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447573) (lf 918829986595848236) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 9371954912317672259668) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249067255) (lf 127553281785876) (lf 17249067255) (lf 17249067255))) (node (node (lf 12416393365) (lf 1135032459349426276) (lf 12416393365) (lf 12416393365)) (node (lf 12685099188) (lf 1135032458745249836) (lf 12685099188) (lf 12685099188)) (node (lf 15101272225) (lf 9932922900) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 1153018272367902752) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 1135009369000722460) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 7896134304032744914996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 1507427) (lf 811083) (lf 811083)) (node (lf 3440993) (lf 104465416306736) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384601) (lf 126452897726492) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 102265185321018) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223433) (lf 9298122895628379537484) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 1153009475066789902) (lf 958517) (lf 958517))) (node (node (lf 14027202705) (lf 1008908580038639674) (lf 14027202705) (lf 14027202705)) (node (lf 170428463464470) (lf 1026919677798285356) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287348821) (lf 9372081014206750490710) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 140749837615126) (lf 3195139) (lf 3195139))) (node (node (lf 102265185853586) (lf 125354929586204) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866527) (lf 8486340039101441851438) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 1022420479841370138) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 107762877497376) (lf 3506491) (lf 3506491))) (node (node (lf 6912598055) (lf 1135020364117164060) (lf 6912598055) (lf 6912598055)) (node (lf 14564270279) (lf 1144013269855060020) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 13959454800) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3285391) (lf 855787295641944124) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 140751985377368) (lf 1204359)) (node (lf 15637749927) (lf 1035951066443415580) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 8486430117691059191866) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 6936642381429482881036) (lf 909359) (lf 909359))) (node (node (lf 24740957921293) (lf 10604306522) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879694480) (lf 1144027565653999694) (lf 11879694480) (lf 11879694480)) (node (lf 14295916691) (lf 9298122896727891165262) (lf 14295916691) (lf 14295916691)) (node (lf 25233883224) (lf 6493974571253223391252) (lf 25233883224) (lf 25233883224))) (node (node (lf 83418980732527781374738436) (lf 1135020364721520718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 1144026463994478636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627771322520) (lf 1022401787203895308) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178773) (lf 140749837647898) (lf 3178773) (lf 3178773))) (node (node (lf 10805829775) (lf 927837185984806940) (lf 10805829775) (lf 10805829775)) (node (lf 14161600707) (lf 9371909855430677545006) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1022431475628900388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359055) (lf 1153035864822644772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1351813) (lf 3506559) (lf 7969930293024530235454) (lf 1351813)) (node (lf 12550791339) (lf 10603937836) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 1008908577555562554) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260479536) (lf 828752500785184780) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 96217938911371) (lf 102263641554988) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 139648580960346) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719037) (lf 12349243412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 123154228576346) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1026938369496236076) (lf 68723570860061) (lf 68723570860061)) (node (lf 123159665295518) (lf 1022425976594284558) (lf 123159665295518) (lf 123159665295518)) (node (lf 3244321) (lf 1153049058291286042) (lf 3244321) (lf 3244321))) (node (node (lf 6509830161) (lf 1026919677798285340) (lf 6509830161) (lf 6509830161)) (node (lf 8412670172895966150788) (lf 8264979113515059462196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542568) (lf 1044959919931719728) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227993) (lf 936849889374634032) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 8560262136579375169606) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1144009973467955246) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197967) (lf 8265069198701746569292) (lf 13893197967) (lf 13893197967)) (node (lf 2023603) (lf 107761535320076) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1008901983103090734) (lf 3288604689) (lf 3288604689)) (node (lf 103915996881045) (lf 95663551791148) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540278906820018198) (lf 9371981933915436531796) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 17249067199) (lf 6493947550754970746902) (lf 17249067199) (lf 17249067199))) (node (node (lf 14564139161) (lf 1144052852743716988) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 6862999539014284247086) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 1022407285433204758) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 936849888300892192) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 963882476215304220) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9371873829932193398836) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 17181376611) (lf 1958125) (lf 1958125)) (node (lf 3375461) (lf 7969885249331675054128) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 139646903238684) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1135009371282964538) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 1135019264605634636) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 7674638246268285353998) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 12416614568) (lf 927843783054671916) (lf 12416614568) (lf 12416614568)) (node (lf 53332287348761) (lf 1144037459110920282) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 1153035863883120662) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 95660598984732) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044446) (lf 7822338317239982850094) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280612) (lf 1044959918455324698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 1153030366995988512) (lf 3408193) (lf 3408193))) (node (node (lf 127005338427555) (lf 1008922871206674460) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 8486529193584326639668) (lf 15638012101) (lf 15638012101)) (node (lf 893005) (lf 140751447810128) (lf 893005) (lf 893005)) (node (lf 3457393) (lf 12617973820) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1153025970828460092) (lf 1335435)) (node (lf 12416589993) (lf 1135032458745249820) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386436) (lf 954865381624414266) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 5903633720499123699724) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 125354929872996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 434227) (lf 1026937273877037140) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 1135020364117262414) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 1008922873689800788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 1008919572671741996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 1022420478901846028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 1153024869035114522) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1008901980485435420) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1144009971320176686) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 1153018272770555942) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 10604290076) (lf 118760007204926) (lf 188423)) (node (lf 26941055131685) (lf 138549069316140) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 1144016568389943354) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 96766418878476) (lf 958547) (lf 958547))) (node (node (lf 7600770206283894702214) (lf 123154228576300) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025196665124454420) (lf 1144037461258649696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1008922871206723668) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975676) (lf 8560136008302017871892) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214797333) (lf 1026943869269082208) (lf 2214797333) (lf 2214797333)) (node (lf 4094009373) (lf 125351037190188) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 828753601639006240) (lf 3309861) (lf 3309861))) (node (node (lf 123156108132504) (lf 918836583665713180) (lf 123156108132504) (lf 123156108132504)) (node (lf 56630151012419) (lf 7600977391653600460852) (lf 56630151012419) (lf 56630151012419)) (node (lf 909421) (lf 103366442049596) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 140749837828144) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 9060433948) (lf 118761215164496) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 954862087652933684) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781587041621250719886) (lf 954875277229064268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 118756651761676) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 1144009971790233646) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1144009971319816236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384919) (lf 1135024762163773526) (lf 14564384919) (lf 14564384919)) (node (lf 9445881521099734106302) (lf 7969714098252183502870) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 98966650126364) (lf 50031738707987) (lf 50031738707987)) (node (lf 516143) (lf 9371756733043346669614) (lf 516143) (lf 516143)) (node (lf 1153045214162190496) (lf 1022425977131155478) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359031) (lf 140749837697056) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 1035940071326973980) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 8412670159695316156468) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 15235252284) (lf 1941675) (lf 1941675)) (node (lf 3539301) (lf 114361021104176) (lf 3539301) (lf 3539301)))) (node (node (node (lf 5033385995) (lf 95668115922990) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 963882481047224396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 9371954907919625748556) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 140749837549582) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 963882479369502796) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 1008908577555300396) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288921) (lf 1135033558256894042) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025429) (lf 113254932512796) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228259873) (lf 7896134300734210031662) (lf 4228259873) (lf 4228259873)) (node (lf 130307497435301) (lf 124806919094304) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 118757993938976) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583082487942) (lf 117653784674332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 7600977394952135344186) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 140751984681048) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 972881985465417790) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3539315) (lf 140750643200068) (lf 155659)) (node (lf 7046766631) (lf 1144031961552699420) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 8412634134196832010298) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 2097403) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 113260301951054) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 1144026466142371916) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 954876376740692046) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 1144026464464650316) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 927853678659469356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622493385) (lf 9298194964217533874272) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 1153009475872096282) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 125351036813340) (lf 33537050976269) (lf 33537050976269)) (node (lf 175926021586976) (lf 954858784554647598) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 1022435873407041568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 1153049058693939232) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 1153035866433257532) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 95668115193900) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 9371900854828492554298) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 6493974566855176880140) (lf 16040911023) (lf 16040911023))) (node (node (lf 112159649513604) (lf 139648581034110) (lf 112159649513604) (lf 112159649513604)) (node (lf 12148170915) (lf 1008923974879150166) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 9371954909019137376334) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 6936714443421567451156) (lf 2056379) (lf 2056379))) (node (node (lf 10256777027746147745798) (lf 1144030862511161428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124085) (lf 116554273030188) (lf 4094124085) (lf 4094124085)) (node (lf 15101190303) (lf 1044959917515800588) (lf 15101190303) (lf 15101190303)) (node (lf 3162395) (lf 7969930273233320935450) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 837768490630152220) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 9371972905825460846638) (lf 125908377182403) (lf 125908377182403)) (node (lf 860263) (lf 1044959919260631078) (lf 860263) (lf 860263)) (node (lf 3424597) (lf 1153030367398641702) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 9060057116) (lf 1153035866970128452) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 927837191353778222) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448523) (lf 8486529196882861523002) (lf 14027448523) (lf 14027448523)) (node (lf 13651140117477859147826) (lf 882806691430170636) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 1144052854421438588) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098995421161226388) (lf 8412724220483030745172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884832075838) (lf 114359142055956) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12416393367) (lf 1144037459715145824) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 1135030259721961516) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401054597152) (lf 1022425976996937748) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 7969786161343779700768) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1008908577555300380) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8412634130898297126964) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 118759604641880) (lf 1007727) (lf 1007727)) (node (lf 3318163) (lf 1153024870511509552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 125351036682247) (lf 127557845188696) (lf 1253521)) (node (lf 97318524477583) (lf 927843788423544890) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223439) (lf 8265105227498765598796) (lf 6510223439) (lf 6510223439)) (node (lf 1024117) (lf 6493974567954688507918) (lf 1024117) (lf 1024117))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 4228276247) (lf 963869282075574316) (lf 4228276247) (lf 4228276247)) (node (lf 16577650839) (lf 8486529212276024311894) (lf 16577650839) (lf 16577650839)) (node (lf 141304291885280) (lf 8560036930209727168534) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 102815008776331) (lf 117658348077084) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 837765194242801710) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1022407285701640218) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 7969849211738563002400) (lf 3391803) (lf 3391803))) (node (node (lf 1026919682362613892) (lf 1008919572671741980) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047159881) (lf 1008905279020679220) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 15235334214) (lf 1859755) (lf 1859755)) (node (lf 3359083) (lf 127555160834096) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 13960151120) (lf 1335429)) (node (lf 11342766245) (lf 138546787336220) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 7896134307331279798330) (lf 13893198019) (lf 13893198019)) (node (lf 909415) (lf 5682263784414951669772) (lf 909415) (lf 909415))) (node (node (lf 13624369291) (lf 117658348462166) (lf 13624369291) (lf 13624369291)) (node (lf 97318457376912) (lf 1008919576832639054) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586579) (lf 9371900865823608832078) (lf 6107586579) (lf 6107586579)) (node (lf 7852597337) (lf 6936669407425293664276) (lf 7852597337) (lf 7852597337))) (node (node (lf 1220629) (lf 113258623877198) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 1008918473160097836) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905638552) (lf 9372081021903331885156) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244303) (lf 846777895350665242) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 810743593928343580) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 9371900848231422787630) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209366475784230) (lf 1022408385884373028) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3440973) (lf 855785095276511268) (lf 3440973) (lf 3440973)))) (node (node (node (lf 565253) (lf 3408255) (lf 17181409340) (lf 565253)) (node (lf 3959775267) (lf 113260301500460) (lf 3959775267) (lf 3959775267)) (node (lf 936861435992506508) (lf 8486466146488078221370) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315726417) (lf 87970325725196) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961593089371192508422) (lf 102258474057733) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 837768498751226002) (lf 1144031963700510806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308436063486509076) (lf 9372081009808703979598) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436586065756220) (lf 1153018271562596372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 1144030862041055276) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114521759) (lf 1022407284896333838) (lf 17114521759) (lf 17114521759)) (node (lf 3375389) (lf 118757591285786) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 963869282075574300) (lf 2214830097) (lf 2214830097)) (node (lf 7822338331541218279556) (lf 7822257255745224917044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860201) (lf 1022431476434206768) (lf 860201) (lf 860201)) (node (lf 3424599) (lf 846777896827060272) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204817) (lf 98965106622492) (lf 1153049061109858372) (lf 204817)) (node (lf 90673421238059478307602444) (lf 1008901984646594606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448463) (lf 9372080998813587701818) (lf 14027448463) (lf 14027448463)) (node (lf 2007219) (lf 103363488743436) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 927837189810274350) (lf 2214731789) (lf 2214731789)) (node (lf 134702859493557) (lf 927837185984806956) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 8486529211176512684116) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953151) (lf 17181081620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 1144039658604183652) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 1144039658134208556) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248821457) (lf 15234924564) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 846777895753318432) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 1144016568389681180) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 927840485325258804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1859768) (lf 811051) (lf 811051)) (node (lf 3473761) (lf 1153025970023153712) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646745) (lf 138547391594524) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 1008908581716361274) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 9371909871923351961676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 7305658328797149446158) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 170428463366166) (lf 1135006070465789996) (lf 170428463366166) (lf 170428463366166)) (node (lf 5973401685) (lf 1026943867054456922) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 1153025968278323222) (lf 3260675) (lf 3260675))) (node (node (lf 102265185853578) (lf 126454441230364) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551768223) (lf 9297996778346138517550) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 1022435873004388378) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 1144027563506122780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 8412724202890844700724) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 15235416144) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 882808893406216252) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 15570763880) (lf 1335431)) (node (lf 11879653541) (lf 1135030259721961500) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 9298086856935755857978) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 81373255860236) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 123155906601056) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318457376912) (lf 963886879093735508) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 9371909873022863589454) (lf 14430134467) (lf 14430134467)) (node (lf 25233784920) (lf 828750302298767380) (lf 25233784920) (lf 25233784920))) (node (node (lf 83418980840614172431630340) (lf 1144027563506122757) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 954876376337989676) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547387064394) (lf 1022407284762116108) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195157) (lf 7010609509406131847194) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 954858784151683100) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1008901980485795886) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022435873675477028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440975) (lf 17181212708) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1613957) (lf 3539327) (lf 114361960628286) (lf 1613957)) (node (lf 11745452171) (lf 123155906297900) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027648652) (lf 1026922976333479994) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657385143260282928) (lf 828759097855049740) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 113811198697611) (lf 112159112134700) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661720085) (lf 1026943870946803808) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 8486466160781729382484) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224653501) (lf 140749837598740) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 125353251864666) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 1135024762163740716) (lf 4094074925) (lf 4094074925)) (node (lf 139653010866334) (lf 1022431474152505358) (lf 139653010866334) (lf 139653010866334)) (node (lf 3277089) (lf 828752502127362080) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164750401552) (lf 1035926877187244060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412670172896167501956) (lf 8486340042399976734772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1049465172316979368) (lf 140749300326448) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277145) (lf 972878686393663536) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187975) (lf 116557158711324) (lf 1153040265150922822) (lf 1187975)) (node (lf 26941189316623) (lf 837768497341087796) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 8412643151291691417676) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 7969930265536739541004) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1026916381478387758) (lf 5436088337) (lf 5436088337)) (node (lf 134702859460757) (lf 1008901980485435436) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564384979) (lf 9372081013107238862932) (lf 14564384979) (lf 14564384979)) (node (lf 17114783983) (lf 84672461881366) (lf 17114783983) (lf 17114783983))) (node (node (lf 1269787) (lf 1144052852877934716) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 7822230230848925761582) (lf 516155) (lf 516155)) (node (lf 123709622460577) (lf 1022408384944848918) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424565) (lf 972878685319921696) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 112156226453532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 7896161325630509187124) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 17181728952) (lf 1941731) (lf 1941731)) (node (lf 3391845) (lf 108863462883376) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1006739467) (lf 139647037456412) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1144016570537721914) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556881) (lf 1144026463994593356) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 96766553096206) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570224147) (lf 1144016568994218042) (lf 5570224147) (lf 5570224147)) (node (lf 12416614552) (lf 954865381221548076) (lf 12416614552) (lf 12416614552)) (node (lf 6510288981) (lf 1035953265466703962) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 17181098006) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 98959536521244) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650795946142) (lf 7896125293534955274286) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 1022407286104293408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 114359947362336) (lf 3440961) (lf 3440961))) (node (node (lf 783718705347707014) (lf 1026937269984591900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 9371972909123995729972) (lf 14564335817) (lf 14564335817)) (node (lf 892973) (lf 140752723771472) (lf 892973) (lf 892973)) (node (lf 3482023) (lf 140750106329148) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 107764756545596) (lf 1597579)) (node (lf 15637815465) (lf 1144039658134208540) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 8265096210403906191418) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 5903651734897633214476) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 126454441500774) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1035944473131794516) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 1144027563506221134) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007707) (lf 87970862596116) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 1008922873824018516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 1026933971449659436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101255887) (lf 1022425976460066828) (lf 15101255887) (lf 15101255887)) (node (lf 3211543) (lf 104463939911706) (lf 3211543) (lf 3211543))) (node (node (lf 105014032031887) (lf 1026916379263352860) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926090784102505085681668) (lf 8486511175887282241582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 124806919143462) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 12349390886) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 10603429895) (lf 1153040264614051902) (lf 319495)) (node (lf 26941055131661) (lf 139648580960300) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 8412724206189379584058) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 8560081960708442816524) (lf 958515) (lf 958515))) (node (node (lf 7600842263877932630150) (lf 125353251864620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950764670996) (lf 1035953269224816740) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098997070630109380) (lf 1026937269984641108) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606910140) (lf 1153024868632461332) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893717) (lf 1135030259721961477) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 126450683035692) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 1022401787740766228) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 8560036935707285307424) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 927843783054671900) (lf 123156108132496) (lf 123156108132496)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 104465953480766) (lf 893027) (lf 893027)) (node (lf 3440987) (lf 7010609521500759752752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 123154228576284) (lf 1153040265822011472) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 1008905283181477940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 127552744914956) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 954862085975212084) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 837768490630152236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1144031961552732246) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304359002337) (lf 87970996813846) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 50031738707979) (lf 102265185058844) (lf 50031738707979) (lf 50031738707979)) (node (lf 1040447) (lf 7527109347266800336942) (lf 1040447) (lf 1040447)) (node (lf 827491) (lf 1022435872735952918) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 7010609512704666730528) (lf 3408183) (lf 3408183))) (node (node (lf 810740302977712260) (lf 1144026463994478620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286981) (lf 9371900851529957670964) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 972881979761164350) (lf 1958115) (lf 1958115)) (node (lf 3359079) (lf 8560226095687728234544) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9597722763) (lf 98966650789940) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 112160789971020) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8486529206778466173004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549813) (lf 1153025967741452302) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 112159112249420) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1026922976333217836) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1144052852273938522) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 6936696432321592819738) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025421) (lf 116553870049308) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094042145) (lf 8265069182209072152622) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229124) (lf 1022421579755667488) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 8560262115688654241824) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 1008923970718318620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 7822338323837052616762) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 15571116136) (lf 8389501005) (lf 8389501005)) (node (lf 3391859) (lf 12752191550) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 13289062470) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 123151745499164) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 8486421110491804434490) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 140753059471464) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 113260301967438) (lf 11476787339) (lf 11476787339)) (node (lf 401453) (lf 954876381304094798) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 8265096221399022469198) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 7969669061156398088212) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 954876379626373198) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 954875276826345516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622493337) (lf 9372081019704308629600) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260685) (lf 8560036932408750424090) (lf 3260685) (lf 3260685))) (node (node (lf 10478020865789331144716) (lf 126450682658844) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175925887369248) (lf 8265096203806836424750) (lf 175925887369248) (lf 175925887369248)) (node (lf 57731273252903) (lf 15235022880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 3539325) (lf 118759872987196) (lf 106501)) (node (lf 3154468899) (lf 98966650126380) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 963872580879171642) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 828750301761896460) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159850864772) (lf 95666437472300) (lf 112159850864772) (lf 112159850864772)) (node (lf 12148170899) (lf 1026938373388664918) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 8486529207877977800782) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072701) (lf 90169885884436) (lf 2072701) (lf 2072701))) (node (node (lf 118208171548823) (lf 117656670388310) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 1008922871206674476) (lf 4094124077) (lf 4094124077)) (node (lf 17114603679) (lf 1022398488803180558) (lf 17114603679) (lf 17114603679)) (node (lf 3195163) (lf 114359544709146) (lf 3195163) (lf 3195163))) (node (node (lf 7010483411371519295630) (lf 918833285130780700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 9372080992216517935150) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 101166881726512) (lf 7047274537) (lf 7047274537)) (node (lf 3473749) (lf 8560226090190170095654) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 1153040265016705092) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 954858789118050350) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 9371972912422530613306) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 12349177868) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 2214731791) (lf 2214731791)) (node (lf 99517816152213) (lf 810743593928343596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070629994644) (lf 8486511196778003169364) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 210015244730430) (lf 1153035863748902932) (lf 210015244730430) (lf 210015244730430))) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 68723570745373) (lf 1144037459110920236) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272273) (lf 1022431474555158548) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 96767761055776) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 1026922976333217820) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9371864822732938641460) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 124809066774616) (lf 909387) (lf 909387)) (node (lf 3375457) (lf 7674701315354766327856) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384593) (lf 125353386082332) (lf 17181638744) (lf 1384593)) (node (lf 131403519221927) (lf 954865386187817018) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 8412679180088710447180) (lf 5436465169) (lf 5436465169)) (node (lf 958565) (lf 7674566188674247294990) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 954865384510095418) (lf 11879587985) (lf 11879587985)) (node (lf 4228177943) (lf 98962086723628) (lf 4228177943) (lf 4228177943)) (node (lf 9076770979996205891734) (lf 9298185951520720978006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059040) (lf 1153018271696814102) (lf 17249059040) (lf 17249059040))) (node (node (lf 837756402512576650) (lf 10603937820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911243935) (lf 8264979110216524578862) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892579) (lf 1022413882771505178) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 104464342564896) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 1026933971449659420) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1026919677798596660) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395)) (node (lf 3391851) (lf 17181311024) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 140751448506448) (lf 1597573)) (node (lf 11879653543) (lf 139646433181724) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 927843783860142138) (lf 13893197963) (lf 13893197963)) (node (lf 1040495) (lf 5903624713299868942348) (lf 1040495) (lf 1040495))) (node (node (lf 7453250302387237781643) (lf 117658348478550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879694504) (lf 1026933975342153806) (lf 11879694504) (lf 11879694504)) (node (lf 14430150867) (lf 8265105228598277226574) (lf 14430150867) (lf 14430150867)) (node (lf 206715971502168) (lf 84672327663636) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 46732801187861) (lf 1008919575154917454) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 1026932871938015276) (lf 103916399648939) (lf 103916399648939)) (node (lf 977398781112287384) (lf 1022395190134030348) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260687) (lf 855785094605422618) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 837765192095219740) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8265105211006091182126) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 124806919127076) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 140749837729828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 3441023) (lf 1153049060572987452) (lf 1155205)) (node (lf 3959775243) (lf 116558836432940) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 9298122885732774887482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047094321) (lf 8560009903114404757516) (lf 7047094321) (lf 7047094321))) (node (node (lf 96216999387275) (lf 102263507337260) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 123155906297946) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 963886874530332756) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065690684) (lf 846777894948012052) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191877664902) (lf 1135024762768031830) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33539064504349) (lf 117653784674348) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114456223) (lf 1022413881966198798) (lf 17114456223) (lf 17114456223)) (node (lf 3178785) (lf 127553684439066) (lf 3178785) (lf 3178785))) (node (node (lf 6509830173) (lf 98962086723612) (lf 6509830173) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 7896044232040197341236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 1022435874480783408) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490135) (lf 855785096081817648) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598033) (lf 102263507337244) (lf 114362497499206) (lf 598033)) (node (lf 1433647) (lf 1026916383156109358) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 7822347340931912024140) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 104463000387596) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 954858787440328750) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 954858784151683116) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540279456911474758) (lf 9298185950421209350228) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 17249067247) (lf 1153049057888632852) (lf 17249067247) (lf 17249067247))) (node (node (lf 12416458905) (lf 1144039658738401380) (lf 12416458905) (lf 12416458905)) (node (lf 16912982202) (lf 1144040757645852716) (lf 16912982202) (lf 16912982202)) (node (lf 15101206689) (lf 1022401787874983958) (lf 15101206689) (lf 15101206689)) (node (lf 3457327) (lf 855785095008075808) (lf 3457327) (lf 3457327))) (node (node (lf 8338730055520019054755) (lf 927853678659469340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 8265069185507607035956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1507451) (lf 614443) (lf 614443)) (node (lf 3490145) (lf 107763951239216) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646761) (lf 138547525812252) (lf 1646761) (lf 1646761)) (node (lf 131403384938639) (lf 1026922980225876026) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573325) (lf 1008918473160212556) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 8560036925811680657422) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 1396149972701069334) (lf 1144013269854748716) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 48934106603545) (lf 1035951066443415642) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 1153030366324899862) (lf 3416479) (lf 3416479))) (node (node (lf 102264984453258) (lf 138549069316124) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015844126878) (lf 9371783754641110941742) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139018789) (lf 10335576090) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 108862389141536) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196643) (lf 963886874261880860) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 9298167918430513791028) (lf 14027399365) (lf 14027399365)) (node (lf 893029) (lf 13959651408) (lf 893029) (lf 893029)) (node (lf 3408241) (lf 936852088934760508) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 2097336) (lf 1597575)) (node (lf 12416524453) (lf 1144037459110920220) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 9371873833230728282170) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 8559955859918876213260) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 123155906617440) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879645328) (lf 116558836482132) (lf 11879645328) (lf 11879645328)) (node (lf 14430134419) (lf 1008919572671840334) (lf 14430134419) (lf 14430134419)) (node (lf 206715971502168) (lf 6936696429023057936404) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 117110136283283) (lf 1144027563506122759) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 963883575726948396) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558312547387064346) (lf 1022408384273760268) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3277077) (lf 7969840201240773361690) (lf 3277077) (lf 3277077))) (node (node (lf 87421577519247) (lf 963865983540641820) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1026916379263713326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 15235055652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457359) (lf 828759099599880230) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 10604306437) (lf 8560226103384309628990) (lf 1105927)) (node (lf 12550758563) (lf 125354929586220) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1035930175722438714) (lf 1695823) (lf 1695823)) (node (lf 1657385142991847472) (lf 6936768482219049484300) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 113811198828687) (lf 116557158711340) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716799950764785700) (lf 1035951070201561184) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311307415701) (lf 9298122900026426048596) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606975724) (lf 7969840197942238478356) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797335) (lf 138547391594586) (lf 2214797335) (lf 2214797335)) (node (lf 4094074909) (lf 1144031961552699436) (lf 4094074909) (lf 4094074909)) (node (lf 139653010800798) (lf 1022435872199081998) (lf 139653010800798) (lf 139653010800798)) (node (lf 3326241) (lf 90170691190816) (lf 3326241) (lf 3326241))) (node (node (lf 88521290481808) (lf 1135006070465789980) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 140749300523056) (lf 128108541313192) (lf 128108541313192)) (node (lf 3293529) (lf 12349472816) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 17181491270) (lf 1253511)) (node (lf 34637904994319) (lf 918833290633904180) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 9371873843126332932172) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 1026916379263352876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384967) (lf 1008923970718351446) (lf 14564384967) (lf 14564384967)) (node (lf 17114783935) (lf 6493974572352735019030) (lf 17114783935) (lf 17114783935))) (node (node (lf 32437539397651) (lf 10603560988) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341807) (lf 7896017207143898185774) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 1022413882503069718) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473717) (lf 12349341728) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 954862083089530932) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 17181376635) (lf 2056429) (lf 2056429)) (node (lf 3424613) (lf 1153030368069730352) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1812045835) (lf 10603560965) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 927853684028194892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008921229322191048) (lf 8412724216084984234060) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852433461) (lf 1153018271159943182) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422773267) (lf 927853682350473292) (lf 3422773267) (lf 3422773267)) (node (lf 101716906541208) (lf 963872580610506796) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385241) (lf 1135032458745249882) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 1153049058022850582) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477275) (lf 102258474057756) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358193) (lf 8265060175009817395246) (lf 4228358193) (lf 4228358193)) (node (lf 130307766132933) (lf 1022408385615937568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473729) (lf 8560226086891635212320) (lf 3473729) (lf 3473729))) (node (node (lf 8486285992611741450374) (lf 1035944469373550620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9371981916323250487348) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 15235481688) (lf 8389501029) (lf 8389501029)) (node (lf 3506545) (lf 882809992917844030) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 7969885255928744820796) (lf 1335443)) (node (lf 15637881001) (lf 1135033558256893980) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 8412670162993851039802) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 6936669403027247153164) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 138549069389948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3557187619) (lf 1135023664934125652) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369429) (lf 8412724217184495861838) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 8560009907512451268628) (lf 1007675) (lf 1007675))) (node (node (lf 954862087049461892) (lf 1026937272199315540) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 1135020364117164076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603735) (lf 1022431474018287628) (lf 17114603735) (lf 17114603735)) (node (lf 3227927) (lf 107762474844186) (lf 3227927) (lf 3227927))) (node (node (lf 10671579279) (lf 1035923578652311580) (lf 10671579279) (lf 10671579279)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 1022425978204897318) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 1044936279760633894) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 10604306460) (lf 127556100358206) (lf 581639)) (node (lf 24741897609229) (lf 810743601041932334) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758551566) (lf 8486511182484352008250) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 1153018271025725452) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581174406) (lf 125353386082348) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447603) (lf 1135032461027147876) (lf 103916265447603) (lf 103916265447603)) (node (lf 972894631594852500) (lf 1035944469373599828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1139548161054703804) (lf 104463537258516) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972959257) (lf 1135030260326170720) (lf 5972959257) (lf 5972959257)) (node (lf 8389107741) (lf 138546787336236) (lf 8389107741) (lf 8389107741)) (node (lf 193520556769360) (lf 1022405086275698708) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 828759099197227040) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821472912) (lf 954865381221548060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 124807321944126) (lf 893003) (lf 893003)) (node (lf 3473755) (lf 7969840213335401267248) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 123154362794012) (lf 127557308317776) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 1026919681690992692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 8412670172889455689804) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 17181016076) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 98964972716084) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 918833285130780716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 8486511197877514797142) (lf 14430134471) (lf 14430134471)) (node (lf 141304291885280) (lf 8560009908611962896406) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10404224881745549475850) (lf 112160789856284) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341871) (lf 7600896323561772761134) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 15234940950) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 7969840204539308245024) (lf 3424567) (lf 3424567))) (node (node (lf 1026913085091496068) (lf 954876376337989660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028805) (lf 963869282344288308) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 15235268670) (lf 1958091) (lf 1958091)) (node (lf 3408231) (lf 1153035865627951152) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10403029131) (lf 102265185673274) (lf 10403029131) (lf 10403029131)) (node (lf 3288719405) (lf 1008918477321011276) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322158224) (lf 9371972922318135263308) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443547861) (lf 114358739402766) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 1008918475643289676) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1035930175722176556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 8486529217773582450784) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 117653515894812) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926021685296) (lf 9298086850338686091310) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229092) (lf 1022424878290599968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 1153040262600785952) (lf 3227973) (lf 3227973))) (node (node (lf 1384489) (lf 1026938369496236060) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 7896125300132025040954) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 2097251) (lf 8389500973) (lf 8389500973)) (node (lf 3424627) (lf 1044939579503476798) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p33976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de13082690641027e02991ab013d46d67c7856f20091f8685687708f731ee441587c70a7d1f663f0880f0f291c263fa87d8815b00e440b8709015946ce01c80aca36318542c446fd900e1bf402947378f3e06d43b78736a35f1ec438dc8170e3546b63f187be8ffb207c3fe8644a33b06d48ce871e91a3095426688d08e2b206438a51aba3361bea8d4c0ef0249436e0a381288e07436c38151a785d620bc3afc80f0ebd469619b8aed86762bb28d1c6750fff203c3ff86448ea7207c3a951a18e5e467e40b8708a33b201c399519b90321c0a8ccc03b0e3a049237fc0530dfe1ed23d9c7b3100e1e728cbc6a5069d4656020827a8e73201c39c494f929a253c0385193a0e60dfa0b6c15300e105ae0b6801902d5131e83b866f0b7e1aa225fc4bf0c96131a8c8c393071612f28c7c06d08fd46362ff833d0d5d462e15582a9224544d6351862922691db63b6877b0f85462635186850c421b6a363c69f06c21b1a8acc543215342a43dc50eb8d4243aa885c0e7037d1f968ac86da8f5b203c3d645d18ba218c488587e48fcf183c3f351878ef61db28c2c7610fc71fd43f150ed8d3e0d84876518384fe0972414c829220946063e48540a2ff42b440d517d8d3e0d54876517b8a761ba28bcc0eb090245de0378296a2eb1f1c2a15173831a06ea8b8c5f5220545be40f87c88f27206c41587928b1b157c2c6516d8c2a1b0a8b5c0dd017545361de85888f9f1f3c8a651698b3e18ca8b3c5b322cb086c17d5163880e10aa8b0c4890a29429635286bb0d7a19348524725902e1c928afc73522bb1bfc029515b843216da268c48909a11bde37b8744a2a7183c8a947bb8f761b0a8acc65306311fa63f485d08ddf1bbc40e50ef88c218d23ddc69d105220b437b86ef10361eec87785bf0d5d441e34e83ff0bfa441a8abc2330bd545561d5842aa2a71f3c36151518c9a197c260514f90561ee28a6c69d0a32452e2e386c2a29301a403681b8a28f1f242a1509f8d4a427a8a2c81d103e1dca3e7c699105220b437b86ef10361eec8a246f38de61f3a8a2c5190a2e16fc31d86a8a287040409851418c1e1b0a286c67b09811426284806d0a190a4e248849300490a3e1498067051d44fe3dc86f70fda18d289ec1ef04f51b1630e869b06ca1b12206c40f081a009289dc69b0d5243dc89cc69b0c2a1b1289bc5670c460f1c344859aa26b0da436d5133842608342bf41f78ace15ac0fb47e78fce1b0a898c6f70fca17423e0c6f30f8144be2fe912d8d36449c354912b903644a637b88292139449e200861b0d3618ec361847d0a29449640f87baa21317c430791090d85448e205840900494486361847d88fa1eea88fc02102d14476330911b811a0e540848024a2330a1c3195117a1ea20ba88ac5690ad600923c7c7f50f1d444e30386bca22317d423083fd012e1072887c81d103e1fba886d0710fd9442e41587eca2130ffc34d9107905a1bbc3dd88290dee206c354863b0a29441634d86c4a2070a1c31a51018aca19e4301857ea1ff206c87ec6f710521b0a87dc0b704660d9c13b50f9846609da87bd0e5105143d640787e0a1e7088c140825885eb0bd42e8458d877a1632878c5d10f7e1fd43f450ef8d3a145431d86aca1db0a8417f50e98bba174c87446c38d361b0a875c67b0d6d43a633c857e8f13145420e87b910561e22873c7b921cb20ac40d474f8fea1d3a871c1f50c4a07e237fc7eb0dfd0b861c583ca85af0b5c32682e0a1c3039c0e050df808a083c13181f4a1bb1c5486dc8190e6103fe07f80fd0cc143661518318a1af135426c86608b230424257849889c716441f684e28b27159c2c985eaa1ab07140ef50d3808e0e4420383c888a311441c883c8a1a3188c867c4070bd5138e02284e2a19b03ec08d50cb81f6052c08d44e383f2008c1e644df89c6137c33050c9829e06da863c3e9088e11fa862cf850c5e3de2861c6d31e9543062b386a30d0a198285fc0e1036d028601780a0a173011485c50bb841a42ea85ec14f037d42ee02281c503f142e60fc800d00e11e0e40b8782a16f11cc03846b18dee206c35846f183a60d0437850b58d42180c33c86b88f1b1e34358881b0dee1d8c3fd82ff0b9a19123c6c5bd0b82191417f87ff101e1d9a378c39b0ce6025c2ae85750fae1bc4125c7490f1a092c2e7841ea167019428550b1890a13ac26750af835e1502856c82b0ec542ae84c853ea15320ac3e3447d8dde20b223bc47700d211f2853c45f0a8541b613f906c84971804125508b8aba19d42fd908aa14b176c18c50a385460b7a850c4eb0a7d15f62b2857ca13f0c6c18e864d0bb61afa84ec69b0c361b0a752c10f1d49426e41a83830deb1bd43bc5099a0e21f1a84bc3a3004942562b283ab0b09424e33885ff06861aaa848c69b0d8d421e180863d210d423e4168765903e1d92125c0970495423614e82fea117074c2ba508988be14fa843c3030b821aaa842c3f30b6d420e34d87b90f761bdc377881b105a1aa42dd86c2a10313d434947e78ba220b417ac81f0fcd0bce17a806b05e541fe1508304a0fb0aa40fc507b89e241e63358692a0ef1a742438514a0eb09fc30e835f06fe1b14839c77120e320ac414506f8cf61afa836c1af06760e0a0dec6f3106506ee0dd8065037941ae1fe83bd087916ce032806b052d16c62d8806f0b65) (ReplayFast.packedGroup 6 0x1a141f583f90b29494e3ff87bd0a29494631086850b361654927c2130b71493624784bc815f08d405782769ee70ebc25e4e6b9ef23dcc21d8e6aa497084c0fa5249a24a1452923c3450d551dbe3b78052a48b180c33c86b6a487199c2b85241a29a1a3c3d5c7ab101148fe3e2859d0d1d0ea630283a90af948f6119827aa41f180c907523b8736458291cc085017148de377880aa46b054c28952338cce16843485231843e16da917c4c7230148b634987c50f7948ae33284f52453131c4058692a44f09dc13c823103f1489624484ed20ee488e26787ad0f7948860a5811aa43f08cc18c521da4321462060c0850181486e07f811aa2c345848355219a1ce1aaa90bc5ff0d5548561cd904aa4270eac25e44c7a24a1bbc26352118e361bb2907c6790af948361d5848f09fe19fc25e520b88de482620391558c0a4552903c085017548168548540a40717f435452018c0a19fc1d5857c9033117c40c51ff8c0643aa8fec66523f717f48db91f9a1ce1aa28fbc7970f7d47d630386b8a3e7181c35b51f189ea14fa8f7c0e9037147b68928516a3d7135c28851e58de614fa8dbc48923630ffc28a51a988be41828c6c4010a294586252913d8f4a1ef2879c66909ea1a3a872c3ff0a314236278868ea10f08742db47958f2a1eb426740bf81ba02fa83fc38b079941d6276868ea0d70ffc83b409f804e027a3f3c69b0fcd1e2634e87889c3f01048f244c78d32131a415c699210d207e34d90748fcb1a8c3f248198c2e41aa40bc6a5236d203e0c08e1e901b1a7c8464807807646a2402c55f2361200e34d90e490031a748b047f58d3246323f9c61321e51fae118913c8b2313542c847dd81c60a5a181c69f060515c62ae8570822300a408845898abe16220eac02b03a9075e01581d6873b00b41ce439f805a0e7a04ec0270139026601380988137009c04d41258076049208ac029022902ae01c80aa83db00f40f641138052044a3eac69f20fd0f0601f83c0877f00fc1df458b8abe162a3a3c81f0e8d1e2e40f878a8f47207c3d147d1903e1f5237dc82b0df51eae41587dc8eff20ac3d5475b90561d6a003c7eb000d1d063f587408e0f1fac383470f8fd61c3a3bdc8070efd1c7e403871e8eb31dec3ac474d8ef61d323d7c7d10f5d1ea63e887a88f231f443c847e98fea1fa23ebc7f50fe51f16407880c8eab203c3aa47a5901e1e923c0c80f0fad1dbe3b787808f3f1dbc3cf47878ede1e1a3a1c7c50e851cee3e2873a8dd72064375477d90321df2393c8190e4d1cf640b873c8c8b201432247fb90061912380c8010c891bee3fd864480a71c0402946f98df6014a376c6f900a5001e37680068dd71bac00342ff8d3e0bfa183c69f060d0c0634f8300860b1a7c18246a98d321aa2357c6990d5d146634e85188a2b1a7428a45178d3a145a28dc69d0a3515ce2ae85728aeb15742ba46f18c021bc286dc04321b545ae020916aa1c7011487151e981c60282837c6a120dd44ce2b2913285c3011c17050fb8c5643ea8a1c0432285444e3509112a1b31a9486c4451808e114286ac20d21a9432e01890ca89c7084c27150cd806243328f3c07f014107d602281f483f301140fc41fd808a07f21e6c04707990f4602383d08797011c1e543c9808e0f221e7c047079d1b6e35186da83f701140fd41df8066077a83ec04520f90c8635283208d771a8435d40a5805e02920e7c56b039d0e5e2b48396823f00c408f411d8062047208dc031023502f602080bc81830104060459b8ace166a095c043025504b6021812c8263010c098412f808604ba05fc041017d02e602080b88177010405d40a3805e028a053c02f014d04a60218128824300c4090457f8aca15fa2c1c5650b0516662b385988b2f159c2cb45958ace16520eec03303b9079601981e483c300cc0f041e38066078a1d7c035075d0eb601a83ac876700d41d943b1806a0ec21dac03507690c66352831886371a9418d431d8d4a0c7218fc6a5063d424e34c90928b0315942c045858aca161235fc6a10d7d1af635086bc8d731a8435c46b78d421ada8edc69923b507de02281f6a3cb02e40438ed1811217aa56cc283050e2b6270dce1b1d0a05e476846c98cc2042c36451e38bca08e411b91e18cc21e6624a849700491b262f285e3011e44520dec69b0c3610fc36481bd0f31477e020804504e947762fd81d3048d476e34e869b19f939f61fe845f087d095673e82551f45476675a81731e25393e7278ebf02fe3d9a8ebc151038147560b9817f1c410bc60a982f09e3f06342ad4e538736394a760c011002605a2729cec11e3e05e472951d3957206bc4b746b18d321ac28e8d16d239f41c43e9516f8abe18648e7481da2de20728e7c1eb0b1520a630e87638d3220a237bc6f70ec5473633685f70d571a6435551cb8eae1d2e3fa874aa393100483b4d6382f2358a77ccef91d2605e47125073a0e60e02392c72502bd471e114917c8d5b1a64356508d845242328e2cea102f238c28e1cea11c6205e478250e58912145a414c6ab21ca20a23cbc7f50f2d38a670f8e2902f23bf270fc17302fe387a358c6b10ec5470641386f506fd46f60e991bc855b0ab433051bf844a0c9c8be51bd8cea15742fd827f04460cd42b982470fae203c3a451bb85360ba23bcc7790c8a1dec40251b9840236928d5d1ab00a5)) (q (ReplayFast.packedGroup 6 0x180c4b9899d050e16a43195407a80e10044c9852512b1501ea1386dd13461afca038323282617d44b9542792e650961479423850e3f9aa10d37105364ab2a0fc21903c9507614d86faa837148c4c954138c1e0d649be5409a8265022a0cd18d282f1f0441286aea82b439c28b5413a826180c333899ca827198c335898d0d7e0c8c1a4898f12e60a1ca08c355237e1fde3f0837e8f231e443fb540f850e0dfaa06c60f0be611a4318540b844a0bfaa04c6651341501e1128972a80b167490050eb8dba43aa9f0c60f0b524f8488252778cbe4f5493b831ea80711bc8b15401a7ce20c29ffc3ab0c0a161416984c4a7fb0b4c25f53fb8546428c16c814b02391f463e887eea7f34dac41753f78be24b329fac5a90ae64fce9f68690a7e3123c28853ef8b5215c29f6c7d110154fae0a891eea7d30ccc35753e78fae18ca9f2d10d0d854f8e1d584c4a5bb1a9496e53e1a21a18c29efc66f0d514f4e07f93d2a64b0f341e490d3264904160968103820a040c33053dd80fa036405053db846207cc9ecc62504e54f5e0778114886b174c2ef842e885b10d42ec842c8e6f035439b846ca7ab0aa411b831ea7a7052408e53d18b0e07b2867c3b1075a181486753cf819a009c01d80ef0df21c549e453cd8bb617a421853cb803e006c0b753c982fe044a9e3c0f102e6044a3c3c6810b091c8e3c38722a77f4efc2db53c581d612029e1c0e508fd4f0603793bf80d614429dec42109014c1e0359306a777053c0e053b98c8e194426053b782a24ebc9dac06903814ece2e985df08614ec627a84f116454ebe0a88510a75b42b43b88380a7570fe42db53a982a60be29d3c06f00ce11fa056c0790159436e08090daa74b03848eb53a387b61bf29d0c06f05294e7e2f8939d8ce20ce4355539b8fae1dda210c421084e17aa25ac4af096a19829ccc1070cc14e5e0778112858f0b1c08d5395841a07d29c9c4b702394e4607d811ca71f03c40bc8112a71b01fc051538b811605a29c4c0752366026c9c3d19b0e154e1623f872980ca14420b0c0f302c2049438f8728a70715e425a83b0a70301f406c80baa6ff41c4882537d8d3e4dec3f4883122094dee3209379a20a4dde84782fea6eb10349925373842e077a9b8c29b056d4dbe09b935b01e61c3438f8124a6db12943d1880aa6d71f14348536989121214660536795f60cf4620536589e2133a9b1c5bb22094d8637d88088e8f1d1c1bf535f8192031c7a1535d82960b2c17d535b80f246ca9acc0d5019639929abc06501414d561f08df0a6a7052c16f53519bc636842c38df8a69f01b403782f8a687019c9a1534d80ce019417d534b8912121466153499e8e3f8429e8fdaa68f19a43358bdca4bf19c492f5345a272445c402534380ca0be29a0c06d05f141fe1f3907ea67f1f14417533d864a0cd419b8976a67700740505339a132150a99bc2a325030c7c940831aa66b0d1c999c5ff0d5d4cc60a68120a65f43dc357532d85560c7a995c4eb021e1214254532981c2029a993c7150e394c9631185eaa64701fc0b45321810a05a298fc0d9014d4c7633e834905461ae498dc5db063d1d1e3a38772a63319dc98bc29b262b043c15c531386d208cc89a865306414c4633286aca61f0d1c986c66f242d4c2e18d831d0ca6178436d52df8bf24b7a984c7070e2d4c1e0328294a60b08cc190441f87fe107a396d14f0e594c0e0848499003a05a23f2c3690fc94c063e58540a5ff478c18c52fd820204aa1e3c62b078d4bee14d82eaa5f320cc8484f05837605ac78252f78d06198297ac06502394bce31183c78d120f1c2ca52f187f216e2977c1d30cea15ca976c29b0ffd4bae30e9104a5d319bc35652e78cfa1ae2972c5c10d554b8e0e982b6a5c3121c28b52df873615d296ec2a323c6436296cc3110cc13da696c8f68a5b70cfc7b152d9861a3c1296bc6a925ab43dc84852d3a3c60c7a968c605259f1a042be52cd8cca1aa2923c671248d4b2e27684a4a59317fc1a38246a58f0504094518583d609628b7c1eb22de461417452c58abe1ffa961c2a306354b062ce8596a57f0d1495ec6710d594aee3e28692a57304c48a1810306354ade37d881aa56b01bc0358512a567199490152b1a1ce46da957c2a1060104be0a3812ea55b1d6432252ab880e14ca954c59d0afd1f9631482330fc94a9e03481bea54b09fc1bf52a3891e1302950d0e70a314a7e0a782f8a53b0e8425e529b867e1aba94cc06509014a5e15182daa52b0c340b5529380ca144a948d20321ce41aa947c5bf0d514a361a486bea5170c9c1128302a51318ac2f552878f8a1d9a942c4eb212242642a0528385461982940c23306e949fe35386e8a4fb20b437786a8a4f717dc33686a8a4f308dc93bc239052549d604080a0a297121c8a55273871e0eb2841c665210549c62ff833d0d55420e84185150b7e171c87fd0ff0d51452e33784c721061454416914aa4df13c42a0526da0e2452c28a526b8b3a0edc2ca52698f82145a933d009099a3baa932c5950b32174c312925da26649740fa526389d21a3a930d0f70d5507260e481dca4bf043c1a284ab0d561ea4412525d838a15fa92dc38b07914966355917f0601495e1cd84a508361e3c3d3523f8d52206c8a7851488e711cc92b52258cca48942769077076e1ef491f8594a4af06dc2ad52558c42) (q (ReplayFast.packedGroup 6 0x5272a81c173036954061798faca9ff00640505475a8ea06d2a7ec0e1014153ee1c583e7075953e61f8850aa9ef01dc04d519d826e467409254f5843e01c28d9c075018a46caa79c3eb0791228e45288a300e14e8e01f93a2a9e3002c0098070a9df00240088070a9db03fc08e50db8336436aa75c06500d214442478512a9d3188c2cb53c782764f1aa73c2cb2195020e04080830bd551be106946ea99710ec8d952398052532a0cec19d24714e4e07d9392a9cb19ec35d54e3805e0384038477d81d60a5a1dfc3f50aa612021cec3d507120efc1ce877d0f092036192835710194dfe1ac937ea9c30d748c99104a9bf0e3c1d9426184c209ac2f552fd83364bf28c7c4cd02490936032918e848b09142e0824ca9bb008c0f050b380d242ca953c151254e4eba0ebc2010386075aa6dc21f042e15faa6cc457240d437603280690a1d044e0da90dd0225535e1f3845724b5383603c80aa901f203c70681771c25346e68d818302ee344aa6ac4cd1ac1534e0429114a6df031c9b75485a9825212a68c04100aa09ec14a54cf86aa29d2a66c0c71a6933362d28ccca3730fd49e24d998fae1efa5f9c5650ace16945f94d8d9b1a46e46cc54cba2ba1c5c0894d6b81b201f405c4d1b9ad605d468d54c980da4ed2a63c19304f5531607081c0a987159c2b2821f268216d29a9c2f326a60be26c6c209040a363268fc0cd01aa347a4edc9db0b422762a60c01100aa028aa45d4bb1ae50b3e167948aa97f086c17c4db380fa02f26d2d4270c65366e6cd8db3040636926cdc20b040a366aa4cc3eb293152e603694b8a97b37b43178db0a7c317bc9f054bb8aca159ca594d49826e04ec6ae94791a9152e603782faa96f052409051af824a46bc27e54b581f6047aa59c5a50b522862381c1750e0551e60a094788e07033403b80990e0606d2a45c5650ad6522a67fc5a50b5233faa58c019014535fe2b78d7ea95f04dc09254ad807e00ec6ad54ab8aca159c65a85a1196552a6327865b0ace15a427384470795529e2b285670b6152961fc85b52947087c6e654a18da61b9aa4fcded0a7a37daa4ec44d2701526e2448516a933159c2b484d70799212e425884d00e12126423884900e1525e1f783aea90f00c4a435495835e361a9c2c52f0a5a0fd49c2549382960482a48c3ef01ca10942404dc19a4605fc6a64d8f9b1e15bc6e0548f9b0e348c0bf81751a9a51946b8548d83f209caa45c21703c1522609d8205279d521e07d948580fe4452a41c067038152062008518a8ff03ac23f547d8cf21afa3f0c7e107051bfe37f84fca8f7174c2ed8276a8f303e408d547787160ec2a3ac7310e2a0442a39c21103f151c607c8141025951be0e281dca8db19ec8f9536589124d92a35c2a9046e0c62925c59b24961652a34c585043215f25b8c46908ca2dc2a33c60507461612a32c14d21994fbe33393eea8c7039c8eb54618912146aa2fc35d21224aec417545d86320c8c35650fda1fa20220f2c21703c9516e0d08536a8b3159c34492f6a45f13d491752e786924b9a97bc48f25ed515e4048692a8ab146ca29c7c110664272930d2610d8551160e99420a8371224a25514d89e21a4a701c55f22991e063c0899892e7439c28d47819c06268c3c094451036453c4b9865f0906380c4d188471092100428d907702aa265493c941b06415116a22857527ee2682a25c6a921ce4632a22c99b1c06268ca25899709e21e044b9848308ca5112a28c7d7223151163dc918ca47f42a48f84973a8122664a258997091251144d085f112e648faa1ed271221e4462a0dc36b12b125cea2289a12836191c329943d12e5513e278944d8d5248dc347541b9c06268c4cc84011326189ca2289a12896265c2f884892812506c4cd84f10d5220843d687c526ca1a3c1db859d0b4a16544cf541b8802506aa22c5751336512c4cb8e03134613c44b989590a5e264c23294450a7d512e70189a3289314b44ac5447a84e18c2a22c5f508ca18443e687d722054906308855f0b4a490287fc8230fae18c2701ce03133615d44d085f10c1e15d44d0940921fd510e2d4868e9c07183c361882d0dde4fdc4d088350dea20bc3e288310fae14ec36094090dce380c1918973050e17d41c386350a7a1a4a701c60f216a26742d48e02a1a3159c8685441a30e20d488250958cfe4252a1fc59f0c1a4462a1ed409287a268c96ac35d25aa49c2a1ec33d0bfe5024860899f0d5650ee41094398f8a50de2d28690a86b15d44d054338fda50c68389140a85f4fb4347542d8d1e1eac2c44781932614bc4ac4575a8121e0433c899d0aea1b744d1860f0b521a4440887d71c0744644b945758f0219e44ce867b132a380c8898991073617e42ae867d131a50244cc869d090e50b42ba941d0fa550b60e989729c071e0435983230cf219f44c6867b132a26744b981d30bf6502414d855d056e1d5c3a887590e1220542ba8693093a380c37d542ba20a172417f449f8eaa1f143ff82b9093e1a4a3c0c781133150a634894278f8a1fc2a03c287048d1e06a1386dd13460d74a138973050e1b744d19407131e1e043079105106a1bd435f832306fd44662fa91188f03183ca0485db0bda180c35a8973133a0a1c2d486330fe21fb43c090710ae644140e9835321b22632a03d4270dba268c3078359220a20c43eb94070bda) (ReplayFast.packedGroup 6 0x57be1438fb6abd30d6c5c94b4f94422d3c5fb810f050e3aaaaeec28315b544ce899947ca2d70a5c07593b2a2671b74af182330692180c33c856506a61a9424d95eb2b72573caf48653064244cc8b5862b0c4a43a413893dd010a481c0b480df004257728b5c5eb04e609ec046838d219e45aa899c58f226557b6139916b04f5163ea37858f0afd57a61a483530dba578c24d95e8a1d319e430195cf210e556487455e98cf2180c11995eb2b9e1b742a4854d2bd157ae154957d064157a611986030cf2159435295b9006a57a419086611d82042488d927302d217ac03f93b2abd3180c33c95b90aca197c15595e70c56189429c82e109ce04a403581dd0b6e43a2af3c03504661a942f5838d075a462caf2c0452329578e1ad8a52abc316dc2bf55dfa8d216dc2be55cfab7201bc1f995ceabbb4ecc1d655cf83ba15fa541ca832b8b571437083530aa21524291851f2bba08ccae7831cabbb2b641478aab09da576e7df83791e89574e1ad8a50ab9313b4808458b8c1a16942c587ab0d212a0eae286e12ba62b641478a3b0cd215242a685230a3e2a0cae48aab0c0a18442768fb50d260bcc16682c9102215fc3eb859d223157662fa8248abaf10b4218803522452a0e5488aab150613b42308fd8abab50a488c55d3ab8a0d4c37086690466126c2a486cb0a46147cae882f32b9e0c8414c8aab156213b43498dc52b96202aae7c66902aa2a445558ab1080213b424495ceaba3159434082a325064c0c19055cfa45a146aae6c60d0cd216942c590f50fc61fc440891190d1e13b459a55cb8d3a121c3fe55c986b62dfa842c57f210a1612ae3c57f0b0a0fcc84355c58a4e1b82ae1c5a52af55706a13868eab7f0be416e55bd84f656ee06e8296aa2719a4a89509783b6425aadcc58528d20772adbc23306ce0c82adac6c30912492441655b3aafa4dcaad8c07f014956be88c9131a2621fb2ad6c5a90bde1c243a587d727de092420c8638ab570c9c194897ca6e70a8c9b955a98cfa51ac151831b26e756a407d90a326e60b6aad4c2a327f6077c0358217023a0b6aad3c08d02d11d8617482590e9e1d820a2c1e704b104ae0a2812aab4b167431955a384664362ad0c2832801567e07c812aab3b16a4a92559ba0e242b488285c922f956668e6881b215a41c418185c92209565e0ba8382ab2b19943b987710dde41c49b186aaaa4b184ca92535380660184018805f05f20b5a85bd35305b111d623a90b6a7ab55f49ea55938b5256469fc9090ab1f52e4ac6c21f0b71500630785ef212216a4a00558b8c1e0cd414394e0ab130cd413f822323b9561e19b833512f9561619586ab103642b41ac917d0b921d8aac1c3ed079145a61419168ab0319d4abfc5a90d2155f600d801f02d1426e30e82832136441290ec3ff243955eea148632aaf317ec33a85a90d224fb4977540b8e9a209a196c29d065a502a666c5a91999557e194955ea77b03949de53758ace4dd2969c6a525a54bfe35292fea4fb17c493e55778be21d8a089c13b0225534602c94d0a99f0d74a6751e38d4a478a3c4c3ff0f11549e2f89526aa4b17c4a92519d81e64672a81c1372a054f3e09b93cea58f03e496353ff8d024ffa9d5c21f27554efe1fc93bea6f7170c9bd5161890e458291dc673247555be150956eaadb1884ab6550581965412a65c0cb2995463e09c918e9a9304fc6a44703826e1c0aa42c02f29094f2609d93c8a71303149c453d1840a4f42aadc0e32ab554761a4951ca72705349c953ef8bde4fbaa6cc19f29b1380e30b8e02a7070fcc9c15575842a077a9afc0cb26bd4d6606b9358900f04d44034591871e1642ab9c21b0fb9263e3c0898ea8ef0f9ca3b4db381b236caab8c60720dd496e1f3925a85c30f9c17050d580664352a20c361288243b2ab7c22506c20bfaab6c6852495559619282832ac9470619c828323824e7a93ed27d220954d61539534aad717d459355698f82146aab3c6c10dcd55961ab87f71019558e0ac8518aac316fc28c555f86b20564a2083028b8316ec2e09378aabb0fe4289416d843605b2aadc215052d556610a81dc85a3052c09082d129d9555e1d6950b076155561f080d70dd9554e07280a6aaa319fc2c1554f87ea143aaa6c6070d7d12ee1f48447079d12ce25984bb0cc116663448598aa9700ec09c86fca59f077496781deaa9301bc034829684df08d41378ed0aa8f037c2269545833e481aaa1c62b08b5550610d930705f154fe07191e6aa7b03a40e0553ba4a216c200bc017075d54e6046808b0bd554de0468410a26744cc0fc5535854a0092a99c21d0b7154c6075847aa72b07149ca52838d4a4a0aa97c62906da1b6aa08c327282154b615282a7081954ae1308e1f81ba387aa94c3fd0835549e1439271221e18d2a92c2830c654ade923829b256d0f2e1f483ca8e5305240db427980d21ca2138c2790bc209c2a91c61304b954865448a8d0a5a323a544c5270a3e148c544551f8a5e3042a3ec60328f9547686c867d2a37176c35f5519905a1d9495755178ad215941d8551581b6481aa89c4ed248149863329260aa2302842165397826a4e5aa74c70d1c194e661e494e9079904260849398aa1b01d4a86550f8b6242563029094a90701aca41550d818a026aa85c6050afd54260358067036d541e1f58070aa0b01e4a65549d8346)))) (q (q (ReplayFast.packedGroup 6 0xa3c7e54a1f850e2622211c28714750b5616a8313084618a41868fcf04fa09cc0f38277010a4f7436e83510936149c2a886cb0a46147c88f8169240e5734ae880fb00d2393c1e49251143d3f3e16a830d0dba126c2a885490a3e555c2d9953f2722393c50184ed2075108e16a830d0dba0a3c56c8fca85ab1b741a882a3260a2b6414782d486173aac78481791c750b5636e83510d4a126caf88db11e123f2c18586cd0da20dacaf785571fc225bc16a8db1094605e47e78e3b084610a42f555f186a21a946d88f091f961b341b595ef12de4ca471d817905ab3aac16a93d2abdf25bcaf6d16b05963eda982c369260957a624395c8abcf3c447ab81751c8d574e9838a82a7eb17bc9fa55c987fe146a7a7cfeb1f5e0df47a755c7a6c255faad9c5ef0b524fbc3e886329d4b3a9437055af81c6029aaabc30d1f9544ce2e985df08553aeead9831e9d4b023475295af1d76571c14791330cfa556424d95b2a26709f4aab85b3226556be752808d1d7609f4ae3828f2aae08cc2d9831f054644ce8b291331fe5555e5a686730bde16a4abf88110e121f5c9f7863307320e6c3088b131642500e30394029d77555cae38ebaab1f1bd440a4ebb89363aec33e93732a9a1afc01185ed0766563c1438fc1067628744ee839b1f9d563e5a68b130ce616a41cd85710e122044ae94ebb893652d475d9133050e3f02899d5c922653aee5a68aef131616a408795c91d76563c7575557ab8e555c151867d2a37546c18f5557ab5e555cae4c33b066e2bbaae3c32306925724ae3830d0b6645947fe55c784fa126c9a3837f0eee1dd438487c52ba6571c147849b0b6604848b295dd155a477aaeec3671ff9574eabf8b4cab930c8cad755c78bea28744dc85a925dd57163098632ab5f56bc24d9347169a2bbc4c5810f2afe0a6caddc80b0ea60ae2ad7c2872b530bcc7db4ea59d4a51f437050978c0a15f484b857e875b56e4ae783aca23f007488f555986ce568aaabc9b9066a262a899c33513713a9675283490dc1014e029879f08d93a9604691331d49537e034943f80da06da9a5c4ed0d2547b62ce81d10afd45ae7a38eab02e63c22752cea5061a0bcc24d916b0b662ab4090897123bf3c447ab81731d6545ae17995ef147944ce04680b106ce3a961798ffc81630bcc05841d99d663c440bc8e4681630a3c3458fb6811b023405886dd2b8902c61a9808d28d6076424d80b11a1a2d442d782332b460c745fc81e303a60cd451194b51d4916be1ad8ba681630d4c24d95a905e644cc24d83532b5216bc058921f04660c7415582f30c4a0d4c0b4808504ee2ab47f983791ead02c61a985af243e126cad4829905e6126c9a380b0a26716c480a85a903e1394e02383c5004902c62a485210161373e037850e8b5f126c1a995a905e6578c2a885490a4216ba046c1d9011a394c6e7511d8bea088c2d295aea1d303948f34e5386a20a8c1a98e5304660c840aa8527157e19a4abf8ab11016121c8f64fb5a1aa09cc13d82152b75394e29395d29b9f02343704dc98bde167ca1f87d125dd2ab62d98a8381ce06da345c2872bb916be14785af09da2d3a2d7cce917c62cdc5c985a92379114640482619b9e372c37d40b19b9202c20f8c5a51a1502c66748be32af22cda046c3490d6a1b7435981d90aa215242a6808d0466578c2908a82811b0d4c058832106920bcc24d93470d4a07c4af195eb03c6098422885b10d1614740468169004203ec2d791e9085a4eccaab95ed00de07e2046c08d00fe10c2345d5e30a722ab4315840709da371c2f544518ace189486885eb0a720234344810902d1098624d8f5706f63edc2d9812104d655241da41f186a60c841a482f309364d1c352852102c605940cf8a83023e07c42d7868b23d2098421885e3072a1982130c6a50936373413594df0cc107c624d811f0d4a159c31285eb04f609dc02281f103e60a5c034805d22460ed413540b186920bcc24d93470532194c32f83110556047c05895e31b922ab413085af0b6604a422884e684c3126c08f82f304c21146a3b826ba0223acc251900284c318942cd859509ce07c42dc806d025102c615582a90cba194c179849b268e1a9429285211506114424d82ab023e197414c83530d4a16bc2d9812d034e01049ee80b104d6098414b806f00c2579c8c58e531b93126c9a584ed0d2637246e2936088a3126c08f86250bd611441798fb488a3447402390e908a14476312859b0b2a01140f885b921d3018c8914fb58c4a0d4c7da839108a21044034806f01660a5c13b4fb58c4a166c2ca81f10b7201a41f98297014e2d3c2768e5399d228147298c6c969f3ed41bd8f5495070bccae495e883b32a0c0ec947c84cf121c28d41d9a2661b741a495f104660d4c24d93470c0619e435295f52b6e058c0b2811f0b1e16bc301867923d2099cae3946f2ab2076413d80b1052d099e301867921d2099caa48023039e577c1d681d922d516be5a785af0c1a57ca2d7c2e30b15163e2b286250bd6477c24c829700ba0154058827b0b1e07cc88e44998b5e08542bf4395872a12628efc5650c4a17ac8ef827328de163c0f985850cc200d488d55f589364d1c30186790aca0a6415482ab2b72573c08f95e70c1618948748b4f2be7157c2d286911022202c3eb95cb22322d02af8c28f06921b74179835b15b6) (ReplayFast.packedGroup 6 0x6fab58d4272d4d15862d48560ac2355741fc9610ad5f507440456ad86d2487a2b0c5ef2d4d0c1e27a84870cd20d5415096ab257617342e587670f7a0c1c400815b02ba1582b55c69f05424d8434956a98c421652b53c2832b891a5e34b881110161f5c89286332d4b16fc28a51998cd216a42f786971022202c38487a30ae612a40e8810d05bd158eb058b0e8ac3121c334835505421a4c40588090f46572c3ad84ab095215842b182e905d600f4375813523315a8e3eb87ccab8318342d295c0ad43180c2c2569385065a4ab4fc4f52d3b19a4b1585a9285d5a6e234969989ea4796334869323ca204ab4bc7b920d55a56143906b0be619a43df87bd0fae1f147e78691286e58c4608859d187e4bcc61456938c2618d2b48c03500661612b47c3692b455a36b028b43066a2fb2b45d0a920d54aee33492baad1313d4b43c6692d0b11a42a292bb0f9548ee243923aad07581461e5235a97248d26d2c2830c263692b40c0550049584e2429612a8eb05cca3a5621821e5882b3fc2f31fe559f62af861708021fa2b3dc4ed20ea59b6b3684a4a54b0d6c952567986720cfc4dc515f844609fcaf944f781060292176c0d32c621a44349919d07ca082c27b82ed036a00f48af478d86561a641aa82a10f1959de24381590a3519062e6864105fd59d62a88f60ace70c8418e82a306a159c61ad8b9aacdf05e4716566d8b3a0e642be566b84660d9c18e53df854656da046c08d0d4e4f7c370425f807a00e412f517fa2fe49c2b34c61f0fd1565e11282872516565caec5665a15a453c243874182b258d20abc2a12c8645f434896652c620e04a1b82eb0fee0ba411685ad02ae06ac092874103d9599e02280470b351d063a08720943f183450f566585420d54b21963107020dfc175828b2339598eb2f88210d5959861ff841cacbf0a6c24f565d82aa146ab2ac15504420c820e7c231039d594e93891452ca54f7eb2a808d0be2149c28f93df10421f14b2dd631154559662f893deacaf46840da547581e204eca3a44ab805200b42555655811a19bc2f886a910421f14b18866f0be21aa440d914f0a76148c8e495208b0318142c04b6b96be2d8c9798b6aaca70cf4a075651a4d21daab27c1592c9b0ca4b21562185e652c6b108eb302aa52dc090811f2bce0194a5842ad8042008c156564b88c254a2b24c5c70a3515c62fd87090e9615c41248399012210b2b23c4a31ef515c62fd8570ac8b46fc9438690ac870d549575641800e1c82b1ec2a106aa46fc3b3876b215a1d7c3e287c10ee20bacb18963d2bd158fe04b8e4c86070564b14876d060558f68ce8380ac77008c1d195b8a0eb19a483a55c1ab824462b1cc5b3024156ee08795bb2c6158de89287652c6b146cb19c5cf060558c6334934aa5971214965562f8c224d02b16c5cf060958ae1cd93ee88a31144348562982b257a2b13d05b0832396ab12c0d52339588e084816eac3f01b4b08c06b0b71583e2e486328e5b074c9fa4187abd21cb40c3555b8bde16a4318534188c218c2720c6110b5217bc1cd84610fa34fbc3e886308933453c28d408d811a12641a5849905e6583c370808d1c8219e49a0960b2c3e2bba9a0cb03177255e46234499ac1e1b84334808d0cfa3904191849906aa582c4c582a10d3e2d04243815911eb4abcb0887670aff146c2e587fe8933583c370808d0cfa390435a866911e623d458189cd050e4d04b118fb70b6629d4b1395d50b3a16a42d28c47189615fc1d484992ab60b4c03896251c8d589e3088525182d5896759817f01ce3d5ab11c9cd16063024ac6c0971c8e56bc7db5341ac1e023458182870dc219f472089cd0d6a4d0c165961d1d564d04a6d929f22d63d1c8f3817f1c754d0662385a91fca563410f9340ac3b16cca5f4e418cd2553472082a106aa582c589898b2c3a2d02720d54d160630241439605188e180c4e6833b012e588c7d695af1c81588e9a194db014e0a5c71b56219e2252d4759561f864a3fcab0ec4872c330564b0c561b82b22acab0cd6112bd1583e293960ea583188434287f38c261d3c3eb87f325824462b0bc60d0b4a57526d2c5ef0b523694ac042598e9e1f5c12c86332583079c96047f784520a0c3fb82feac2b18843428596ac2713b425456118d3e1ef43e187ff230e1734183449f8cd2127ab07c08d0dba108c539560d86522832b05c2872821108e2119411147558261438382a75b4eb49575607846207cc0e756058cd20e6cb01d57f27da4fbaae3c55d0d3e0a84ae356018dba29caaffc1e70b2d105620a8634abfb0ca41938988abf30074afc55fb88de101c21855f9804205c2afbc10902e157d69a690c8abe7025c3008248abe30d6c1c14ea59d7239340bf8f6085ab086c146408d811a0b5475255cd830a3d821c6c38d082143be0a593909df705ec77d4feb8802146a7e7c61121dd162e0f5858a943f169431942d58dba126c16a8fcf1fd609f456c8a1f06d208cc31495a30aa209dca5a93dd1c9d3fae16a86dd1fd60da41b5896f051e57327f5cfcf05aa1b7424d95f12b46487c2938551296a0bcc155816900fe393c4c489b7066a3faaaf8c2d50dba0a3c7de852712de57be19d8a3a9f9f0b5436e8fcf15b20da4ae8c23306393f3e16a86d31f9d497692e8596a12f1a0484b55cd94760cec7e05557866a3eb27e7c31d0466)) (q (ReplayFast.packedGroup 6 0xa8c8f090172c3a27547f356c585065b028f0d1e126095b0e2f886a910421f144e2833f2afe1a448169017187a167416682c92a15508e80b8b392c3a508ab60c28f1fcd5afe19592e9a5d2208440d88270ebe1f1485686f502af19a41aa8156ad770bcc36081450cd21a646e985f12d76121c35488210f8a58c4b5f92ed17c15afe33485f105e6374cb5d86a91042121c34c852d25da2972b5dc69917ca0a6c9cf8339093e2082b4dc325065226c2b42c2f3202d1fce3538669185213b43f9833d15f558f619f833913611de624284ed0ef158163348a0719ae1ea619f84ed0f51563618985eaaa4314b429491c91519190632087fca963121c3c6536da54a2932947d2a516cd2a969478a8d0a522a92947c52f2a4147860aa92e09b4f49c435485fd161926d65868b77131b0cf49524285a8220c9c142963c90bb19a49b6869290b30fbc1da42ed87020bb41bf47f398821ea6356858fa46e1a4a1c2c487224a1bbcaf4851b251e31e20a2c08d08a20e14255858f02891de6334810f09521ea440986928b1f13d40d7849b2d35051627a86e90c0e19a40a289af13021cb450486790ef22604ae08a0b0c4226bc3968a090aca216442d86a32c16270c1b482330bd6462c4b3858f26091de64c095c114161a1431087f3133105163748607028a0bcc243869d09ea19a4b424145a47e121c27a86a30cd226a44ba82872b8226d48688145046650444d2414592ea57044da856702891a5e4b3852d13f5051635189a9131a162c1ad86930c4e101c14186130d2e26d440885eb0b3a1a142cb874f04420512255c385011a12ac59c8287140e2f94087849b2b1912ae243808d0cd212ac2a2d6bb25fe4792255c38508a2023424d86690dd21a7424384ab09da1de4179854504fa52c40878be10a5a29722a2c2f3090e1a742a24779938a27f434389b110be217430386a305e60a6c4c18287066a1cb450885650cf21de43148369046614b42f595eb23c11de64c1899b051e4a946d38778a3c3102c8c591e0895758142555619a0760dec7f0560589360bcc80893310a123acc296810f14b9371619d833715d115166e58fb7050e5862255c4870d3a19a424d8983050e570450982f32c0a37146d392550b66144a1c2c08d08a2151425583852d7b19a427a96bd065206bcb44c3552d121a4ab5ed60b1301563e36981a6870b12ac27a86690dd25af40d783851ade2be434982870676563a1c2c693102a1bd41c28ad32a470a1ca91438585060d6c1c256bd8dd2270c1a482a32d5a1e044c095c11416188434287f38d260d6c3f988108ac705642b1569790265a3e379926ead13205437a838089570c1c25556878b964922255d25d09554c063d29300aa470cec1c3525d835e13d433491998d26204c3798540895748fc37484ab1ade26f4297895c9adf0d24b4744ab8dd2263c3038d6f0446184c141923f090e13d4334835b0d265754408880b102a16ac2d6874f224a1e8c37a825f2a4612ac1c280c703621bb405692e09adf263c3098283247e121c27a867d0cd225dc4bd83490546162c31391990d2e261c4c2859d0d0a49722a2c08d0a8a35bcb5a562386524bfe0ac88f58d3e0d5415088f49adf19a424391e502b20ca497f84ed2c161a7c17e8b310542590c296876702d635bc3ff52ff82b20ca43349287a50e590a91ad5392c454796b0589828a8b0234374849b0a8a3aec6194545811a15142284e1d830a3872854d34327752756143828315a91516374860709361ba475d867d0a8a2bec35f832313aa13b4614852d14d9275614384870cd21a4c4058815224a1e8c37a84a9070e05cc28b45458cfa1a8c334885d10be27141a482a32d5a266c2a284ed13fa1a1c97f92d323c61b441b5957d0b16284c2b390c1223617aa2a2c2a32d5a266c334869306b6162c4088a130c421a143f9898288a302342a28451215213d424d89d5035e479491a8bc0a3cb06bcb4449d589ea275423491e4a15313d424d90a92d0e06bcb4d5235821e5a5ca4992351d915a6e1799697a0223d5c8eb815100d2144ab43c4870d3a13d433489a705e65a166e596aeac7314b45574451893611444eb8bc3021e2c34143958da962524c8b38eaaa9633edcb1c8eb288a31ba424d82f308a2281c5f2810f2961114617986690d3a121c6e584512c320a1cac656198cd2571c574445185e6372c4c189b1066a1cb414d8ff31422508422886b30d6a47b2b02d6af13612ece3348bb3138a571ea0e829b066e1d4498a5287a50e1a4a902c355044a0c9c1814545811a15122b1d20525c1151637496190a8a582c27a830713022c2c0d796868a8b126c75d854528fa0c8c27a86690ac60a1cb4d84f5137606bc95d8775070d42a627a84692d2d158e4bb8af1035e5a122a2d6bd2c165afc2a28b3b2c0a2c2a2a2c1af09ea19a424385452b8e158a2a2c4692c5242a42a256bf92f25a7c4c256bd89ea19a4b5e82872d7e0cec0d786932b1f563c1c356bf938e58144dd56bd95e25a7c57e4ebb869251f475d56198dd25a0ca3e83492d2a5ad4b0584870cd22c344c1835505425862b4acc0318665a5457d568389363aecb41960b161a58145a156bb86520c9c4c15683ad06300a75dc67d0692547415186bf06d6176c75d56b9a79a09dab5bc52d165d5abeb578692ad6b582c59c523f88ca48fc8e456b382a2) (q (ReplayFast.packedGroup 6 0x2ce424fc0971cbe029c033806505f2405a20fc187024e09843348a7f18f21b043718da7104e1bd44da830386ba0d9c820418784c2049c24d849f030e0c0c1a48a172c422fc2181c303030e33cc34e849f0646098433486e31a0e37fc90188231042206c3a5914f2bd2107cb2f8bf0883f055419182a3168e285c8af8ba12b6e2aea0c3c49f04c2061c1a49204830f127c181818724090e163ba92a485ab597c41041878cd242f40c392911689061e1918127217a19a430082d502aa57a41c287bf0f82202c3c788251b4e285404b8693083e128c0c342d584c2049c24d82a3260a0b541a9835b2ce61e045268239012e14b40528509171e13b472d42d58cd209841519305095619a419182a3260a049c9a182cb014e0b549dd87ff04fe4a948b58773142a1bbc90147ff8f02393c1b58a4c89570c8c7fe836b03763d5c8e99203228a4db224fc7ff095636945f88127093e2eca255c7ff1b4a0c0c25590b505e65a347fa47ff9b4a19f43ff91e0a8031a2496951e18dce1aea3ffc7ff1b4b36948f0920585e612ac80b51e18dc6341c5f8906b867240b26d2c3031b4a41ac13082a306a60c6c0aa95a3024e19a485e95e90f8220946d3835b173d42f667896392c0936966d2906b8dc6341c816833d168d369613082a3024e5ab46d284512082405c1b593432a8242f47f3837d1f0540765a2833f13053696255902c86070c0c0938c7b093636945e184ab2582275a6d2c12718de09843348349161a31e4938882110361f148a796312a423192181c12718f609841818bc3203a12ac3f290b516ee369463b501d978631e419c967e8607049c63d83030fff12ac30ac67d0d750c0e13082a32d5a049c3348c79161a49c441386f51369098613081272d290a16890906a84c31ffc191826123c20d641428b391306121c0ac83032c6e1724b4d4285850a18523ffc2610ffe47841ac901d240a42d45a19091239e58aa80ec2610ffe407414291e0a40b559c130501d86b2559c85a8ced203a2ce230ac2a106b219a411283272c8a5104ac2859d0c2a186c2428cef192e4bcc66b51e186b2049c637848713ae2c340ac82252516557c3b585c72ad14076143940084c3049c1308c7b19e6310c50b9205168d0bb615083550cd219043ae877310160bb2142d2ff05092ece63d849b28fa3fcc68194b907360ed480e426189564784619869d090e09841798dd3176547868f0826184c212ac09394230c065a0aa11c67d0d6d1fce3e0906a84c3049c334826106461fcc63d8cf31886341c356881b229e58a450b47f3864619a43ff8c4118661fcc356881b229e54823ffd6bf19e24bfc3ff481f89da419a130c81f04c14d9e10d929ea62f0cfc1948c4097db3b3483384a32095207eb6193668fff28544e294b1140d0986374902c828b03849dd41278ffe049c0a2866904c20c8c40f835d17da0cdc37390b52b2628425f6c145024e1ffc130881f06ba0c8c33486e7216a564c5f6481f97e2127e19b8a1684c3049c179849f04c21a6c1ae881f262e374cb2f882f21214c5e0a286e6903f2974aee881e84c305146798487028a049c5f8829b05e619a450b931704c21d423ffc12705e60514371901685c70cf419d8a14824f508c0a282e3024e0d74a11814509361b8c3ff96d3202e4d0c9dd8f832daa40b40c081771d9a43bc79856d5861a0b2c7d5cf3102e63b323ffc145024e0d74a1186692da628544b483670f02187493e42e38c0e0b8a093c145024e181ca1182e38dce4b9a093c14519e6285c243869d284619a43718d071b8a0cfc80b8dff1042209c3e287ff0dea58c45a38ce3254a2e84b6a82e305ca2aec7d58ef50422049c17c56d5ada60d9c55d56d1a11e590aa11d6d5284619f43038145093e0c8c37386b8ad0f5a1c3ff449f893e5b541ae919315f5127eb6a849f2845561634d96d0a84719a4a118c41138a0cfcb6c54238cd2561424394b1284556161508359140e33c419485c18b825612b6cc6ad2daf50c440d56d5828a310c50b92ff19e54e8624293a0a5ff0ca4334848725fd52c633494b0a7434e84320c69f0eca1902b69c6e320815a6e4169104aaef183cabb4dc5867e1ab240fc9b115d22d646e2881ea6f70cd440f4747866a562413f8746a3270a1c3a0d1932121127e1ac8325212220c441688350e9644943b286f5093e2f9424389b12d361d0224fc765224a051437386070cfa1ae4191849f090e58d40ac940f1305127e503959716710c961ac869b053a0c949bd849f28571d9ca1556d1a6f619143ff9187285720bca15537b8b9a4deab67c33b103d49863079260ac7b58f45f7833516895b3630e835f067e55dab65c5ff067a1d8a04ec075018a0272b64c3f10a255b1e107828cad870cac1938b44ad771a8c3149156abef54e4afb53a1901658c23f9c7f31881151603493a0828b1b040a285452d0940162519004a583043c947d01729263b328f0c6c1028a0bf4b4d82f306963fd22a2d1e10d82051433485452d76181c973867d0d720c8c57d8a6d2d862d9c947835b0b161ddc9608c3ead8718a41b686690db646243438c3f185213b4ae056bb942a310480b93432d762e7c14195411fcd5aee15187e5260a45cc16591e72c473e0c766817f1cbd151633496b5090e1512a11d62314294786b5d86c1028a19a4b5f85f128461aa440d914f2d86) (ReplayFast.packedGroup 6 0x1814b1d55eb846e57aaad0c32b2bf94bbe1af95a0a5bf19cc96f45fb8bf64bbab69c55728c54ade33892b6ad7f019c2dc56bd891e13fc909438d81120e32b54c6852d515a5622e84309b9f13b42428669093658c440587fd1ba637ec0a98dcf05ed511e0369446ad1319f48f9426384c65b1aa94c78f2a5159b6243848519b958363019690ab9f16a49b0447980ca11e2949c0692525556e2f794b18b5250aca139360a88f019423d41878c1a16940c353a18f9214fa9b0c61108ca18c297fc5a914394ba6301867909ea19a43d287c502c13f3e1cc83078b3a483a0c3d44721e50586b3690f282af15749b0942a8097061c0258127060e0584195960c80974bfc025853b02ae061c9748fcea5ff0cac1948157030e149c4b74fcf8a4e2ac20f6c5f31f9d055e0c3800302ae049c1838161065633f20abc18706aa19a400182a10a7607b467e832b0d5a573c40d875d0ee6202c856815683db061c00194b125fe288a0c3c18703da5af409346418c221194aad41ed85420d540c38641274207b428f852715454e8619483271301190615083550006061c32081ed19ba23d62908ab28c830c9c5a041878cd2000c15092ff060e061c046804b06460c9c17f90b52d2a202cae5855d0a4e25aa025c307090e4bfc1aa86690542012a17fc32713150bb6194832b1445058618382a106aa4204404875b05d6202c3b284f50cd207b4b44928705fe04dc0d7822f02c107b633493a08097190447a875d0ee6202c17682eb070258c4025919c80071b1c4168765237e07b4001836128fa5afc33389850f6e2ceab5fc1ed000651f41b0882f105a1d948df87c52d2a1edcabf8b3aad2b55fc4c2568d8dce42d20f6d68d065607b2b46c82d0eca46fcafe968d13111ede19487b681eb03d426591aead0f0e2c1d75649824e3322a63c195298d590666790818cd2420231fc63f2361566e2328634aadf11a42f98634a8eb183c31841e983d259028a2c80b10121bbc8389144a4c719fc90083ab0b3a498c25e51af827246ba233c46708790bbe01e803b05dd201634184bd09820e9c40254438cd61a42a20d3ef28560e6427484bca857199ca2152af88ca11a462a529188d22eea876c3f10989201608c80708e870e6426241d58386075239dc4f10a7d000e00182fd069d1c0e8c388350ed61f042449649220908b62f4827483db1994b41400386460d8436080030c7655bc0f6853b0dce1ceca36959b0ee20e040d78979212220b489291b1130107b6ab7832306c207b411696b5130642440ac96d0845b0d84acd877106fe09f4150942b0ebe0ba40f382a1252208b44ab8575016e183c315827504425102116c361212220b43b292af21da5a1c0ac82210c561d0c51941ed86c20c8cacd877106fe0e0406982a128561d7c1758137035209f417481e72d2a55bc001866b0f8a43d49489091105a1d9495790ed02aa03cc3819475044208b40f681b502b25a1c58c96b5146620149ee82750c4a148459e8b2f1083169470148059c2a1cf616595e683db080c397871b0e7a07b42d28805231e1a5239dd56f06460d84b5f897d212220b43b2873b255d1ede0ac92ae8e8702dc13a473b82b22c92001c32306c20a84ac2942b0f8a1d7c94896bf2ade566c349869105d60ba43b883e5040a00ec07a84cb02720dfc1c080d3000606bc09288412421000e27e86ff0f6e000c3a1943703d907563a1873b03da48cc0ea556f864655bc8c388350d8d5b0e0ac95c8ad7f19a419183610542566cac292912856202424384850ebe1a44174859d03ce582c5698b2f286e59fc59e569b89ea049ab4ac2fd06955a361b092af2ade056459f568786c24abcab790ed02b208a4569567b8c3a59eab41c2a10b830d842e0567f8d1218942cb567b8c362dfab2fc6052246597c01256698b4a2012b2fc3a308554db6334936cac8b0d048af563990424c3a932c68924c92abe0ac8aaeac6f0c8c85a47d18b521f42affc6210d0a57fab14c755056d394e729859aac2719a4b095321833e4c82b10c5f10d514ae60cd92b8a7f70a8c16f80fb27f5352ea498d4aac0b0f0c1cb55e1808601040d354fb8a26139a932c57d29f64992aeec225288149ae1fe863124d610f2ae7c7650dde4b9417f527d8c1e49f2a17c5a9285e4fbaacfcdd3283955a61a490d90bb64b9aab3c5a50b11557e30e9521a242200a96ec67d06924b72a11c69d0d8620bcb43882ca6f3159c2d88e06a6db1214b3d5363a8ee10aa948c3630c3a08a49bc52058b5219a49fc51f98bea17cc586513d895244f428a5185880259a28a2d3630d5142f66d287bca03b209495f4e5ba3f247226ffc6e92311369e19986ac9b4b13b424287ad0f8a133c935907497670774ae795e095ab2f0c2308bce936b1a1c330498da6fe1d12414cb4f1ff509ae01a803104d51ffe16186608957088c13f918484c345144c641418282567a093c1870d82049c3739684824f049c0c386c104c2107e1a4867d23c1049e3ff8351083e061c36086e3024e12ac5a2849f142912ae13087ff05460c8c20f84ab030e1b0437186690bfa480c40d914f2bd205544da95b717662b541ae88289767480c41386f506461b04371835d131a410480b83812daa1e024dac1bb12d20d747c190412daa405a3ffc1870d821b8c81682e385c64072255c41f024e061c36086e3140e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c537513ba296286a5d1ca1b0d022e8c1ae86630be244ea85ed0bd228b198c50d8681228a420440586ef289b371450e51459436198c840835d228942f633184f50b1e198c50d86ad065642f46e2898ea17b1a0450d86630d5a0cac191864d2d5a37144e34ccf8be21694a264ca9a17a472250dc6810cfa1a0c6678ca9024e333c27a964110261bcc8578a1a8fc34a2c193827f0fc1339e1ae900099531a0433e94f51a1a2afc292852119ee32a43938ce6a9eb19f43408527157d4fe68948808a46f4fe48a051ed8096311a87bc8230fae5492779c6c10119312e02589c2989348148a04c3fa1ee371261bc3eb079930b6883909081cf039c14b4c21a6124e5a609d10f2d25301e21d8ef294e305ac798477387ee53d20afca710ee630fc292815f186d0c1e1ff95b482bf057c2008c1282bf1dcc61f815f185a149c2928c4b060e304a5dac60f2b69272630080970f111dce0af8c2d09e21dcc61b91b7229e31223c2c28703d91dce61b815f185a1e1461090810ee627223c2cbb50f0a304c61b815f185a453c2bf47858a761e14603946d213714bc3734bb582be30b42788bb4988b0d7c84d4bb58f0a301c8f69571101214ec0af942b20f231145da9201277e0bba8f6c15f185a30842758c498f8e47b257fc4650be214fc40e86a88f0b31243328785187e057c61684f10d26202c37786a90cca1e1461f815f185a13c4349880b224a16fc4008c368f0b057c61685f10cca149461b941b18251c9e20083078c3656d20afc307188a1c9c33f815f187e13fc24795bb0a5a312cb5e84bd180e0e648a085f308c254a44184727986e3084add852d189648dc89091c8860f30dc1838c490bee14b4625912d2b750c1e0af8c3f060e13fc247867b097a0e643339602860f0c1c62485f72a050c1e610852d18960c1c61b415f8a5a312c57f8c492b7648dc361882d224a30dc8e48c210992123c0af8c07105e1f1433d88310e12449c93194411889057e361882d224a100441986f310621e5c22f8e7d236242248538519087a122c24684f900f20f043c28727035e057a57fc52d189648dc361882d0dde1fd457f56299fe24202addc52b182547b68f68540860f4504243882f105a0c1c89284ed09ea47246168c3f0a3a304aacfc28304465762183c6690f4a1f14252942b0d1e0e641838c44aa0714b462589c927fb450419f932ea5bf1bbc35752898dba47ca943c3232ae1497631d86a8a46f183c2968c4a88fb146423e9090a3db06bc4e451a188b602dc29a4dd7a1fa41d26ddc07501552fde1f88035008203740b6485d818e540c8d08e0c8f6f19ac3aa87c526e247b4a2147a9829243323a9c37b20011c0672382d5814a029cad895af26520064032811b22d5092e17980010cd21c04191875317722bbc4dc824b0b3a1a444058815224a1bd49528b5b05aa049c0d7838714c209f487d8dba85ab023480b424b8ea60b5438082f3202a2bbc19187b70f52180c33c857d073216945fb885d0afa0e644dc849b178e49941258be309da4aea125c0970c02092a42ec6791b9e049c27a885d090e2faa6e7c08d23e523d604681268f6f074488087a98b522fd23a9c2d50e020c8c33482f305361d4c2ce87a90f6e4dc44c581d103a6440450e47a9853619a43a88759102a4204093808d1bae374c37d848711ea59b23a9c6690d22202c3a9829b0f6e1ea46e993fc8f53023437342d58e020c8c3348e4505aa1ea414d8dcf2b76288a6e7c4c90d32373a3d4c66917f21ea44dc4ff1a46e371216ac66905aa2fe45f189b91b8a20843e29081024e148453042d585aa0a6c3808e45064619a4179869d090e3fc451187b72b3e1d427f8c69d0cd2374cb3142d59c8a1c0419182f30cd233f450791db1b8a374c16a47018e0239141798ff51fe20ce419b8a229fe31c04b3c8bf89c8b02343714dbb97d647245e947018e0226e41798ff306762bba380c66905361c04093908110161d4c3db947d143a15749fe47b7866e4c52380c29b0f6e104c334849b05e6023485a8701066e043c6dd8db9262a3abc3a89331296e048408f94b5283a3fc47a6806d00ca0064786849d02ea0ed40518e448e030a6c0468a0f216a19a450e855d090e1a74380870925be074c4c547b785e649749439289024e1edc4ee5445866a5112944d08110160a6c94453fdab96283a944c53b0cd2283cae586e71ba54a1e4dc925d85e61e8c5e387b724ba049a3dbc08d22251e8e19b8ff28ee713b44058813224a1e8c37992e12c2605cc2a04771814a56c411c831e8e570064032811a800f001c395815e8687424c1a181d32c5220823b3c233251115fe244918c85ff0564a4042efa12a0eac9fe41ad83a21674880400180025b7400182ff06aa06b40d783810ee61d948df87b7168106b6001960b168d000600182ff2dba06b4000863b06aa1edc0ac9650800314ec00081ad8006582c5a0400186aa0a84025869f0f6e05643b3876b215a4a1c3af87c50f821dc417782eb05d21a441c0813707ca08140d68001091215fa000d1af00021bfab6ec0032c16262a17fc32905fd5b6e25f8491075d5b660779238adab1674a21517d865645f28bfd17f237d58ee244878ca6f34404a378596a5cb1994349880b22fb1d9437792e522f9457e2b293789b4f19bc6d34aa58676457a544ca89154957360bf95ccabfb) (ReplayFast.packedGroup 6 0x58a47f34cd397ba334c5968dc919a158a6b149040ac670d4418d562986f63e0ab02c1271235515e334969b187e515ab01d69b0d2556fe247850ca107122484155bb8bfa19942d290ff2405333e3328ccea7434e8489286ef236218ec9015599a8da144aacac05700b61442ac8c6210d0a599aac2c4012b6954a633285f10c1e54a4ac283772af556163329590aa5317c43328dc50d5d0b3614182cd2d2554568db91411875460e1119182aa0f0d748dd52eb867a17fc1af932f25d5540e0239506a9f704a4a7d54f5880e10941c5845aa963101c1d09604a8bb1b9c35b47cfa29e1f3aa29d34d277516368d6858c865b1d941ac832c8ec718743b1544d8692568aa16d12529013fae2448feaa7cf06bc7ab539b87d20f329bbc27d04e14d0624295848e070d64244832902b2146c38196328d631ac4182532d8ace15942da52d786b21d8e3b191050c7a4dda954c7c110661b1a93ec59b0b2e0e44ac1526d855208dc190524f810647a2917c07b05be0b6c10b929ea45b1b9ca36458d8c2e1632914c6b5255218ca15dc677021e0aea8f6c11f296a4cb28e4c6e70d7947061ad91c09b3301fc01245c18c8618ec19585c085db0bb44e6833f18992e8e03d8061006600c402f95be85a301ec16c82d105bd2cae0ed83eda1aa166c1f685968d030a1c512467d88d217ccb4942cda7360e0a03dc66300f62cac34084ed059a163c93d42cd80f616a43408b2b09da36641668ba300f619f433186470d1e20443eb87250bde5a9c5289135009629ca6ccd1c9059a1a046cc8527024d366629d8b2b0d0213b4166807b0cfa191c374852f2a5e17bc2d494b128565ac45bf4b2b9b3201ec33185ef0b522caa7aac1af1ea936668e4807b0d020b345d1867d0c8e1c948f6851f1b3147b65c89135009630ba6ccc1272d3636645c885292ab62dfa6ccd69b024e16a42f7952f23da14a46cc94b1193536662438a91231a36649b051edaa5e2aaa722c32b25c9369e2d08e029847443c9b04681a3921a02341ca670a5e302a340c67d0d060b343408527153d1a0633e8683059a1a042968a9e8d0319f4341807b0aba332465b84f10d02308c33193692d55322e1de86171c892e2e3698f828d0301ec33185ef0b521a04595d4292d4d1a068e4807b0b5217bc166867d0d06191c5c58cc10d02148c59591ed19160a1c6d387bea3db0b3433e86830c9a191c982868102aa147c29185190a2e10042448c829b4f18449f342cd859a1a0c5d189f90cfa33548f6807b0cc60cfc6e291cc8ae718446d342cd859a2e8c33e91c9158908ee2b9823b0c6547268e4807a859b01ec16691c9a3da198c6e2927a859b2e8c33e91c900f619f45d185ef23da48a43f896a7059a2e9a914d1ed0cc64daa166c67d2ab21b841669016a44b17a421551ed8b5201ea8e4c04b1899466606e82652d8d45160c49514a277064c0db50bd8b3a0edcb5450778006303a722c5a1285937169b588209b4f16a49a04da5a49e166a685c0d701a2092266cc35d2b2530fe8a7926c9827514c8e44ba3a28201ec331882f0f8a55fa5cbc5f706ba4b5a5c4d141267e50aa553c2292309129624284eb0949286e1ac959894330d7493e46818dd244d2254cc13240509862fb944a80f71a0403d86830cc6286c2548b891652098493844c7a1ce3712254c6830d0201ec65e868100f61a0c54d807b14361a043418663095233442968cb30a4e14bc2448cc5191213c4916918c8953000c60f955906460d74aca8b2906fe17fc13e912d21f6322203dc07b1436452c263881b20e212a403d86810d8a2e5a263c07b14361a043318dc522962822254ca1b0d0212a411984c714320d9c3318dc512d5286650d86630c9a5172263d6d700f512a603d8a1b22961a040258c3487db0fb410c85b880f7286403d81270a3e191c254862114361a0433184c719b236944108ba2898f01ec0938a190a4e147c254862114361a0455386630c8e48946d285bf10421aa203dc04b00f6286c34086632c52271a03dc4f5143614ec2548a190c421a0434182af0cc6191c17e8c3f0a5a0dac284903b1a16131c91787c9215e0de40d8807b0d59342e66c8a0916763694b1c4c3f9a161a0461f4d0b89ea198c8cc4a198d022b0434091ed14361a0433e86630c9a2d34938881b229e391450c95b702aa4b8467c4a19969a2e9413f96c08953286450d86810cc612a430e8d0b06be5b2c4c24d0b943212a450d86632d9912a625486811a16049c6d384ed19d214845604da78cc61a0450d84a90b1e5132685c4a922892e8e6e28a088e4b023437444a994361a043318ba3024e12a43924c3f835e25aa392c4f5199e33d2254c4f51436198c914407b890e208440d87a5229e12a4970907701e2044403d87250e252e8e50c86810cc6162c2938abc94331a0485e812714322e8c5d286810a4e293a5d1cba314321a043318c3f1a16585c5a64c3f943242f409386470c52023436d4ba38d0228645d191ed06da1a04a7a4ba386d20d9c5604a19974644ec1a98a1b0d02198c50c9529187e057c6d38333103641c4b329502aa53012c4e34a1986a6286c340866306ce54a450c9139287220baa94c663157a30fe61f9138a2772e8c50d86810cc619341ae913b2a5230d490f83230d5a206c8389502aa53286c340913b2a0620b43778da71411540e89c8cf4a9eb)) (q (ReplayFast.packedGroup 6 0x27c38282412a1a435469647b58aca15a46f083ef075e104c2b38e0d05c210dc9c447358e6a3784b748dc68e6b196c3248de107a60fbca8b84c10aca15a41d7841303ee348400280cd1a6e466c3da80271bf2346c70693511b421cd4b864d378136543403b8d372c3635b239acd210ace352439a82cb059e37646ca8243130d346e1e981f71a421ed47068df91bc600fc00280cd004e15942b48de107de0ebc209865b0c92545c2608035008a365c69b80df2c3609946b68daf00ee082c04d8d5d0e0a51e468d88049b2f033401385670ad6543438281f91a3707fc108873527451ed62b285691bc20fbc1d784130ace0b84b6c8437271234da1e9cdf7000a37b46f085650ad217540fb85e308620ebc1f383d30766126c8c7949f027e346c27e87b5233a035469180271bca00fc8ae82091b9a0b3c6cb519d9bc215942b485d50bc610c41d783f31bf9346e0028de10aca15a42ea81f70bc610c41d783e707e601bc036918f1bfa4674a5d8d1b26ba373229cc4370a7146766f284c9099a4bf46af41f7800a37848a481f71bd303546f641f7acae07dc6fe494993de27dc1de89de83ef52ec6f0865b0c9207dc260951700d200148f3890b9ae205cc6a641f7acae37848a485dd0bc607dcb0d8d99290e011cb8f845b129234ec6df94cb121525262b285670b5216944a441f79b9a0bcc6e68005059607dc6b9cd7102ee376a0fbd657291637341678de12292595c002949f297607da6b0c0432e3107de6f091491bd2001401a856b0ad237e46b0813f008603e40fb802500fa34ea6b0c0051bc2159c6b08d73233a132483f47b387c211b43d984fcacaf3784a51c3f329464cb2b12c059265947be06980cd1a3135766ae86f92336026c6914e0dadfe378c1f28de69abb04fc09b8d5c9b3f00fc01e8d9e9b2747bc6f24d918a4e148c9c04735827e371a015c02b004e34520fbc039000a37842b38e0d036a093c3978735233e4d6c21b82e103ee45740158d932a0a36420fbc1ff03ee3632706d6571c19533606a94cc8e6f10ec39b54d5998e16846624d739ae637c46b096251b7f37e4a6a8de69b3b3674b838dbe800b37846c38005074e44ee06d913aae53000c4e04bf38b522fca002c0051a715c8e07991aeadb3112417047d18bde1f42a65cdf10876379aa1fc00310a14fae4f485a113cd4ed609a96d8a3df37dc2668d5ea31f196c2b285690c920ecc8f783aea17f1b4c29b4005800a361a38fc0cb0ace0b8421b80ad88da02b43cd40059bc2001438f472980ae070238fc3a70e3e5ca49da471f8bc615942ea8569075e10c4074871f0aaa475a38fc65b2a2e192426085d50bc615942b483af2e4610c21d3c0350cb615942b4806d00d6015c03281512a2e0e9c1d740059bc215942b3856901c2001417083e720fe0ebc28e852b293250fc0dc40059bca42fc6f080e1000a152c8eb4005a7d6038499484132e4e032c1eb8729031e50fc0e0853b08da1e743cd871f233e5414a658d6d1a9e00148c7543f806a196c036806b00ae545c1d3c805074d1ca60708729287e545a394c0e10cb6192439484c0874f196c32483a709820524a78811aa7d74facb93d1491bd95b8e2a88df4a7d7159c21b82e1087637928a4c5650ad20fbcb714d99808604046cc50bfa17e378432d864922920fbca8b84c11b0e151c0c693eaa29342fc6f08d87031a5c9ca8b91492e5315447005727831a196c2b285690c925c9c1d784c10bc617542a58151086203840dc57278cb619248f7c3f1098142fe6f091ef1b0e178c2b285d50ad205240c69727075e42fc21857278292063403481b6ae4b4b1c27351efa3de153c2a68d8aa3df361c0a4818d23dd5c8eb8a97218ab238029c3d38701315c7e327865b0086011c273571d829a0fd4288571b8aca159c67f571981f244524edc5650ace276ab8bc19303755c560a4953cac370104b0d539b8ace15a49cd4d998ad615a40178d9884cb083c13281f6ae27082c9d15711832a06dab87c55103755c3601e82050df1442e190834a83230644885570b80fa47a2b84c633221e1ab2b83c2e71ab15c162b3856b2ddf083c0fc5195adde01142ee85e506ce4654b77c65d2ddd5ac6b588abaac3700c42b58569010a03ec01254c3ac3625c20f8d4c3294e07c46e857039aaa35842c38d5aae0300044e656fdadfa36029aac43705c137a69aa83e507c637a29aad3551bf15bfe1ed83d91bf15bf66bb85871b115bee2b3856b28e55be60a982f900de144ab77d6ef2b6d5bde0008c24adeb086c3be54c383e2530ab79c2cb05e5530ea618dfca9270b2ca4956f18a761b9ab77c16302ca44526d4cda91b5d5bb6a7780a09a7f34fc0bf81751a7959e610f9678add7087499656e98aca159c10f83f30b695a0602e96809ac735946b382411a2534fe6b18d3eadcf0fe4996428d80c2017414656e59b62365c1208d22adc710941d744dd8ace15a426e83cc9aff12dcb6f4d759afe35d206cc0d900e136a66a084a31b515b86306943cadbf0fc4a8b41f18b5215942b381f0adbb15942b59574a97b52f46fe56cb9b2e15bc6f053c9800a4f22a69c10129a55b1e94996bd87ea11fab58c1af12e159e61fb932cacdb123c27f850caccb16945105663824e332aa16d42d105959462f8912cac831994b664fcd86be0a0c7e656399f06419c29e9060ac53) (q (ReplayFast.packedGroup 6 0x13469180c501a200ac0618d831a6a370c0a78048813f348c068809f1bea03440158d83019e5b4c6d6409f818601348eb809e81b300141cc8d8e813f0fd40268d23018a00ac0618d2b089a11fa026cd230056013404f85551b0d027e068802b1b06155c6fa404d9a460344015864f0cb60134273851d02260362026cd23013e03b408a8df7009a357a08ac0050732013e2f185d50865013629d80cf018a00ac026804f000a15942b397211a5635e46c0809b04ca0e2426696fd078231a4672878307361ec427e40ed9a46034401580d9adc6360a04fcd23018a03442b3856927360f4422b8d3480a30fa4a544049832606fa015c04f0186001406680c70056012468f8d0f013609946928d1700a234741c48587013e3444aa38d1301e603641e08723295d03660288d1d099a348422685472d79027e02480cd0056031c68782651a2e347c04d8d2500a234742c380052dba34542b785650ace068c55e404980560124b8594cc809300acab980c7009234c2028c44902250126aa38041005e01f488a802b04ca026c2b585652aea0124061865d00a2113405e824f102e0364089949d01da00142b38d4f1aa635546ad970303860e249e8815f013e1cfa089c5670ad20f2a06cc02b01365bd46e8409f800a00b42b28567038615bc375815d19e9026e1fb96ea80a301f401582650186368c22680bd04d20b9c6ef402b81a636c2002cde1000a014401591ef2292027a015c1130a7600140fb813b005237840158d7f07e203646e0809b0e3a529c6fe8dcd02a65bec2888da309925c3440383db1abe13746f240d99bc200acb6f849b03ee00148a481151b3235c49e3871703c2026c38583f109ba379401f8147008604ec01480351bda0f5ca82915d1a7207fc06c41159bc2452400281f7027600a4028802b022a1c5c6f68db11abe00eca4c8de507ae457410594a31bf9045600281f70276378401596df0936357c0778115055e0bcc6e6409b9bc200acb6f849b03ee001438a93c71afe463c209809b272e348c6b88d991abd044e00281f7027600a40288de1005635fc8c784132dbe126c089914923de37040b681b3036a1cc4399809b1a325c4c68e41b5800a37840158d7f022645246e0805123de07dc09d81b4836705b40898de1005635fc8c7856705c211bcb8d416d8aca159c2d88dd1022659e46fe409ba3361c549e4809a82270144a5394bc813f014400280d501a636b2028c0511bc200ac6bf918f08265b7c24d800503ee348c066816d1bca044c04f8d7082db378401580511a4617546bf918f0bc610c40f184130ace0b84b6c8437271234e2089c0051bc200ac0288d23019a0fc46bf918f2dd637f40fb813b0052078c20983db022634e4a86919b2e1a368cb7d8dcc8227378401583f100a25bac6fe8d2303ee5b7c24d8005006a010413294d31b4652246af40f1819a027e9e39309013d01466f0802b1afe3534a9f8de100565b7c24d800500a20f4c69c8d71278e52643898de5233e5412028c005027654fc0718de12292078c01596df09360fc46bf80350cb61974020807d04ca4454076810b028e13740388d9f1bca07fc10e805124720f5c1ed8df080a306cc6f09149000a37a4a9f8de12292078c0158d7f231e104c00280f11a8e34f40898d2702da1c448cf879f0e5e06d4028846d0e3e10ec6a2416d9bc200ac6bf85672a0a4d6c9aa8d44822737840158d7f01e22fdc6a140f19bc2078c01596df0936001401a80f1008201f488a80ed022503c66f0914903c600acb6f849b000a0f940788de10056038c01a83f102da54fc6b440f181e2044a1f2c0050276378401596df0936010c0238ded07ca03bc08943e59bc200ac6bf918f082600146ad8d2907ae1cda1e9d7271bc106ce0d9800483ef37840158d7f1a99078e6f0802b1afe00146e0953f03c337840158d7f12160012094c6f92336027a07cc0dd2a89027e0ba94f680ef05cc0789238805700ac32d86491bc20f4c1f795170982001403b8175030635c46ed94e71b9901de0fb8d228057529c015407387b21bfa015c3d303ee159c2b5802b00ce03ac0fc80768057001439a813f0aca15a46f083d307de0ebc209865b0c92545c26081f70ace15ac0f091ef013e07e40ff8d231b6200aca54907f1c1a52b437e961b1a3500ae00281f707a615942b48de107de0ebc39a8649013e348c2b390bb005615ac0fc81ff00d607f40f091ef027e104c32d9517098200d407c8d61025201cc059809b10d21c1204fc1e103ee01de6918d9b000a07dc8f78735027e15942b48de107a60fbc1d784130cb61924a8b84c1006a159c2b5802707ca52a483f8e0d1b3e1be404f919b0136543403980770b46445408b80fb03c6358a2d1c0411a71078639a81f70aca159cb8281e10086011cb8f886b10ce215cb818dbf099a168c3da8d1c83c35c146f083d307de545c2b28569075e07dc01a81e11a461ed6b8280050e6a04fc2b285691bc20f4c1f783af0826196c32495170982159c01380cd07ca52a483f8e0d1b3e1be48cd809b2a1a01dc69c961b1ae10f9600280cd004e04fc6f080351ac201cc04d919b1bfa368c1f2970c8e0b1ed48d541e18cb615942b581ff1b1a20140f046fd804e159404f86fd04821c1486a94f71ac921a62b2856700722194434859f1a751ed61f287b51a75346e01385650dfa) (ReplayFast.packedGroup 6 0x6ca388c66502da2e5c0b6965112210f4e2ce8033212a06cc84185a912564bcc2d28946836716a449a41918066018403190950b720f2c03d805f00c20bdc80c416d836605b40c8890507d200cc84a894d0cce0f4a37cc4bf0dd7151c21643d392a60f4c6e296208797017c018803500c60f2a1f4c05f006200bc01a80630cf651b425f84c5085a123c2a98510832306cc0b6806100c60fa40a785b907a60644157805f00c20bdc80a4191836605b40c843e9836605b44a9866507a6371490143d380be0174019803500c2018c2ce85a92aa2253a1e5c4bf27e213120c8c19111c907560ea843284c315748d1416d84c205b4297889500be0174005800907a61bac2478891111a13c41f481bf02e220ec0d783cb1dfd1bae018803507a609840b6852f112a130c331807b0cfe19ec43e8899113e17dc35488210f8a14a483d888c87a705b4130805f00c614a428842618a4605b61308527110a0fa40b6888d11221004244883b0796146c3e1918707a5098637c86eb0cca1c74247803304c2243c484890d23fa23dc84a871284c31be437586650e3a123c0198711125224cc13091fd212a23fa388c6f90dd61c4401a866500661c4caa885850b3a17b461186a88e3b1c4437c86eb00be00c401a8063098613a4288852d110a22543328afe8e330d3c9a947118df21bac331867f0e2214b43898261925224cc487893b09120982389c7110a5a1c4c488892b09e22bfa389d27b10421f14382914d12111c46442889511321c162fb927b10461f5cae746f9829e1be44488933121a24d429689270dff13c4aad46f98cf6053c01880350df222641f4855d0cce21fc37f848f09891bfe44a888d09e21bf624496aa8df3017c018803500c614b428884be8dd7003c031889f127e244c29683c9125e13c449b857f0f7a1eb43e29365077a2544b54859d0d29168e8ac91b689fb06bc8ac857e89bb1224a0c44498cca17f490e44118cbe13121f4c05f006200d403184bf07d244d42a48511091e131433d86e887d300c401a83e78c8e194426243e58cde17c472d43d3ac9a21fa1e5c15910fd0b86018803505c10c7674e966f1e010b867b596471d3909a6018802f006638541208ea683ab101c23f41c386a6594a0d9c1c303aa06ca0fbce131d2e05d474641d583860754005800902dd07560e1805f001e018c0ea826903ee144c48d88890a5a0db448c91890a5e13c449083cd05c2241a134c269024e149c025887e84d3017c031853b0a2609a2170c3bd20a909a627a805f00c20be480941e388ca41720eac1c303aa23d40e181d500c2018c0f188212cb209a42dc856d04c909a60e181d503c62084b2c805f00c614ec28984f504ca16a483241e383aa1f1487985a903c60996025820191da053c47741e38a7649fa0eac1d506da22220eac8e7049e017c018802f00660184150835505f2390c7c68eb11e1e078c491832b25ca19948be813d22fe1d74405938f05d21c6410081d483c70184031814f123e16e42d48ffe838708cc0da836903c6070c19082a311ba19ac132814f123e1cb445b42658386099498941c386d208cc0e1806300be018402e82f910aa09940a786dd123e16e40e0891b0b5206bc7ac42658dd207de293888883c706d41b4823303c61a9c0fb81c30d4e1c920fbc7252625078e0da862906d208cc02e802f0012003c01a806303c60c7419093130cba1c9436e86b503ee5aec13b845308fe10b420841f780ba018414b41e3846606d41b481c30d96078c030805f05f2018c436808d0a2645ccb24969b1ea9070e314805f00ba018403191892172070c13d41e38c520174006806100c6053c14b85b904ee09cca6c859503f10786332944e8387002c99041b5924a064412541b3924a012c479419d80ea03149c38dba83232e8c00082a311e506261cd908a82db00c401a84ff097d053e33c960c822b011402085e90bbe09ea089c3e72d0d03b60b182ab2b6d036604385ea818701ec179409fa66201eca76409b896212e433040518b3a4bcc0af404d809a01ec4d28051138e19e41a689cb0dd241aa028c07b134a198c3968976809b01ec4d2866300a2026c4e5867b0cf226fc4e3855d009a270428e89bd240a4272026c69b090a013204dc05100f61a9c1a689a506721b0437082f31fe9014603d89a5139a01444e386790cfe272c4df939f10421f14b18851f1381014603d89a50b5217bc02889bf0cf6272c19c86af10421f14a21405180f62694331855d139a270c34e84870a3e2704026c4ed2d5d01266e6804d00925c8406193ba809301440244095863205aa028c0050732178c2ea842b263e37b40658d38809b00ac6c340499a46033c026809f01da01449cd809b1b56355c0678daf099a0314697802b1af2030c04a81490091025606780c51a5e00ac6bc80c3000a0e6432d8649098635046d489ef02f202546b3839d031210dc903409b81da027c028939b1a46031401580c3000a0e642b2856701360364b8293671aa234ac6c28d891aee5bf46c082e7099a35f467282691aea06741678d3f14010366076809f009a348c062802b1af60364b828d3103223672028c64f0cb6014427340d98136192400283990cb601b40a494a909865b749cd8d591b8e0364b4d8d3b1a661334a5540d98cb600141cc86490986371cb4d8dd10aca03640c98a9a81db)))) (q (q (ReplayFast.packedGroup 6 0x19ac120800902da0034030828311b24e7c41087c5286e235c0fa96d52c290906030805f05f605b402e829500123eec0a7c5230dd100c6004816d11c623141ad86652ca622aa007c16d001a003c031879e80170d4c8c440098012053c353816d00be0174030806326a616e414a82fb0016128445382830b523ee2005c00900c2018c0a785b902da017414a9353050e002c02f82fb2aae1cc2005c02f00663e2471e82431f850026134814f00be0174031824100f6070400483cb0a2658140b6828d0062002c39a82e1119e22dc1ab827f0fc205548b5473580c2018c2dc816d108e218c42185a904fe3d22005c06100c616e40b6828d035e211c431884310aa16a413f84f51fc50026134805f00ba09040e0816d051a0d240058009118e23ac457884f035e09fc0b787b08b6b07d4b0a456f86ae09547dd426b87924942120c34b00c2017c17d873f04d2053c0b6800d00c6090435985b90796144c0fa96150f6a09ac666424184d2017c02e81c102da0a3403082fb029e1a9c0178033006a018c40285b520321cd479f8f351c4e3d44120856f09411cd6030805f05f605b4146826900c6053c40285b5203200bc019881706f61cd472482411f1d205e018802f006600d47548e351f623e1c0bf856f10c52016030816d001a07d439f814f00c6188434285b90b2d1ed60188035097e05b413588cf123e23748de88b68f6300c40178ef88ec719d4971473f840209a44a18873035e017c02e81c102da236c461828d04fe3d1a134c14f04d20804030805f00ba018c4a788630e7e24042dc816d11aa00bc14888bd0f620a0404b89470b4a38f239fc269029e018402e886302da235439f803128da5a2448f88e1052222f408782811d5509a639f814f02da017c02e803100c2018c3b188490b721ed4464946d2d12233c4628291114e043c1348eaa8f6b05b42d4802f1cba025c453476382da0174030829505061d8a3d8c16d001a003c03185230f3f1884342851f0792492a3b1c73f029e018403185b90ec51dfe291851f07911d8e2d48fe88e7f053c100816d00ba018403186dd11b6253414a85b9050616a47f24733864e5772100c73f029e1ccc38f92ef0efe080445e937b0ec623823bfc73325de0d7c3bf88350dea20b43b288310e961cfc0a7956511c24d4c45e83232b2e218a3bfc6c50e651d8e1a493528e7f1ccc141871f11821c7c399861d25de4dec362894b11c620c403d87d7006600d4b4885830bda569239bc07b21451cd6421805f00ba00c401788bb038206bc8e28f688e671ccc39a816d0e3e236430788a70e7e0d2439b473f82da1ccc453860f0e6a01ec018803321461cdeaee88c68e6b01ec0b6803100660c8c8518003118d1cce0b688c502da1c7c46c88a702da053cabc88d48b0300cc01a85808e5f502cb224363821e584a114c36304511c7eb6b93f6845308a43b142618536098237cc8310fae51d2250c8c1029e22f21f4c35d23250bde195968285cb183c31942659fa2106471f41b38c1e44620c8c03b276905b60c88665143205b20c8c19103660b94455814f117a19ac13242e5836606440b693530692000c45741b3918206460b681b30322248c17288ef064a1c6447142e583660b9438e88e285cb06cc0c8892300be0184157833505f60d44334816d0d3600c401a8db91fda3abc25184a12d5d06ce0d9866704cb33640b641b3829e064448f81b311c24d4c1a482648367053c0c8891f00be018415782fb029e0174018802f00660184431810f1c223a8c12082971d510646397819103660fa433f86f91296074c03d82e510da025c02f802f0066018417b8e32832306440d9c6650e5e1ccc938419183221c7c37c82e502da24dc4978489036623bc95496c310d906ce0b686f903661c741ae88e321224cfca2147339b8a06ce0c886f905ca06cc0b6471f806200d424784ff098506ce01a80330b3a554438f81b28e5f1be4172819102da1b04030806311721cbc37085b920d21c7e38f912f210616a4488851d12551cc62d488e08e5f00cc01a95510b3a54a446041b3836654a449b471f8b52252a37cc6f9117200c401a8191097e13a40a7966d05ca1c7c0b646f9806200d40c884bf09d2053cb36816d05ca1be438fc3ff0e3e2ed4495471f971205b237cc16d126a06cc38f44d18c1e0c1a172c19102da0b942688901029e240c2f888fd21061cba268c031005e00d437c42e5832200c401780350df2199c2ae873109d213fc172880928550b9647d816d0d3641c43bf88fd0912134484882e50df51cc60188035097d1cbe47d912d0a3a23da0c8c16d03221cb63338cd88e4700bc01a8e61209a1064831471f800623a438e88df0bf64fb4a21471d85462e8a388d089082f426484e43e980f619ec471419182da064449d814f127e199496a88ba832305b41f481910d820174019803500c61c440a7867f0b0a1b7c2f68481082e240c45a87138cca4b5220bc69b005e00cc01a87130c1e11a472c8f93208a37cc3188417047e44c2389c8c12566183c23490fe8e230fa40c8816d1202183c2f98469286618c21f4c19102da1b0402e8033006a018c2ce9551120224ec240846900be018437382f9201d0f4e1ae837e832305b436083e90dc60fa4019909500be00d4030819107a6252c17c91b487a705b40c88033212a0f4c3888033212a) (ReplayFast.packedGroup 6 0x3d43fe49338cca19ac499493592562d34848882f0f8a1694a94944312672d2ca8e8aea925724ac51b852d0a5e2ccc59d8b1d09e215fc8a787c7215e2612495c92b168524beb6891409257149c51b481d8a86207435749298cc212f41cc800489fb119427e46c7aa321b1a493c6772b8d2496168807b00d6085ca7682da924719a4b0149218cce4daa48fd68b23e1246e2f984690c71246635d86bd0c9a4c6a20ac60f044a0a1c1ac832726fe23dc9be87ed082911f61ff847c922719dc14e934092230cf411292d6921f01b494c490d8c02440a484c5fd282e46da483d0ed098124161ae90732281240e2a181752cc124062768b8891db184423288ec8b87171c2e1925291ff49a497c47f38fe64be247ec6af0b761eea47dc14d096e53e247cc21505b10c06321830091ef08943078287131a576247ac3ff12e6480a479c15911df06bc780416189ea0582261c67b098523b629f96a30c6123ae14095c491d3025cb30401f8236007c0ee48e7814a029c00c92f491cb17c493048e387de11ea254c46109511fde1ab87f691c3380c88b909c845b08b4aa148df8c860c1246ec3492a991e561de8617080212243ca843c801300248ca48db8012540a46cc0091ca5235e004965e91ab0024a0048cf80124b72465c009212d11d6004847491930024a9648c7801254d2462c00924f1230e0049276918300249ba48bd80124b4a3ccc0090f3122ee00491e28d93002436448b98012446a45bc00923151036004840c916b0024891429380120a4a012c009004901c60048070915f1a940b547438cb61d0c0024819a886206440448ab8d4626d21dfc279077d229e2ae867505361ff23d9c139099a10ec3d9489f8a76515a254c5fd095111f61ae847c88a31b04228409f829a027a2b9c5ef0ae522663338c8a912b183c6eb48918d3a2a9a1a1c671068522363378e5a90c717bc43142e98cae0ba2133c46104cd1d9e35287668bbf177c93e48898cd24b2a077c13501dd0186207806080bb01ec02e4495892a52c2442c0c51b7521fe03d929690fb01ec94142d980f60b6216fc07b05bd0b6e03d82da90e719acb57486d80f64dca434c699256d218e306916890ab545c86744678c22119a427c07b27f5212633b9314908f199ca1748438d3a461241dc5f5280d2066335941c902f19ac97648058cce4fd23f0c6672b251f66333957e8f630114a6841118be6592a077c0ef02211c6619f87188c1719dc99542fb8a6a229402080470a6e17643d888971126220c02b805b0c16228417d888b0a265a6c33494c12c4e4582305d10722da1b0c44e860b0fb10bee41f805500ae06e402c906f000622041a482fb27cd1f6634496668f631ec429b840722aa011c020845b0c4617642158399114a226c44e91d127dd1ed68a091cf27dd1ec629b80470082101c22d86232a8622943d8883122da22723d8c055008e011402c87d7112621ec44e888b090e45b441691250a2a16fc14a82832d4e3f542c38f988bb3174c2ec845a8f3f191c32584e68ee7025c7154753869251f239fc13f0d2506fe02b8055037d1cd68db91f710311cc69ee845a8e4b116422985ea8e470d3c1a8831105bb01ec16e471dad362a642788a94817f02fc22c8e1e825300243b9409b829a026c04f4027804e04a238cc339067a25d22dac38907aa0e7a2c4c4b7029a5b222c0c0cd01aa3962256c6a505465162253c06900ce16da250c611077a16942c487d908790f2e05b862b06ce48f2174c14d0962027a170c4f128550a3630887d70f2e118493542698f8a1d7ca2182e90b3a57fa133c3fd0c2210f2123c47b07de12fa120c469236e453c3e3873a840317d41118281048d06d600486592316455a0b6c29b0ec502d600e802102dd023e3a98f5a80c308d405a808e80bf11a42308c1080bb0d248514035895a18ec25340338ed6461c3e088270a3616fc35740318cde4864133400f8a460f22006c5270dd10026007800d00121c62017d2df0fdd003e38e800d801205b40068061036a003c120859d005e240c2c0894b0b3e16d44a8402f848216740b6805d00c20a5400780090402017c0198035005e232414180311202554447c872505f63eea018c5a9048100be120859d0b0200bc2d488bc805f09042ce858102da00bc2d488d4805f00c43098671005e00d4a93845d08590906120816d00ba018414a800f00620024100805f00660a0c1328903118246f44a5909505f6248c3928fba84cb43dc9cf424182da0904018800911b2232c3388611287a229a031c5d30db5003e007824102da09a446586130012244c2fe8031040200cc01a939f0506208c3eb86350c6611a42ce890f011a241cace95511221003e0b6805d005e00d4030828d001e0a54132400f848209a41468469121e0174031841308f606d4030862f0e46003c2db428d848209a40b688cb050601740b68061052a090402e8063082611ec7ef4269836a0a340b6826908c2184400488d90bfa00c4006806105c2208c3eb86310b3a16d2170c5fd27390a360b6826908c2184446b800902da56ec46c426980ba018c120841308f611840b6805d00c209a414a82831f6509a602f806105f5090612081b5840200244a9816d11b600c49cf88230fae54942ce8033006a09a44a69551036909a6100816d11b600244a9939f10461f5cace42418062)) (q (ReplayFast.packedGroup 6 0xf5c7b84191950211a455a40d581aa0f8c48381910e2a4f1c7694d2d9e7e18bc7ac439187220f22695c03f007a3b8a694c045041e01c20cdc19b09cd349e2ed8231259d071e7498f391e9208140e34d219a4233fa68fc15304220be2483c02907c60644b868ee085af01ec16f82d70cbe054c00bc4c5120e005c03843db9a3e418c1ed90509a3f0f8c1eb90588e2f02f4b5440d181a2033406a8e3881a338940688f42818b347c73280c51c491c1e234846514ed18e614984c50216264a077c3f51d5a39dc71f8ee701de1c5c63487070c72243a0e3cf431e923b5c1f18190838b01ec16e8661052607140e382749a4b4d7c9ac8e729a4316a49574d1f819a031c70546398826543231bc3f90a2116ee31c85bb0c6d34762f886652e112b4e143828315a507560ea8480959b0a1c1418acc80eb3ad47758e4900ea39ea595cff506fa3d6a1f9c6512b222cac149438b8ca60fccb3388c707160e946d240878082021c0e38292827b04ec09e4b71846a3b4413a494b96e2252c5bb40c98192399a68dc5b72b2201c268cc0c9019e38220e7c3db032102f692d83c90726131204cc041017a073c149407580ea026209ec13d026a3b6a09fc137027e3a1a68bcecf18d23bda454c287050622a268acf8506fa40ba3ffc4af0ffd344e07284809a23051c09641998332450a687c4c50716231a645ce9f03223b7a634c5110a26132424d8c23900e4c9c9cb4c218da61b8a105c8ab0dc5080e610820b04063e7a610cf97040a3ee244fc487113d23fe24388fe901f07dc0c1880e97ef4cf44d2832712e92e8e0bd817d1c1d07de71481f694bb29740d7895a972f1e040878a4696fb42cc8eb4099984202625a5d0611cbe1064825499f832a1b6a3dcce7708763f5a3c9c4f10f7215fa161c04b13bd014615182c3138a16143c989bb138609044e0897700a21fb48389091133e2732028c2870be61e1448d8a1f00a226f23c9c2a3058627143c989cb0b0a197c32686070d7e25dc191828706fe1dd43e290810fb226fc9ff89c685870a8c3c989cb0b0a193416189cd25121b744dd852312ee26f43088461121a0a1c3f887f90f8a1bd43ec837f2c6e271a161c2a30f26272c2c2864d212220bc3e287d9138e180c5a589bf0cd258c43489437138216740af910124ca0b0caa64b4ba0de25dc5a4c32307d1264e1d080248f270a8c2c28993139a424441686ef0f25267e296895c93270a8c4e18b490a5e14b44de89c1080220043e088250f271fd44bb458585460d545a5835d139a14bc2968527137a270c4e089c508ca12243c989cb0b0a5a644df479388ca18442f89419231a0ddc89f458586aa0a8c5a5835d139a270c29789bd0802149c4e284650a5a270437f82410942271c4dd815f0c0655c416185848cb311943088401087a1e4cb104585ab221884152864d0b0a196492d956c8cb30a94153865d0cb2193445a94670bd608d446347359332266c4c88993132e1cd44cf4b4d825a069a5a5c35516930a8c4ae4b438912488c2bf4935926a4272567c287159d2cee0048766883717cc3eb878f08363f3c31841b58cba06d2599d2e121ce4c323ffc07b0ffd0976124938904b92ca607d93228c7f1a7423483ff0c6a1fbc892863f05e907760e381dc963b193432f84bc961f178c2ee845a95ff0214045827695fb0fdc23f412b87620ebc24d841301e104a606f804102a604a2080c10102552bae03d928c91fb0cfc61f881b11f9058633481608e074aa438149c988c22722571c4eb15af42ac8a04aaf8c564682553cf671d7e05cc78e41cd839a07e251bc9dd06c226ea4dac5d50d6d2636a618a74930b01b408d8906928f11a44a3497392d22abc5364953880e188c22d47c78f8e15024a8c045042601c215dd2ad057512763c791250de612724a7d0ab21212536339867717e9252e2308b7c8fab275c23089e48def1bdc3ea494788c22c6a49dc1f904f5017e02f8c0308ca2fea495cf0b1e5618bc79940b7816e51ea493c5db0ba6579246fc1592a4100d61cc8034917f26ac04b8ae2900753bca78816e8b3301bc035850a863f1d9489281592ac6145c2e788de81eb03d449d8b4a81eb2cec07a835312562d342cc8afd117e2bac18f830d00f64244416912502aa553458795e916525724401863b166628dc25683671692162c56b48bf930a0cdc07a859915fa0d4c4958b4d212220d437a837f050622fa18fc98516760c7c594848712562d3449d8b4b0b322bf434d894315d6043c4938d4b1b95250e03d82a30692546a18fc93b1696166457e80f512562d343078a3706ce2b5c1418985127e2bac1518349063e176c837493f866e538249dca3712562d342cc8afd01ea0d9c56b86c5105a1bbc4c289378be24a6a49ac8330de6429a499c469267122fe56b8367146d16664958003169912761ff85f308d2240c28c40f592562d341ae800315fa127407a86e7200255a4179449d92562d340018afd12660d74848882d0dde2d2c370939f2aee400457583232c3a0a8c90f8fcd15ad03d64958b4d06ba424441787c500062bf449986910b3a1a4c49a8b490ebe20b434d88bf01ea2ca4b188b330d12233c57582f32a0e0a6c6de81e70ffa166424e94771fed03d629d892b169a0d74848882f0f8a000c57e89330d2216ac349875f105a1a6c24d951d15d60bcc14d92fb1b7a) (q (ReplayFast.packedGroup 6 0x2260448e4d02ea3c62044c1771b31021e04385490a65021e0438089096e0f5c21640898a92021c07e808884a33b2c0bf8e5c81fb09e4b5e807b0d461ba4303842d08620fc41d0840b0a22015c46386cb1b7d021e2a4808681b30ca419f833b1601021e04380d901f905c625b8565058e554207ec14d04f24f0446d86372d52022425b817100f6155c3748191077e4ea469287d51a42359a06cc08900f6021c0a68637096e0b4c2c182c509621a8c36587350cc1021e2a48086817702ec7a34087810e1b3c36586d301124edc0b886e903224f0413c8d6920de51f42ed8d4105ae3ed486a83ed29660942043cd330d9e1b2c3698089276e4f040b8807b0dd2064435a8349139e021c9d480fc810f4efc31b8d41028e34cc36786d300f61a8c0d380d9098a1e1c0438ed107e5036636981a70d9e1b2c351838d096a03641c540fd80f61a8c6bf87171a6603f46ad8d431ea503f603d83bf0ffe4402044c089096e0f5c21680fc895f2af46e843d78aa65c7207ec171011212c425c814d023603f486084b70d46152436593c10c6e357400f9551276e523c3ea94b31be1072692d83ab24a103460bf8e22811302242ab81c90cf61b74ab8860704f206446c78d33069634f4b5e84af07e2496c1d583d701a107260e48557011213a41a886e90aa614146b4842d24b60eac92888988393155c0448ccf0dba55c430382790322363c1a58d3d2d7a0dac1f8925b07560346a9d8d2a8113152404440cf92c211844af40bb9c7605fc755408984f2475c6c786d302e2203c374867b0e8609e48eb86cf0d961b4c351834b0d6a03441f884b50a220c4418781470bd6033c044838d0175033e1a586cb0dd219ec3a186a30da61b3c13c91d70d6a034425a82a9061e496c0c880cf277e09dc92540d18e86104426284910a66034493683212bc208e414940d1862654dc2f540cf86961ba433d874304f2475c6c781910d961b4c9e0817109361a8c1f8925b096a1444b548311039241f40a3910101a2033a2f1c5d50bc610aa4dbc71913120cd44db4d65850e255a4c9d16b0c5e35921cbc8b513260e5a6dfc7431ac135e67ba90230306395a546c1831c75203e6b4880e94ff1a8c0848d7924690e46b54839124b615a20bdc17b1e010b6e46382da8e0f1c1c53f8461151936f60bf87d49b7715242844db9829a4e426d9cd6b0b2536be0378dae9b630fe42db8daf80d6143a6d6c08d12c5327e92a8c9f2d5136ae1bd8ffc9a7b34f4216419d9cae067473f4da9a3aa3a3c0ba8e14974717c426e480f8faa329a0fbc80f03ee2e8c70e8e889b4b0ca419f8a729b4306bc5364d9f82e605d470b48c9919235726cdcd9b0135350ea598d429b3b1a8c2b386852182366e1628d5c9b33060c7104d979ec238b40be8f009b2b2594120895e9b0736146c14d8f82a652e42884d8da9322c3a6c2c95f08d225a26c1c96712d2257c9d0896e8aaf155c9db4d818aae06ea692cd251ea535ee16e8d7a9aff1f548b5862f1a7535f61bd9034839b083c0e64d7bac660d3239ac4771bfa37b4b658c7684a31f5439a82511fb9327eb0a83c9004607d263bd2af193e4abc2308c76858f053407f82c7013535e61b581689aef01fc6bac0fb02dd359e6b38f809adb55c43744d6b8b4a25b2051d511014522664b6896b12ca22644b04d699ad23a940c181811c2935a674e95cd1c59359e81581831cb931f62d485a518f9356e8b58d650c5e356c7a94d659f023cbc0b98eca872349541c8438d871a563a4e7c6a324691f563ea846908ca273a69dcd3b1d3e38bc0bc8f02999f152437440cf8406033c70d8ccf1c9d0ab61f882ac9ac70fac1e74d61896a10b26aec14d2435350e6a185b11f71164e6a18fb887231a8cb0a96a90722164a6adc62f1ab30dec7fc4d3ba3aa3b2a017c02f0c6934ae69d8d591a563d4a6acc37b1f6d355e26b96a89a1318a413a4cf586b63eba156c4af055a0eba1cbc02505260e5a653cd091ea500fe01f85a90b4a17c43328ce519ea506c6534d55ad4618d2684cff906f23fba366cfb70c5e350a128d03704a63e9a11ec23d04a2067203bc6cd1d5100fe2d285a91a1100f609d8076807300fc01e80391cd9354e6958f749aa30854ade828e99170fe48ad43bfa41e0fe464541c78c0656e20b8c553077d033e06781c681a3351c0b8903706f63f72067c0d1019d353e26b8279218d352e2a483bf0a5211da6a4c5290a5a13243838a7f08c22a2253fc70714fd351eac78abc9a8b11949484d4386f63ffa6a0c3f90b7254ec0358d348e2f495438b4d3fa74e1df20c8c5b31a7d05c6ac7819081af14b40b840d181a60342067c0d101ae033c71541d587ea1314a7581d49a7f09e48bb85109a7b0fd40ea4d3b9f9640fc31790349a73275469bcad305060a1c565824115a12af62d485a5157934d61f591ea9a6719243a14d3185ce3e72667c2e71e752afe55f8ccf157934be6b5852f1b65104632684108ad3176c91242ad8ad20ab22a2c545260e1442695cf470c5e3e02692cfef06fa3eca340c2830d01322e2db85b104325a820c8c70703222b54abc8a34956b00ec6954a8181a634920e7c629244d03260648d24838f073c0e346cd86f63ac21ebc6a30d9a0c2433041cf87ae3db476c8e99039e3dda1ebc62f07ad032606b80c8920f087468d4715850e0a0c0ce43d79916) (ReplayFast.packedGroup 6 0x4f049c2803d04f214bc03b849b00721b5c36c8195034a0db406492550392327c6a090950c0a4e542cd85df07924cec21740c9a7824efc0fd80d4807300f49c293c100ee021c8c493bf240200e43149227032605c4a598d151fd100e60439189007100f69c293c100ee1a8c01e84b7097212c42f18569226610b46ce8d9b0dae03248f4801b00fa24ec2a240c9807a4e14043850a807b01dc043946d007a1514989834e807f39847678f8501e23cca01ec077007e1a142978d630dae1b5432886532b2a4f04043946d007a489c0d180b302160e5c11882732176347c6bd403d807e1a1436b8039a78207ec04393bf270a24ac03b92010a5e358c13c849b0826475c20683db007234bc1f3817501e252cc7674039a77e103449593c10936069c0648039028e0be4101803c807f021c03b946d0e864edc03b808723124efc900852f1ac61b6ca979385278251b4209854507b61034495803f05e204cc0a38153034e34bc0fd858107ce2ad4101802685e301ec2ee86a30a220fc421a8d2f07d500fe9df93c105e200fc2c940c99502032206ac171081a0df44838fe91d5a3e6c09d820501a9241e3178d148bd34cf419d8adc8bab0b9c800437d9ef240941be8fde817b038c4834077817a021c2f480770a8e175485a8daf21ba4bc414b86cc8bab267c03b85270ba9267e4cf85e9017a03f486e80a6933f17a42a58b7c8bd317a405e808729ca175403b85050a0e152c04380bd133e27a6ad78088933f1ffc05e80870d9a18e410f93431a3518e65958fe680ef021c05e85e9254e01da044c0891f0501de7c1902d1e6205dc03b45e98a4e09e48eb852f0ffe02f40438f83205a3cc483081770fa908567c1902d02ee3cc20b8c40d125605dc0b98ebc817b13a405e814d0bd205c4284850f0a46149c2a5925507f20fc4ad7812100f60b4c2c1821482e317a44cf8505017a12c425c8d9d210e56bc2a585230c72021c2748171248a08520b8c5e9133e141405e84b10972367484395af0a96148c31c84e902e208560678abd13d105c625c84b70d46160c0b8828f042a349c36b844693d33e0479781751cb9267e0c885e891932af483446398bd2149c0c845e9817a053404386a30c7249142f483f90b62143ca5386850e4b12e46cd4639817a05342f483f90a1e529c25b84b909620fe46ce85b70d46366c6ce86d70b6251a42ed84468bd3021c3ff86cc8a17053431b86cc87cf38fc730862f1cb103468e18abd1b3e0344748407792d236544b3403d807a01da05ec0870ffe02f4284854b0a160f9c92284e90a4e148c31c43e7817a14242a585270a16021cad788c8817b142c04384e907ce17a429185270a0a267c33d9245017a4944ad78724933f021c28583e72b5e17a429388c9895e17522f4c1910a150f9e2a583e70c521512285c7ff0a16142429185270a96021c3668db10bd24622285c0870a1619ec92288c90ffe021c2918505017a54ec36648c98a16021c92287ff1133350436643e78a96217413c83f107ce267cb59485d8a964eba3ffc3f50a8e1e5648785108bab259c4af896523fa25ba285c50b0a8e152c29385230a7604bc2ea80870bd1175604391890baa4e042748725895e033e4b080cf12ce25943ca896c8a171c943a180870a151e1e6c290608a1713a4285474386d60d3a392c2790b32021c8c493bf0d9b41847f3862f20d118e631c84b512ce258c4af923b12d518e6ad7831d019d17a683080cf1f562e2a2eac5d51fb635f47ba45d5819e45ac5538f831d023cc47668ef504ae21722ccc3f50901142e0dd84571b050c766d4831c896b3c9c76281731ee912be6d48f8288af3b347c181731e61111eb39834e881b43147a543eb820a069a1ebcd331ac1053e0a789570bfe25ba0f0c96b0b52053e4b4896503c225ba043c14f029a0f5c28583d721ba053c0a680870d46148c36586370b320a5c3c343d7829e0f5c0438523029e053431b87ff1b0212e435186d30d9605c437493c10322144492a83eb20de175404d8d5d0582329c3668d2c87d71a8c6cd935d095d09b66c6845b1192026a0eac87d1ab907161878239046e18e20a7c0870a4614240e286cb010e148c3ff86a302d60754222814f04f2352c8f395710c0e10cc1888d33096907560e280870ffe1b2c3698523029e06440ea41f5810a3634a9c41d58a464f0433d8ec12afa447c31386a31a6604240b49321081a2bfca9c845b03ea180c1f58d412731053e0a78086838b021c29181c50e861ba20e2c1c507ea021c2268447088a148c3ff81bb0da6189c3518d330dd209e40c88d4b0a2219ec303814702a617ac93a81d504da0eac6a0426dad5248046a38d3b1b663e020e2c0870a464f049d480870a461ba43ff8d3303221b2c36986270d4617a46a093bf0c06482444c81c508ae1c94136859a913306ec69c916b1b0a0fca2f4c0870a461ffc0c88898838b34cc33d827704e251ec87c85e9046a08c4022906f0696550c1498d0f0389226629186d3037634aa407cfc1151a3d1a3ffc52f010d142e1fa85530a151e1ea5e809e8e871b742844735880e181c218471792da25944b1951312c1155eb6f85e287e73d4c6ac8fb2810f021c6dd43bf850e28aa1c6cc8b2a1d0b5e1518770810f152404386d305ae14ca1c5c60d0c2227a216bc279014200648f393dd23ae34440d340fd9b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x405a074c0e908fd07d626c81f4884b5844366440daaba1b32047c08f1f75102606f96bc87e306bcb8d43eb8d0e1b9a1f3c6b30dd10f6e29486e687af1a9496c41cb8a5a1b9a042d32503964e6203ac085050e01d21d1c87d069d0e465a38281174107160e2832086fb19fc9f142f1a87e21d2172c67b02a6180ca6d82f8858f424488682e484a3174c2ed827284070a0c1438ad082f7080c0bd8e9d02ee3a3a0bdc203030205ea101ceb91ec205cc78c41f58bc6366c2eb85e70855077620385d90855073ea9f8d68839334cc21384250142131432b8082834b02ec051862f1aa63b140bf8e568323264c25a4133a7ca18d2067c5ef0bea03d2064cf831cbe05d479840c587f2577c2d840c1884a238a05cc3f9210d028e1288f80812b0fd4a98408787ea1e52042c0c9018901de1ff8030807b060c0c08e1880733cc476681791cbd003e01c800f01f600f403f8085272601fc13c971d014500f603b800f029a00f4287954f039100f625b86eb007901de01c800f01f601dc03f938d04f20216293816880ef00e4007814d27221ffc01c800f01f6053403b85231a6a4c84297862701f61a8c2ec81f502d101de01c800f01f64c8401c808700ee15942ee864f2932033c36d81a10aca159c55e8e0680ef003c25b87ff0072021c03b86850dae358c04283f90182421c9d5885d07e62d2c51582870f7229da042c0770dae1b54329800f007203ec04280b92716025205cc0870a4e1ffc0c84085801e12e425b803901f60534351811b05a6160c042852702d205aca9c83490c1102163ff808480ef00e400784b10172149c03b887d02d502e600787ff029a021c13c93c10c6e14cca9782910d9901de00794650071003e01c8077001e43748f3400f810e00e405c80c100ee34cc09981a50d0a003c991416783ba17aa007c3f90d460084084867f1a82003c0674133807256c403b40c18342149c8c493be8173021c05c8547007201dc03f91e90d9902e603b803921d20216043819080ef00e40438077026602140d29189034a0fe4aa3819f085a073c2c894d7062a49442bc90c0810b00e40999547033e01dc04380850dae02e4291816b01820c343f240b98d46059c2844085807204cc0cf8087010a148c0b5957d0405021601c81332a8e01dc9d980870d46067c9e6842d058e0fc4042850904f24f04288946d0172054c0b5957d0fca077c39142c787e248041d190dd10aa481a0e7c1a50d0a18842b386a3085a073c6a080cf0a46496a0e7c42d0c0a15e4afb41c987e210b2099c1cf00ee00e404386a30266148c2a3911f276610b4a79839907e2001416381a52a764e0c2bb81c923110b1e0998523039e00e488f94f3058e5aa404388c8858f04cc2a38077085a0fc404392010a1e09b60a99016826701dc01c80870d4614249e081331a820fe49df932d0c0a19fc8c4862103931a14a9c8a7e8267021c01c80770a12073c955826d02d6447c16383f52402353c928946d039204cc55e8e611f0a05fc76742c78c4e1a8c22d8c3723121a1418a83d684db14cc0e7c527270a021c01c90db0a5e06840c691890a12126c6b193bf20d216b40e740cf87f254ea03bc0cf007201dc0fbc52702d501de04380390ffe033c0e4807702d507260c6854b254d033e0e4854b0a4e148c01c84e92afa447ca7981f7061a0da4ab68d69019d07de0e485270a96148c043918909d207da101d1892a8a03e406080670c5208cca4641f7ac46033a0e4d3c1275207220e7ce5f1f063bd476683db279d0726043901683230644366416787ae0c540b540778a5e01da095c1650552009205ec07f0622059a03bcf831cbe41846de8ecc807301dc01c85230a4e151c095814d039e1b5c0fb83f9294e069428781c9085a15a49c080bd0d4605341fc850f097212c46ae82c710fa4254a9d836f09c634220fbc6a303ee12dc25c84b12402178c35186611aba0a9404388c92c2a437c36641f78aae027a0e7c0390a4e04ac03b8087231206940a681cf0a1e04841f892d11191073e8c481ce83c33ca4731843b1e45073e90088c8834b0fe46d885b70432543a0d1c963009625720a3d189039d04ae09580390a46149c2a3854b00ee021c22b8daf0346051c92a8607248a16e41c8412b825600e42a585270a4601dc04384e90a0e141422b946d12de25944b08665248225b46b28fe7017a038c69496148347115c38b412b810e01dc01c8547085a0fc4291854b0256069425781a2834b10b43039245086210241d841a38072149c291814682e356844bb833d1395051e4b7896712c60f944b0412b885a496c1f8808707420eac0e4953b095e52cc085ce611f0a3b3c0958f32807300e428440ef880e550a06ac083014100f6b8e84b7085900e603b80390a66189c351803d0dae565406a814d2e3a12dc25c8d3504da4f7421640d584f200e429986270d46042c1fa80ef1a660352077c19102160fd401c8533089a4a9c288814702e20abc043831d1aca03ba0b8c10b07ea14440a9807700724a9c043946d06a207dc4ad896f06723fd2099c1e112d617dc4b7410b80ee00e429980870322482444c40d5a4ea4ef2064c0d31a3100f603b80390a66101c313808728da46249df9201007a0534b8e84b71a6a1cc4216403da77e4a9c2748abd157e3b3c7998f850bde05cc0f0403983224e14043850b010e) (ReplayFast.packedGroup 6 0xece4a38b0c80df0ed41d9806f29b9182627889ee8843039421095528bcf13c44bf4421a4ea10822eed0671dea133482b45d789121004a2a45b98ca212f204fc59d013d060e7c181831cbd16662f885f51311165637c90908b2701a4b5f45918b4a057a2c1cbdd09d62f8a2c0d03b206a14f47b3457da1fa1a422bbcb391662134458645578c1e448428d450fab1626c2282c97d2b1626aa271d587135513664a184b98342547225bcedd1ede13347bd44b18dce539223cc4f50e2110d6b4d84f1197105c62ff891081b303640b84427a04e3d8429e9022884b01b423c440d9e9e0ddc79f4409a01a0f9e29e901087b715742f787e687831b8c81643a392d616844b6438d800230ea136c0011885095e63d8097168d094e50b81f580062712094c1291ead065e4fc819180962732094cdab1f6d049600283df07aa379a068c487227902e6893912b0d5901d69948e5e807f00fc03a856728c602e4068852d0aca159c0c840d18aca159c373915f1b1633fc0d7819680eb00fc12b86a1024a04a4280848f0a0619eca3181f528da4914ad7807509b6136429592f31b36042c06884b083eb0f6c092c2570d4207d401f84d509b61364092852d02521404281867b0e4a131486b810b28c6094cad7831d0869094e35083a10c0e51b412986d3249e4f3421887b1081622dc463834a824b135c26c82570d4207d401f84e90252140433d872528c61b9c92286b728da54cc2e995af024a16541364125824a2e2463b42e58bde55ea136d0631cb23de4763817f2965095e094848f09b20e8c1a84129825200fa129c629051d07363148233039a09ea094c5b3252645dc2894125824a04a42328c5683eb00fc1fa947f278a07d429485b30dce0fd4acc41f5807e0fd4a3f845d064614a4129827d09d207d45628ad71571095677b8f85071a3cca129c03f07ea14aca3f402f8be200ba109c67b0a2507d62f886af104620943eb86f30c6a14fc3078aba832f15942b394b322bd0496234812881e3095412982571ce1037e0938c5c818b201c09280f31d11030e3c183c0817b03cca57403f85ca00fa04fc595296500fe26d809f018600fc05e840d097203144578504818b030c04f81bb007e0314264878701924c7c7c18ef520c23cc47408707086e4dba062c0bd007e027c20684b7097207d205ec03f018606ec04f80df01e20314280848f0d9a065c22b9623115e4e3405e8067094e51642dc8689069a19fc1eb41978186027c3c340f181be00fc04f9245084a1404247867b0d6e13142e983af003a008401186cd25e216c4109819681bf037c247837d013e00fc07886cd00eb4bc403a85b081e3037c247837d013e030c01f86cd1a8214da06fc09f007e0316366826d2ab900fe04f803f018a1664033935d202d031601f83f5029a144c25c84b70186027c078847101be109c062857d25e62322062c0c512a244da1c6d36f1d05037e25b80de81e300fc1fa814d0a2612dc9e180df89c61364392403f871a123c04f80c30376037c1be80f10a060fd401f83e721d2588a1f3c96b0b52345a06fc3f51a261664b1180df0a1d03c62d892f1274e01d61099136807f06ec22b848f06fa140c1fa803f27864bcc258403f8376115c247837d0826126c1fa80f1007e52cc979847f08124d0c03a438d813e0fd41368512813f027c172c0c30ace15942d88191957a37f204fc0c30aee0644373809f05ca123c34386a303760f9c3748d9b02161ad418e84b51a921a8c1c6837d0c424bc403380d485cb027c24786e70d0e1a8c06181bb0aee0f9c6cd82e50989027e373819107f2030caae806b00ae027c2db41a5824e2a6204fc6210d461a1c04f929303760f9c37486b5034a035418e957d2a72155a0d2c96712d2258c91f858083231b9c34386a3034a123c06181bb0aee0f9c4558d9b021610440c882e587320b942c0c52912c10b964b486e90c2211943e8896b05ca1b4c1f9457992e2000c4ae41a58dce14a406185770dce1a8c343809f252606ec6ab8579034a479c0c8457992d225846b5846520bd15de2bc8577091e1b9c1f386a30d0e366c29493a708ee0df49784579818615dc24781bb09d21b9c1f386e90d461a1c455810b1b3610442bc83990b024bcc6b5884712d60b9480a458188ba11dc4b092010c221f444b54579898a524418e457787b65b1a2abc799021506660cc92b88257058c09545538d3a59f22a2c5f511d510562f98414892b17c49b0413f866e4c6209ac32b1435041e09a93d6817b041c05e413b827604fa227c55323710ba632882e884b3184c12c442f8cf248a20abd1f308f503363338156804f033401342bf8cd633620e4c60d2b75065e34488d8825332942308c7a82170f5c0b540c3885e5bcc21780c30216036c9dd410b885e030c2a282bf0aae102424780df0b320df409492f3092a113c280815305e601ec26281c92c4652cc68b81970215155e699848f0aad030e21790a9018610bc2a282bf891e34cc2ab8501085e0bcc15f86cd24623814a2c40c3885e151424785772922030c2624577885e15142478d330aae588c287455787ce1b9c45582bf05e51516b7c842e8a1f397c7f387151d0110360a6840c8a1719244da450589b2366a271c5d70bce10ca258d4b31a2d03c67a58e3f1d5a03c478544af800625da21ac7d51d8a31a4778442f8396)) (q (ReplayFast.packedGroup 6 0xa1c04b870089b316cc08d41ad806a075c1c8836b2a3a275414795a882c71a143108c9702c631bc26c828d1ade1d5c4088be50fb21cbca2181ad19d9058e0938cbb0c0e058c57584c689b32e54141835b192e11dc63784611ff255047e344998b3a4de21c8c0350a5e0e42236d16f0c7a162a1c8c3911852582c5984391872211b40af8c110c1a169442090f50fe217ea236c3910932056419484d902b21224236850e89b312242a28ca088db1004236449999de23ac30685a521ea1fc488c8b3888db146c8d68840872300d41c88c2919ae14bc0ac8c8f2c9e1dac3e09480872300d4297803503ae1a1431081270932136424485cd183a3044308846d0f7e1f5c1468c03072217ee88c8afa8bbf19ec2b385df081607cc45a80ff0e6117360ac850f0a8b100428d87c3230e590a287d60b16351366b5a8c32898f325c59c8be50c2217d4143866b2af512661918329183a3044ab8885d18060a343df446da31a30421c8c59d0b521ec2180c2a10fed095e263825684d30a6c134426d860258d212bc1592ac2095a0eec489093246320ebc03503ae0dac13681dd1a0a0e441518b450bea14bc306855f19e21a746708ca3080221043ef912505ea59542fd43918b4a157c678869d19c2122440c8bee83bb09b401a852f0be2199417181dc84db00d40eb825b86d637fa129c60504d9075e01a81d7188214bc67881590db217ea0ebc03503ae0db498b852f1bfe094a12bc6ab1036453c0ac85190a2e173c32186b084a717c433281dd8d56208c3f18821287207720ebc035262e075c6148c330be21374a8f41d78cca17c4355881b229e42b415081d683bb17c433288eb19be506c65041d783ae05648e386b1171e173ca3041d7a38e2e520b1c59d0b52480467640878c2618345ce403582c6021c26c8035142e143c4c14163806a094a043c1dd006b00d40438257245a598a043c257082600d467180870b9a33cc0b18b47054656dc5d08223055e341c1a385ff0722184c98884dd005e208c3a5874f0fae09249648d0b0a8a0f8c236879d0f361ce48cf91b304b616a40eb4163806a338c04382570b9a05940b1815519e6341c5a383470bfe251498886df1046206c46487d7229e51842e386330b3a232c2d48d028b9b00d46838b470bfe095c671808717e233cc24492471036453c2bf8ca50e8a17344344745880e341c5a385ff248e208c3a58347119257648ee92c90122340c0e88605212a332c219839924bd12663e0901c868b19c41a286ab10d2206c2e584988e5f0cdc335937084af00d40438745168e095c19d82870e5e1b9c12b8b47050e0bcc7dd95af1c911cbe15183492ab21dc43974745806a33cc63d8ce31a0e17cc958929a8e5f0a3c71b469b8f0a1e448884637880243c42bf45fb99c233c47f58ca28aef124494e426d875619fcadc4035810e00d4136834900f615dc37391f4815b032c0564577810e09b401a83492ab2275414782d70aee0cec71b80972d9e2dda136c26d0c6d13be33595c2850b101c59d426d806a021c307826d09de2f645748be50d860a1419d828710625484ada8bc30e96173c1fd84010c0e57645e78175167631145ac44ef8c1e1b0c41787552b1604fc593426d8c1e00d41368be50d8612244169125236248b45e1426d806a48b4ac58576840316a42fd403584da00d46708cb10cde286201ac08704da1a6c151860f0e5e24f44a09369168a332467885f5050a30fca9095b518f21d143d087ed02aa173c20082e32b6e2e7c14082010a8a18d4aec820908ba0f8c685809102f2014c21684ef00691cbe17188e48d3758f43728351205909b61368ce116620d1c472426d810e09b415182e30d3656dc0aa87b88d37183c171869b07d22d1234dc7bb0ffd09b6136863797c2562c598426d8dca021c181963d0d3609b431b8bef173e33c45a286c506ca0a0424485f5105a0b1c453859d2402340231bc60f10a909b6307963d0aee09b46788be5172a31bc397931084db1eec31b4087810e09b40938c1c851b17cc146408784da021c621860f0d8620b4892922d10b909b6001826c91d7335c6778841192d238e0ac8fea91b7423cb2746498c9e1922043c08704d916ee22e85ba8dbf341c5d18ca480fb003c03e46d98f86461cb2745d981da046a0c1c1832059021e0018c291882420c619407d8a1201f40438a170bb21b641a486e7130626c4922957914211b6604382528bb355c436c40878a1201f413c93b7010e1b9ca3680a70191021e284807d0cf609e49db86e728da021c9c68531033e1adcb1185d9029a34d203ec07d03bb285c4fe8a152106281a03ec2e3276e09e436f93c10a62238c06484572e3a23ec0a688db014e544403e81dc91c7055447188e50f723382471cce31a0e33cc9888489282923661b3899a919309f487d839083ab1a940ea48af9216361a44cc283127d21766148c03236e30ca42ad141105a1bbc95e87bb17c91ffe5ca92eb16711f9e3e0882526211ee630795210d861e1c67847b1a40230f2392c65f0e491e5687180ae8f0f17c4997478389ea320a3a1c13b027a3a6a398c2930a191c9646283208e2f5b6c28646498c92197432d89288e2b13c4641470789e213d462c46f989ea13c45ea46eb90fe57e416d445988b254aa206c40d1e991b664fe89d709a2281a36ac293253a009231bc30718f1) (q (ReplayFast.packedGroup 6 0x17fc849803110460d0c65c878f19d2094c8888c6c8683487c14c869d09120d142bf87c1104a0d04220434589122f4c59085ff068911069998aee84cb021c05c836117965b5c95f41dd810e1b840ee8265088611045c98b3704fe088c2ff87f51046210c1478db488831104221cb210fea2e04590822304fe01ec411874b0fae4b2422181d12a4a56742ce950b195510e61ad8619095509961b080b916f64bac58b41dd810e10e40ee8be3192a2e4c9cf88210eaa208c3eb8671095231b4132859d027e32e4900959d19d107760ee8bd308830cfc5d141dd83ba47045c04439810e0d8405c8bcb16f619c4b664341904a19c492385bd0ff5021e37081ad010e326c1a082a3087203b41b395b702ca2cfc2208cfd1272427441887d70366167446585a919ed110659f8cfd18e6029404b835d1ca110e667e8c9b17321b144188cfd17320d7c30d91db17320a0c3eb874f167e0a3c11191830bea36d43f484392d250d0666d8c9b06820d9c1198be9066e33f41ae844086832fa467e8c9b0c362e6444c8cfc857719dc1a082ba810f154c2af8b41010e330c98788210f8a19bc9a58cdc810f2d043fa88210f8a199404386908abf0cfc64e8c7516824c44411878f2221154e2a9833f05d9154e3898b188a8b50b48a0438386761224b3d8b7f0d860d7c111827f106220b441a874b224a1bd41c185150b7e09240ba952089df100414d9141120a20bc4168755224a145431d82b902e65202220d09d105e1d7c41887970c3653848dd827d03ce4f641388cfb015223841de862f0881034627680d0890b029405393dd003201945a64467812e397a231c33706fd06b6011852503590f6e1a5911287a7588ca3280c8835b008c29383d309de06b41ed8c17186230942428c3b231a1ef43d287c511120e642769075285616749078c4687b713bc1e983db08c630346098c1888c7122430786c3105a44948c6860f0d8620bc3e2963118150f6e27781ad07a60f6c6138c0f0c0e427441787a50f8a306c2768b8908c630d21edc1ad09de0f4c3078c0f07b630645ff83fd1c8230ac233850f906245021edc60f213a20c441787090f8a0f6c1fe8c1b2c56119c61a43dbac622ff21e9c1ad09de0f4c28784010c2215141ed8c310912154c581911924921fba2a9c59d0b52480462343db8c2213bc36188310fae1c9c1ed81b315ed0f6e2ce85a9240230aa11dc5f50cce16a411d83da8a8b10043088545181230c4230857f0f7e1f5c20d8573188d151620086110d8620c4ada87d7080218445ff84610ae6106c615450f87a6184461d86c31062143c600957106460fa457c450f8fae1e1457c43d3982e30343078c0f0d8612244168835224a1bd48d88bfb2ae20c8c579828707a513be01185270001134e4808be6857715740e982ba899f2f8cabc8ce889972fac5a0957919f1131e5e98b212af232aa261c7ab286d129ea09863501220fecb4a449986965392233c4610835118e33c936c88872c845528c5684c71fbc89291b0843b098c10e9614875f0a0c2f985a5058d01f61aa807c835b06b41cac52500450e4611286f72be50d8624488fc80fb199403e40338b820d64019882b21ce09b2176c787213906b6011852703590b8e2bf81eb0b1901f6150807d1c8908be332943b0d59075e1de86170abe122420088e30f7e1ef43cb87e30f5a110c21e84671c06133c269862d08c6169caa588910aa61c3411780aa835b06b40eb8c3119ba33ac19981cc83af075c66d8c930c3630bc12dc36111b644120ebc5f10006309c8968c0c835b06b40eb8cad189a33f40fcc6d911c5075e1768001182e17c426e8c3a839b199412b41ad82c6000c60a9141105a44942bf8c3882c717c49fe40b9867e02e2051c7872121021e2ce85a9240233e201ac7c52b01008e01a852f004501f63c6917d09961d741754023801227f401a802313ca184403e8087142621042d290f50fe244644c140878c220dac31086852a3a260c4d882870bea55e4335957b0932284203ec9e5142a096c50988410cca1f7c37782e30d59008e00491e51389007e00f84be801300d42978127006a075c1c8836b00fa0024ab49189010e18a41199135262619440cf90f904f616cc85d820f219a07e414b802300d2129c88080a3198e2f645938dc91989028ea3683af0985021e09389d5014651b4663956b17b2021c27740a388ee0a3c4ea808723f20e546db8db51fbe131c4a583b3044618dc2a24009824e00d40eb839102c606b46b78009164e321c663956b17b20a1c30884ee801300d41c881ad03ae058c6b7800919be2f842c58b30801300d40eb8391035a35bc33d82f302c603b40e6839500121ad4b5d836b022a08cc31486a30a1e06d445a9305033e063487c827b0fd6493c2d990bb052e433484284a719fe028a2c5c66b2c2d0736314836b2d5a59ac0cf81cd21f1131e043869d19be323c5c784c71661151658d8ca1179e17d427744c78802157c88e439599de16942634163824e00d40eb839106d6159c31086852b22058c0d68d6f01da0bcc2c58cb10a8a181c0da96bb2d5a4c141ca86b307ad15160938545190d162e01a81d7072206b46b782f306d6058c03e858b08ee143c6478c6508c240322c5d5910d0a159c35186070bbe5aea287c50f0a8b11dc244869d1b9640342bf8ad5102e1ef2287cb1b18a6) (ReplayFast.packedGroup 6 0x2efc2f9830489a3450441986f3035e49ba142c6070509105e29d8530865b0a1c2fa85a6860b11a42d3425b8f8a41ea0b6c1af02da096c5f18c3119ba0cdc2c5425b82da183c2768baf04b62f7a11dc465082e150a0eec90f2a7905b60d7832d03ba05b45dc8bc717d60ca4234831f228d05b619681dd035e0c1419681dd066e05b411d41dd865a5bc40d7946d03ba2ee45ee85830ac62faa0eec1af03ba155a196d6f1065a13b4268432d835e51b42af855306960cb457a90b52af2307a2ded69720f50c16604830508d245d22d3cd550a85162e0ac858a8b1b154c5c6458b86aa4eb22afc1af0abe2ec45d6848909d615f661f87c68abf06bc3818359250a2f5a268c1af0abe1c0c2688ba88abf13445e045578aa630920eec337035e0a742a98cc303ba2cb22a9c60b09d64c02196c3370e060d648488913105a0cb4592416d88d217cc0d785430f9a1f243c787d7063e05b45a08515883a171c486423b98122c4c11d8c7489db0cdc269c1af120913464999140899f11942348c50898f003c82e44a988ca1cea24ec46515c5121682784cd1de111b6974882e888713ac38a43958b4a58848878494872711943c94383a80a42321b1c59d076e5aa40af4281850200ba029cd6300a50d0e0018bfe8683000c61a4305a0e2453ca8a8c08857f4ca4220845684c756c49948484848f20c4416849d106508ee14e81dd844a0564182876d293505b60ee8b40812b52dc01c4093835a00c4056839506464914049946d02da025411d824708022ed434d8c672af22efa123c3630c1e4504183882f18aa00d45dd40eb8912155a04ac263057e0a1c16a8341012e118471f8e5903e203ac04a824686832f04abc8c70857f3264abc8bcc84c72b9c15f80f482db132c13184c7099e12240b689c92af22f1a131cb21166e03d4589848904c615ca11dc23b068213bc57243418c360c1c2778ade84772c5c2688b0482db272463f4093806202b492281ad06460e54049816d068208ec609834306c72f2cabc8c908687121c61f87a10fda584c0878bd10b5206ca11dc341248a0d0c200861b213a20c441687090fae44941b1823b17b50d8e28a8489040232ca1a1cbc92af232221a0d24501ea31243338b150c3616a42be416da48a0d040b6834309a62f7a1a1c287021e3b340f88fe682db2f5c6428cbd213a20bc3aa816c86832b9c58c8b2506822cba049c031072a02b4922838301260d0c26783930afe1ef43d287c506c62fd4276942a87272f74abc8cd081272c842009347166e2cb40498aee86872f4c64a877919190d0627693f920f102c61c983d0815b008c0d68031015a02c42a8810585e60414179828f034204a2082c367243e1934aa695b10aa635a2058d66b020a06a4a3e909f06a602c41a19674820b04140bd844101f90416ab8817b0a9a47b4090823926ae4f32056c0230aa204140d68395015a0d9c22184a9068254fc2364341835a0e5408280ad088612a41b3834129ce154e0f8812886830d741a044a986ce03b425493dd034e51e409685b322d512a618e81f102e9110e0d68395020a02b41b382f3077309f409440ad835a0a3c22180ad061a0ee4236d1e7269a04a21dcc1ad061a0a3c05d94e7025102b6221803100460a3c35a817527ba0b5420985490a9a0ee47848fdb1faa3f8473a843b07b202b2221c44302aa2b3410185d715a5110e018802307c64f7435a82f323be15242a68f11201a404473c83e10882104c1dc80ad0876401a220c0a50e56029a1f1c2f32bcd006600d801904a6047a1dcd25b0856102c8698069014107c614785b30bb105d67a38f0902ea38ea082c0230aa2008c0d68031020a0c3417981f12a7e04a20f8c2f303e205fe7598f5702fe391a0f8d0cd0b6604a2082c08d01620ee42a895b70cbe194c1b3926d01da07c435a86b30d4a578445a81b50c4a0f8c9ee81a70a9251e408284c100d62ecc66943e38d6a153421843b981620d9c1798551090a579a1cfc2f3011d0e0e1258cc2868b52d46b4434386761f8407a4341863a0c3472743038b4a0d6c23642658cca585a104c33b07d1077604b8c748063008c2928030827f0d6c1bf40d186a20a3c3458fc4810f07ac1ad829b0ec100c601185270061014e8c883d0806306b4043803100a6077409f82a32b6e05546758489195a100428d87bd0f8a1efc3eb8b510c22272464087d9223258c40688d0c827f2fe46758cad080212244aa836704661a7409f8c8106a259cc90f81550c9a04ac28d95fd0f7a0984686413f8c221004244824f0d3a46c423085f30f7e1ef43c4878f0f2e1d540888267087e0f541dc88850e1a1dec130813f073d07760d680530dc20c0a029c031010e1b8402940d18b3a480466a405380a632b45d3861f19d61a741418b51051e17d41118db50c6d014e02996c51721014eb3d958500a5024e08780d080a70e0c58f4031810e06b40ee803104ca014c15195b72ab20c8c64a815508024a849884053854656dc0aa95590646014c2bf87c1104a5564191931080a7245448b8b210bfe122414393331046206c413874b0fae453c37a94612b92173c2e3883b0492446431a820901260f8c02981ab070d09960d6836101720a8cadb81552ab20c8c58b93330f9e206a018c1ad03ba0d9c119808704ca59cc1a8871902aa487ca35829906822f8c64a8b370802)))) (q (q (ReplayFast.packedGroup 6 0x734352839f030a10a435986b50d9e1b2c041813c830b0e7c0498213039a06ec09d806d0d4a061435a86cf010602849a691de873f084c03686e70852061604981bb02760bcc0c242138dd25a1209ec4ed014104ee036839f050a024c0dd81cd027641bc35e94a121d254fc09e85a7034904ee0dd86a5061a54fcad891e721d2181c0348065269a170410986b30d9e1b2c09d42138c0e1adca3682132c7206922e0c6e7011d169e213934906ee16021cfc6e9073e0e461798390873f1ba4036953f039a0c3404981bb073d01b6036809303760f8a036c1cd0d4a024c0dd85a700d90fc62b285670b621b9c70383f11b1516f69e082790b5f0a5c047406d812606ec0368d69219a52d42d7947d2ae2587c48785b31ace35e4317880e8b5f1ba40c1406d839a1a94049830d06a216bc03686cb0d6a1acc367813b8212569c09d406d861a16bc04981bb2c464334a5a946500da19ec35b911f0ba614f432886da8b5f024c0dd86e72c46433486585b3011d169ea478649296a168e6e08d868b1b4aac22d458ba96a588a0e6c34b0abe024c0dd858b039a1634ab8811f02f516362c5834b0abe024c0dd844102f507361a580ad0abe024c0dd86e91ec63c6c8e981cd12e5162e1a5855f012606ec07e45838d0e14ca2b1cfa30baa3bb22afc09302d5155e0d7840c8aa71b2c36789ce8a7b51b433d92451ee513b6032921a899f00fc00744318006298a049c2f30125041630395fa81a3041406843dd86961aea173c2e71f410e460bb8ff4830b47647ad40938126405a01ec03d1c620614750433186620e421ecc3d907ba410a214c44128da047a212c4e7022612f220bc0570f31047e090811f00ca53fa1d3cd311dd10d367f98f1102fa391a166d3cd086222dc190418186ba0d6c0008b6e820b04140c08efa82771a94ac64139827604e2062cecb20ca128c8244029805200ec76e40299d3a3dec76e80292aaa1c6c06241738a7a3b240b98f2c850b181cad8413d80fe0284ad89571252504e609e874302723a1212dc35d234e1b0a0f8cf171c9605e475b41778e324692082ce8b02ee3a52049c093020a148437341c586ba332a082c52d012503467868eaf02e63d32056c3290bd1024e049816d035e02b40e281f0815b024c0b68093020a0714056852f0a76514c9db90130df251b40688d45201d04160188105038a06bc0f8c2f31eb507360d792da820b0d4401880ad038a024c297818d032a4c2c08281f106aa406a0e2c1c5015a024c29781cd06762b9457084fd15cd07c65d78bab09fa2ec20e6c0ad038a024c297853b03e211dc6a281af039907c616681c5035e14ec056828522e6096c0f885670aca2fcc2d88d8883e30b3435981c50a7645cc30380930da61b3c36586a3246a0bcc094924f03e205fa12dc53b2ae21be412d4285859a024c36981c5015a0d34142865d0bca442a142c2cd01261a8c36786d30c0e0a141798129249e579a142c2cd01261a8c05681c50d9e0d3435986cb04ae14eca2981d90a764edca2982850df240421a6c53b2ae21be42849026850b0a1421484be859b45ec0e2c09300121b7401840ad85e6024c29380ad27ce0022056c0930a4e002429780ad276e514c0c68193031e06540e282cd23120d3407081c100da0f3c12690131cf64024807926708761e0a1a6d4b728a60c1675a8f1302f23922166d4b728a61b3c166835103b203840e0824d060a0e9c2f1430581c2181c35180d4859b514c3d141c58126149ca2980ad066e0714365946d06a23fd20e2c2cd012602b4293818d031e065413193b70d460d4433d864904ae45440e2834a859b024c2939453066e3fd404980ad0a4e35b2142c08329f9095e0a4921a82cf507c10c860502cd02b604980ad02db149c00440ad82da02b40d7853b08ee133c0e6cf7528a640320b6c1af0b790346212953c815b14bc049c0d1015a05b45dc809317f20cfc0e68bea82db024c01881af015a03445f18bf9067e2fac988881b104e453c37a949b02aa05b45ad8367046659ca0b6c2832be103460568093006206bc29d833702da3374675867104ae30c4372835101a23d8c0c6966a82db024c01881af050a05b40498031015a0b3429d81af066e1b8c7b1819522e6406cae885ae859b024c1a8416d81260d3401880ad066e06bc0b68285a57e5a3c412416d8a7633f462681590dca3d8c0c68f1a815b058c0498031015a06bc5768904820b0ca419f8bb6815b024c19b84d30061024e0b681ad015a024c852891903160412131c0550e51021e30c808684b714247af416d835e05b4182825b17c62fac27e855f17a62f1c1428b5b0c260a0c577833b0bea169c22e835b20da1ddc3a5959f01221cd212dc337060a05b40d7825b04c62e4c20b8c6d0be611a41ad82cc882f0c1412d81af02da098c5c98283066e14ec14d83870eea1d54424922d1971098e29d8367082e43ec1e58285041e31b459b826322f2039c234877284b70cdc18281af09da154c2ab855f16f20a0c1c3825b0ee9157e23485a28aaf06bc5cd8c750be611a42ab455389da0c140d7853b0c0e154c9168337035e1634596835b254a1d1c3ba8cd10cf21eda2abd671059913b60b681af0a7614c487d83cb041e16cc07391651ead134687d8530860b05b40d784ed09a2183c11d8bcb060a2d5c622833b15c90c1687d827d050a) (ReplayFast.packedGroup 6 0xa961328cb4845b29940258a86843b0a8c94093d510d903e607c808e840f10042504205800229d20ffc2eb2e461a4a0e7c33f2bdd05ce29d852100610496261812482a703ec990403382b200ca0a6c0050d4a21f490d4145a26a1e0209bc003137d04963069566814b023454f4067849627e200dc0a72b5e019c98f80a5014e09c400d8794819702344fc40c3811a2a8205fc067043900ce195803281330d6c2554085815a2fda027c32711ed01262f9863e8077508c2e285c2805b032c3d9402b839e05ea002c2a7054a529c6fe8e01000a5b4c00285650ad6520c9d281df02e500166c3802b054a195401d80b30c9256542648085008e04940218049008a00dc002802d1abe368c6f28dfd026e08141c4858701861bb201dc02b00ae016c1528d330a260262015c2a7054a001401683991b0e00ac05f8d33029a05146fe83df02a6178c02783f52e3a0394a4384c900e235c40ff84db1abe00ec09b92110179054e1538153045a554c103422d889e3802103c2a7017e34cc0a28dfd02e60b3c6e64173800a0e64b65820682a70a9c05f8d331bda05146fe8d87054a00142b2856702a65264116845f0832348c0b9931f07422c3c9f5422d860a37f20a9d71b1bf905162b28567294902fe15382a5000a0e6494992b5045a054c03883f50bc60a942b38565256a5b9c6fe80bf1bda001416e89db0736117c20c89e7028a348a0a9c1531b990b7615292931b0e0b746dc83a1805235ca153c2a51bee5a6c32a8649045b08b4a538dfc81335c7c0428047008a010c2b38dfd1b4637946c98098854b0a9c285854d054e0a942a4850a854b195432480050732178c2b385650b6237b46fe82a5060a10644738d22860b159c2b28c7c854f0a9c2a48e0085bb22bc9c685a2854f38042b385650b6237f432a8649045a3bcc37042a58ace15942d886550c9200146fb8dfd1a9a128c1164279824e008c54c422d8aca159c666420b9b4a25bc195895c840f1594b7280f4831f14cc1b5853082e700141cc80fb0bc652120a2d31f1b1904ee29d8521035904e604981b6825b18ac11640dd80b6015424040bf824e5352059c01300ae047204cc587125900a604c8029031e06ea014c099017e0524a628029013201b48b980b2817f00a42b280990cba15ac03680bf028a037205fc64f0cb6197432a807b22e602fa06ec2dd2906077a05fc1bb04c6064c36440b39a4635c40bc8d4d0596373204cc0290aca159c2d88dfd292a5c6a042c05b2c4900a604280290376520c04c852d0165026601481bb032a520ca64826300da01ec94f8099058a5c540a494e3017e14bc80b86e90d960d24109842d1ffa40341aa805e817f00a4a4180b3a53e1b9c80b40998052520c94f81bb00124edc0ca94c922e6026429780e9016603849949275088e181c06a86cf28da404c273900e816700a4a41929f22e6076204cc02929064a7c0dd8009276e06548b986e720260264070932924ea111ca368ce70869026601486e722e6520c94f8304805300a4042c6a1232d00a603683b909da00a49ee808504f21b2c369831d058a4bdc09c4085877209e436986cb00524f74276806d00f60c7416582c505a61984042852f027204ec14780dd233202cc04c408580da0ee413c84ed00524f7418e82c505961b4c04286b527ba14cc2298459027502169ee834f088e4c142ed80bf027500a627683b900da01ec042812d00520a8c1a485a721ae137c61086e324da59cc36582391176105c02d805900aa015cb76831c805304b404284ed077201b41a786b504f21b3c365852d0052197c15282a7058a0c7421084f701060284034805500ca235c45a936329f500a61dc834f04f21b4c276806d010a14b436586cf0d6a04b403d90d709be22ac27081a50272108492780832692028403294ed096a477c1648028827301ec18e82cb29da16cc09d412d810a0ee4036807b091e04b41518349041504b6036808507720d3c35a812d0dce123c03d86cf115613dc04182a5054e0b1420883a12d020282096c3b900da021424784ed00f60c7416288ab0dcd02161dc806d010a0d24374402982e600a41038f36805304e40b984b70051021604283b9069e1ad4276806d00f609e436786cb2b1e040c22d8083025a028222dc3b904f213b4042958f28e20c7213cc6e7077102161dc834f0d6a13b4036807b010a14d436786cb0da609e416594ed00ca16cc06a813a84f30ee41a785350da61b3c04285090d6a13b418e8083249e028438e9343105102161dc834f0d6a13b403685350d9e1b2c04282cb058a12cc29995e70842458c27b4085863a108427b808301424aac8aa806900aa09e42c9853308561cc4a7a808508b513b61dc806d00f613b41a486b50aa61b9a2ded3cb2bad13b637483b889cf119409e412d80ca04b21dcc3b900da13b422b441789ce105ca7645a789ca138443e43b980da0ee4276c2cb202d110e9e093a90b79041e993810687730ee41f8d6232a7e479c9a1808e8773068494a43958cca0e521cfc44d08ed0b9e1738eea842712cca76413d88861e0a09dc3b902e903460a993c105f101b606885e50cba01b40e6813d04260c84369813a842700141cc95b121d2178a09dc13b01a104f606882f31ba904ee04981bb07e1034603680930276084c09e81bb05e603440c2c4412ae2047a09ec21300da)) (q (ReplayFast.packedGroup 6 0x5e29b8437091e19ec26486a11286005c16e83890d121394036951b0646072c0dd81bf0642075430386030d6a16c4b1c839f074609520eac37500da14dc223844505e625c42048904837f176ca2e4017802e12c20a6c48f0849005e00b82390a6e103c00e82ab1286123c33d86a1029a261422a84d7060a1ad429e4017a45a0aa41558653128614dc24781bf002e00941e184b1029b194c247867b029a00fc286414d83aa5c9200bc67b00b2015402b814d002d06fe15482ab0cf6180cadc83a5037e00920e5c5e50bd214b40e58127013251b44eb8a1703ea0d744c186172ad212b41b38a13075e0bda30bc35d03ea26c4179937b11b24002305c5a30bd117ee1798cf4839717a40e58022885f088c21745eb86924cda2f4c969112e17a40d2806d005201ec2f582a32d5a29341418303156e430446290d90da65b022f5c969005217a4536816b12e60d541948f1b0da63c522f4cabb12d2082451a44b586b212d2075c3ff01d501de2fe80768bcb008c4b445b98c8e16e22f1cad91fcd177e02b805500b60164b7641bf80aa016c24082fa832b06540df45d9852a3f9a2ebc2c505b9175615780928497092c5ee45d182b2526a2e6c6290db5170e20881688b83012c54e41318e7e0e02083c107100d040e08181308b27123c33d8434838b049c04cc91d0b86307404c8ccb038a2a644f9836b01261704004451b866a56248e58762838b2c9c664833d038a2e1c13f87f5104e1bd409f40999532164c2e18c1d054601ec54c81c5170e187448e80230b9a33241a48365220a32ec4169125013223543448155109e0f7c9ca8483226e146c2008c86813307145c383650c3a4414418874f198e026459345cd964e07149758b868b8b1d4c4368942838b07144f98093153107162e18c1d0546071466596ad005227ca0e2c5c3183a171436086e315320d9c0e290408b8b170c60e8d6f083d170e2e180031995170e2d18a9889ab135400745c18d0e233a2d1c52d004510be2fa82870e961f5c2174593812627ca2bad47d01e914feb0589ba877f0a1c29f8b13077e149c143853f16260efc297828705062b2c1df859302aa168c57883550ae9168e9ef809312f1164e1438283159614fc58983bf0a5a0d0c1b6862904fa164c57890f921f62c2c0548b0509121844200851b0f7e1e5c21f84650a4e2c322c9c2870a7e2c4c1df83550a4e14bc2bac287161a14fc589828315960efc296800f06860db4582847708ca13c4819453f850e25e4143853f15e20d6419486c702b22c2a29fc2870a7e25e40b18b108a7f0a1c4bc91410a7e20bc3e287d90ea603d229fc093145504d609a803089ff14fc3e687c90fae4494b529692896b0c9ca07421daab208721a1c9d3068631b41048b08868700342938a7a801b29ec0068c6d0686274c049841f18d61b8c19f80292059003653d89d3001a31940d78b09067600a41a68f62801b00344e9809309fe2ffc1b58d6f069212d45ba8203051e0d6c7de44ffac162c2225ac33b161112ce99f90f2870715742d485d085ef0334000898e819b0bdc4cd898f0d3e50241509449132e12d427884b3001e37ec4cc8489048203343fe8991133a202c1c144b5a892003c17b899b132e13c44c78355281212d437e8998896b1b4c6ee42f78aea0bdc26484b485ef263ca1a9409132e147c17b89a2869b024c0ca818d258604ec99490a906990afe2d1867b0a921aec27f83490d6e51b415f854b07a50afe14282be89ff1524a3691ff09fe554cad780a70b261b3227fc5a309fe14ec0d6816b0a92152c06445a7946605ac79881591451168e27f800f0cf6152435d832328da47fc27485a30b4e0d245c480f513b210544e345a789d215248ff946d0cf61aec19185a30c1e1b0c4178b890f8a41e44d945a39316277450e85a9050e50ac2d188110b925142217c83b03a210ba2d1d42b2b5a204216fc5d30c061ad41f682de826b024c4a181ac806b00d4a36851d026a263c29d80310a460dd4820835d14a500d62d18035026a482ca0186dd073217042d38b6e8b83500c1cc920b0c0e2bac2ba85c1174a55e45ad45c181261ed452740358a4604d490586e12ae2500c1cc8adb228220bc2d38349158e00d407a45a78f6a2da22d1c5230dc104d6292813514a22894237873528da024436e804f14a504d62918a53149604d40ac8958826b482c09a8a4e8b0f0d544e6456b877a2d0a085d3030215159e03d90b68acb120cb2e42818c260a022a9c0031835144e181815e8a170c0c4fb44f7800626ea276c283159d0eb688f957d0759139e0aa928089c325e4ac589a689870d249ea84c289bf042446044db8f221072261d0b510da4c7225bc15914cd12d64d08997131e5024b1d899885870b0c4de44b3932a012c4c744ab94e6012c54f44a382b229ca002c0050b4d084e002821282cf00140b34257800a095a22dc0052435075600281d48843001421040d5800a0352085c00502150f5e00283d688b3001491a4453800a2dc2227c0051249111e0028766886b001445542e9800a0ba204dc00501350b4600282d0882f0014afb4411800a54e21fac0052d7509be002826e87bf001443e4083800a020a084c00502110ee600292f68207001408143a1800a4f4a07fc00501fd0e2600290d6860b00142f542dd800a1982167c98b212626e2153c15914c9) (q (ReplayFast.packedGroup 6 0x255430788f104520054295893111be24e214ac01503920c8414a834711650c8600a8333052b072411485f1002600440b7805500b611fc019845d002a578429581a9103a0022114c05500b611fc0e482550066117400a8057008a010402c88a1114622042f8860f066608a4017937710f5095600a852f0a5222844408893111e17c42e890e727d1072602a805b08fe117400a81c9022a14bc450887b04aa21e20e4c0550066011402080590dca0a5c138816d91523f9a019c0331d820684019c0330a9e098c019c321052a117400a805700aa016402d838702da11ec0e4838911022284449803311450726ac8852f114222740e4888282db14ec237838d2b220e7c00a852d02d90e7e10588a1045e22721c6c01500ae015402c805b0712228444988a30172221a1c4c17300290e1e02b80150642015402c805b18425bb40644321852a0054190832d02760374a509688865b005402a801100b2028414b8879050e05d2190c29500ae004c08d834b05f305ec00a4295802a0154008805905f20d9c14a80a1115205d217cc2f906a6015c02a805900b6228c307845d212220c43eb917110f10be61b581150da60c8443d42e3808e010c242905a83d3011c0218f2d1e42133476a4195913a223c443887b05c6224a004c0090bd104ce307813282bb181c087411586d204520a6c5f90299056e02380430bb9035e294852d110d02f602080430a5e069c1b68386806f010402381951cd60cb417c9591006e004c008838908ca41441c68837113a22041de83bb111e035c4498f2b02ba056c0f480bc871b011c82880411d02015402c852d06da003c14a8fe711a241721c4c5e906420db446943878642233208ac115124e0fd21a0c46520c50cb60208e81008e010c6038eee85f301047408047008a3e9421d8fa885e3011c020858d0a6505c62599140802b0cb400a805500ae5c4200ac34110ea2114178805700b24504ac58835109a1bd425a805105f205c4437801500b20b64a3e81de86830cb4369805900ae0be41788055052e18e2178c845107e0d04428832d237e1da43a782f12b220db4435843905ed0bc641f82f106830cb40b8886f00ae015402c805b06d60d9c1a4887505ee21149bd884a865b0cb40098011070e098c1a04387865a004c0088387068305bc1a04387865a214402b8055008e01040db85270a9e1544292887510a60d64818903908763a021a0d5e1107d0cb641f805700aa0d040e08527065a21d21a0c83f2bc2055442d834110ea0e1c2a28852870f01141e5852b05ee557c42b4341ab22149c296852f10d6217c42b885309e215aa196c05500b6015c02c817110de5474425958b108905c641f832d0d4e05c417b86e1064105c60b8885110b617c41968875008a0f2c896885282e30cb443a860f02e22112196c6652b2221ac2d296e110890c8602a8059049e0a0c2ec430f8c22566a184c2f725de25aa160c28f0d163f9a15ec28305ed0ab64bf960b138107fe150832b0be2199403e917d24b21d7440586910b5607fa153c07b118e0b72140c051077109561a3828084a717cca2194272c5d091630883fd08c210fa0eac4650c220cb20a6c48707fe495a087c60f0bea0a1c112937f064e013c3f684a6818728f414380c303765ac43738f4b22ce3d6a061ca3d029a2b0433c82870bea298433580c31b9e2a84905920115261674308957a818728f41438a6112e22a1404b81d501862a847f3810f0b6656bc0908e1883ab25c451e8a85012e2984335814d1582180c33c82870bea0cdc35082bf20de0b541a581d503a244042ce824504921724aea42458f6e1d220eac971012e19ac1438337114a09143a4874b0e9a1d543e287770ff20af4a1b83870f0a04348ea8ac315264ee4abe831309bd0536abc8a6080c7005c33d82bf249a018c1d583990a3e14740a68a930f6a2a3a0a6c611002e19ec03182bf249a0eac1cc851f029a2b04ad982871479053633d801700c6553419182bf249a0eac1cc87b507d203d2031c017029a47fc2a8966d00c619ec15f924d0732147c28e81d512860bcc0fac4412bcd07560ea838d06ba41dc84888310f1e04440008c0083ab0dcc0ea898d299e3c720ead141106220b43c791250862439408882a6829b005cb368063258e19ec15f924d0732147c0a6868903aa07d41c687b5068107d60fa898d02b21ed453741f58b622af479741d592860bcc22095e70aa2405a031c01700c6250c28f867b0a3a0754906860328fa0c8c0fa89b907d225d20fac7b70fe220bc8a089dd13da1e144c541d5802e018c4a1867b057e49341cc851f03aa28744c59579137107563da80f5037f562c4d94063802e147c2bc40618106018200bc1bf00c6005c0148578837f19ec8f080638cf61a1c031957128fa06fc95192c7029906fe33d852900c61aec85f947d0b261a1c00b848f09ae1404281953b0cf61afc2e9947d2ae21a840df82ad08b613120dfc47728fa06fc0dd80fd02f617a4ad782c10aad06fe2c2809f0faa40da057c47707de11fca3f80af0da9018e00b8593091e0d2c16284cf0a19005e33d80170d0e164c0df830903aa018c35b41d5802e19ec0df81bb0b260c2418782ab091e1a1c1ef85290d421ad4367806d05e60c140ea8477099e1f5495184d907e507561548253116e219c4229579109906fe84f86d30d75) (ReplayFast.packedGroup 6 0x256a0adc96102ae17a44ab802712de0a1c3088465005d055e013896f12ae17fc01b82870d5e208c3eb8a1f12da20843e287970cca1b046d686910fb216744b596a92402148c1db895f04ce258201bc02712de255c3fa881b215a00dc8df895c806f00dc013896f12ce14a44b287f51036453ca4d81551002171c2e788230e9e1d2c2ff8157017e104c21b931305ee0d6c13f825c817f02fc4b74157806e009c4b7852912ca259c4af8909017f0cf44ab4037806e167405f87f1004e25bc332936a817f258430880370b3a44644ab4037806e257c0ab8965004e25bc33280be82af00dc4af89610a3e17a423b91a8806f258401b802712de48044b5815712ca147c38285e882af132429984c9006e48044b589670912055cb54925b0b52056c4ad800f00f612fc08c85770efe01a4239415b804e25bc2ae86991031055e4b5896112da369c3f18811246502fe8fd8966806f009c4b785f112c600dc2f4852302ae258201bc037001e25944b184eb20cd00de2948961004e25bc2f8815712c5009e01380370c06255c4b580bf0d0a25b43339616817f009c4b380370c0e257c1ff860312d61b742e985230db6258428f896508c218444ab8287094256cc7f3896d073202fc3ee877d1695009e01385e8806f43ac0ad8962804f255c013960b12b9009e01382fd006e256c03d80511ade430417b830312d900de14385f5004e1a8c33583352af225ac33c86032c2e1edc4b687750fe2430409f830f05520aac17b8961046601c2013c0270c5200da013c96705ee0a0c26a802712c6123c4b284f1051e3f82013c53b09065a6c91f84ff12c236143138607004d00de32886a3049e259c0b08145006e068a0b0c6a312ce00dc4b18451247e181c4b08407088e068a01bc53b091e2594120895f0c0e4aac1828231046a015a013c15b0bd2093c241802712ca259c91f89610a5225c4184846d0d89009e01384830c9620440b082e112d5009e3eb80270ac225aa013c2830c261f5cab7895f0e96194432b8483107a4ba43de87cb0952258420383050e7649bc01b8967044211ac400949b0b7e287cb53896d0b5a096401383792bb2255a0b0c7a7102205820adc15b0a4625820adc9670a3e2594a89896d0d0a18846544157911a259a004c009054d02be00480ae826b00242de412d80120b32095c0090e49047600486ea822b002416d40f1801204aa077c009072d037600481b481af002446540d5801211d205ec009118902ce00488c280e300244604063801222f202dc0091171016600488b480af002414940258012009202ac00900e1011eb0c8f7a808b125c2e14043885610cc23880d48083101c31386a3240242541778166806f13cc0d88540806705642f8929b1036453c856826c802b0ca419d8af28027520ca6485b680230ca41804009802202cc0098043034200540048063006600dc05e40138026010c00a8370802702cc0218063002600cc02a8047008a010402c836d0a620a5c0964043802a069c059401580b2015400a8291001205b200ac0b300c6004c0228115079614c2008c06304c5002600480630dcd0026031805700aa070436580b3002a024c00980630012015c02a80110082010c02c805b2b1e200c08a83df01420a444548033002a02ec17493488167005400980630012223c01982fb001e056c17186cf08d20bc44414063802a018c059809302e612e409d40b39d82018e009801500ae015402c805b00c602cc41b888f11465644291889d1126221c0eb8881022a0652059c53b002604d400a40638a76004c00a8135002600cc0238041111e183c0318887112602cc44586c3060e20c444187d712a603bc905889d10f6218c44d40b39126183c009888f01660c1c44140b38026223c01980470082254c44e85a51129018e00986c10a71004e02b80550026004402c805b0166035c06e88a301e2221c14a81691126018c609888a81e3147405940dd8a3e02ca06bc5210167098c019801500ae0154023801300220104021805900b602cc06e95911a3603c40b7958f113a224c44085a502b2078406b40f180ae015402c805b01ba346cac88263099204542968033008a004c0088041008617a444e816910f616940f58fa71e7a3b947378f0708ca4dba06ec6e701670054014801504c6177c0c1403380ae015408e81c101e2047406e86070066015402d847f0d4200540098011089614ac0b480170166035418e411d806615340788055008e010c02d85470a3a1e7c0ab403380ae015401981b70066004c0088169065900ce0788033002a015c02a81b9023a07040d3c05700aa0104021805900b6200c0d3411d802a00cc07881b9012604740e4c6e72ad106e6049853b2a3a06b208ec11d0a4e015402d852f08fd04764498011002a004c0b4888f01e2015c02a81c901ba06e401482f92ae204720e4d591113a11742918207110d03c60e4822903d20a5407895910a460652078c1c9045207a443d854d0066011402080f104a90a5645085f100ae015402c805b0a3e14744518893225a221a0f4c2291142072402b805500b2016c44981e90a3e14744519651110d07a61148011002a004c0198041008a09c413e8169112607242a3888f04aa07a408a81591101095602b805900aa016c11488a3114217c422e813284530e240e4c05500b611fc0e48255052a))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc2d184f10992017c23b84c682e3104c05f849f1451053e0a78171036614b453981bb02d614a420980a3034a49140f1805f03c1078e4df80290429078627a891f2d3a30d20d9c9c102e230a40a78c2f082629a41b6852f005246246068477216a057c2d88c2b0b420d020a7c14f02e3147c2938a68829f053c29685290bd217f49598823103620943c7914f0de629ac53283ff08be146448180be829f30a4534836d0a5e4624606839502bd04362f987d7051a1644b17403f96ca0bdc01f8b63021a2d9c24484f1035e42bc2be8a410f922dbc892918d0a5e2d7a086c53b007e0bdc0d68a40807f00fc0f08b6e814714b40b58016807f00fc36081e302be16943eb81b3159100fe0b8860f0d12043484e883116ca028c5b68b670fae19045b486790d4248fc0a78b6116ba123cab883ab05ba00fc58e410d8d1205c40518b6d0d4207a4418882f0e121f5c3aa87c516ca304c5b0848f2cda19ec086944105ba2da414c920d28fa2d7419182c50be658bc5a990790d1a0ae20f4d09d02e305c428e8b5e83c720c40c0909082e32d9c0f185a503d205c45b041e98a1e028c5b6867b091e126c2d28b6709921c243f187d72cd250341ce8b5d27de55c45b4803f2425078e5b38b5f01462db435084c902be2dac34486230b3a450441881710fae2d84a06867b16ba181c2958417002d07862968a408147028c5b385f10cca2d94354882310361f5c838914116de07842948b5e83c3199432c839506c61252051c1e30d8207840c080a283c7147c5b741e1867a2b220c3c469030d075e15f9330838311944de41b184f25a6c304404987fe11a426d891a800f17cc23496930fde4494141861307fe01248d88519044e08ac245848d000d05b6602832517890336087801102da03340498aa105e6024c03686dd2512191c0d89135037313b4b6041b1810e05ac25b8f12819b27e406680990a4e03da066c9ab03620334141850b06b609a43ba84e3027d06c64d5860712fa138c2fa82872af227d433c81b1137e0fd420389df061e06d63db87f08363582c4be416d821e00440b6897d0c0e2bac0d840278a5a009a0d8d60b137d05b603d88dd02d906562f086d121b105b603d816d184a2bd494485f5050e02640ca87770fae0c3c3414195813206bca918af482db5a240b686dd2ded05b6ad58099035e021c373815902da0654297852d063e04f48c04195837605ac780416d88ca456417f41378126296cabc8a9a821f00440b0813702da181c0878bad00f62d24aa6416d80062bd209bc16d055e424441a86f5026e024c2318287145d05b6157835914ce024c4df41618c1e181c575816d02c20654049893f14b506563038aeb135619ac30780cf2af616a44fa4161850e181c575897d050e05820b3c28702cd05b63038aeb28fa0c8c1f4816792fa05860498a2e82b70c8c21740118022318c0ab8c6102b62dcc0b08bfd160e4bbc9bd8c5f0ea62ef20b0c0110001056e0ab8c610022318c0ad8b072b162ef41a4955914f1056e0ad882d0eca2ff4043964f13a1056e008914118c5055e0088c63228220b437785f125362742008ca790a4e29e40ab836d06d62dcc5fe801113a1055e53c816702b6026438381610dd2003c7fd835b06aa2dcc5fe8d6f02ad059e53c9343269e120404c815b0e0e003c1df852f2c3a313c2328fd882c329e4293815b001e0264383852f189e11dc0f1415b8a5a29e20abc09313a1053e1ff84690835021e04381951985021e2a9802f93e2053c5c2815b1986021c0ad8cc3029e2e1436288310e96055c03d802f164a2a94aa68c5a82b7056c0d78a970a4e02620adc15b005e053c592828f15a60cec7a0415b82ae0a8c03d802f0d4a056c6608167195e1a1c22783a1253e21fa0adc15702da06ec36e84c2805f27c40ab802f1986053c5c28349010f33049758b24805f00bc1a4815a805f021c04c802f08ca32142978a96805f33040a78b850506184c191802e810f05840d88087198106c60b3851f195d021e0a78b8506921b745eb8b25231209fc1118087197d069e3f281a38dba01b20a7ca970346330c0a7852d1982059c65741a393e22a5c049955916922c920b3ca97032a13243538cc302ce00c44f8419582da2a5a092c665077a04920a7cd6f029d05b6293852f190a27c404c81af03aa2c920b3ccc10a761b0459289f1067a00a41e0416186d62a5a0adc9f102af024c54b414f812627c205fc0f712de02fc40d9071004e45044b840f781ee256c01389712b16255a07bc0270af2009c4b880f712be17ac0aa847d12cd03de4ab80f7004e25c4028860f0e6503de0138579004e25c41a4957112c6259c07b835306ca487c17b40f7804e25c427388fe817f1fd44ab402781ee009c05f40f7806e053c36980f6829f055c2f48957004e25bc34389650cca13c42c7921681ef055c2f4802712de255c2ff815b0a52259c4b289090d5e257c4118821103620943a587a5229e1bcc40085cf01ee258c33784a521420e6422e842d01220a1c12440f782b614a407b896d004e25bc4ab85ff02ae17a44b386af10421eb44b2814f217a4d9207bc15b0a5225944b3802712de255c2ff86af1042122434c80f70cca4b1207bc15b0a522594013896f12ae17fc4b386af1036453c40084050806122428b82a101ee055441c883d12ba001c095829f07be) (ReplayFast.packedGroup 6 0xc8c02e9141106220bc3eb857301ea180c4bb83490f6e25d20d1c3fd0c2217cc3c787970fae1fa420e8e7d047a0c3a0c4caad051e039c10794c682cf104c5a595af1fbd05764c0805d141d04fe09f812f13d904fe05f813f13d604dc0d1897b121a1fc43e281670fb2279c301815d031227920aec6c100a24b9c0ae41a3827e27ac30789ed07161a143098167028a01444f280bf031314b44f1824113c1059e4de960b12f504fe4f1910913da04fc01389e0827f46dc3e088250fea25ea09bc13f08c2278c23081372562278209bc461026e27b4209851f0fa904fe959846113d604fc097846108261f54028815d935225ecabc924513cd04fe23089eb08d2104c3ea813700a227b44bd8287284a35bca0881b2826f1184097c05d12f5044e30386a1080e17d4191873501220924acf822105ee18ac18240eb8dce5092038c1cb142901762fa828700ba0d74163405d87d20c8c03885a928fa0172038c2870d821b84a128fe700e20d74b0e900101970d9c05f407181b20fa202ec05d138e10540ae89d880bb17d414381bf0c1e2bac4a1951d0c0e05541a989d9058e44142ce94b310621f5c0f689e725e627fc0758a0880a31b74065808d13160a1cb8082fd00e201444c58aeb12860d24a8e87530c0e0a141a98a1d13ba16a440281e903a2090c02e82d90ace0464a5f821f1c7901c64dc866b0cf6262c08982870bea0cd450e947d0c061edc3ba812f06fe04fc1a982f7017e08cc312809901da0c4403881f32c0e35449ed412facca2884306957a821f043c50e412d8a5e02fa095c527017d043e07b8a0e82072fd49228bf881ef040c12580f70256043c9cf88230fae04b44e6959d0f0104b69cf88230fae024cace8a528257019c04980c2822755e44c5410380ce024c06180f7020627340498a7482070584243856d129a040c08785f7289627b40498a92821f288c0498ac48207092c0b0810305362d44243869d0576288a081c161049602cc0f085ed090e1a7408182611041040e92382ce81ef0584081809302b2298414e832f01ee1d44424410385fa065a07bd14f215a58b4b3b40dd8b523472059c0b30cea03744fc89dd1316074c0c487db0eb20cd49b840dd812602cc5428aa101261bc451e40b39372024c530409f813e040a057c0af0aa251b2057c49b0132537c4a1867b057e1a8405782570292046c32880210aa214f2057d329093602644a195f503b203da054c2f301ee07d48ef409f825e4b1c9dc40998092026404f89430125027e04f966b01520dac3c08283051e250c4c589b9066a5402054d09f013f0d2404983230cf6027c1b583671372262c3c0829b0a36287430187b70709027e936809f015202bc14380b2815f56dc32980ed24da04ac1a480930cf61a8429786290a4e4c4c17984cf0d6a130425e80dd0236095c05787d50b660fca059c0ed04660d24049832300e326e433d86a12af219ac50e96170c06071c1d58a210f6e277403887f103da27b2054c34901261e0415e828f069217ea04fc3490126262c04f8781051e0af42fd409f8692024c33d812b0a5e25ec93686290a4e14b407682f30396133c2f38465097a02bc80540999286024c04c832301660d9c5a4898112ea027c1ae914104fa20c441790fb0f2e1d7c4bd91bb0802079c128827101524f7412281bd09c2117409640b39286024c19182bd013f183ca704099acd6250c04982f706be59ac4a180930092026405995710cf60afc15e84e1097a41bca3e951b0be6044c2e98653013e0b1a04cc0492ae2072c36288310fae19f42704049821e3aec08781370092059c04c8087019a09040bac02713dd059e36e924513e904de0498049153604dc20980cc826f180c33c8093021e0eb409b828f09da05d209bc1a32625043e087813702c327e40498aa0826f043c28282f302c2059c09b4161812616cc541812102fe54fc8ef4137821e012409b85050c0619e40b0817581260eb416a8175296e0c2a09bc0f5026e27d2087c049010e1d4c07a8cd1021e0ffc5da8cb3050e17d4a8e835321220b1c418859d199a1f5c97981ed191101263968049165a06e403d83492a9a078a0f4c5a9050e17bc1bf87770fae583cad641e398c62cb44fc82d7067658fa0dcd57917b9012602480990ada1b740f181b906d2462417985b1199a40520dcc6dd0371078e36e956906d6130a024c72d0a7615b40248b2d0dce55e41608bdd06920872024c0cd010e01241208b230a5a28ba024c5ef050e078c6b780cd0b520124abc88be83c70a1c0f18613044603342f7855d0d3a0ffc898956e83c70a1c2d4957916aa01ec1a482a3019a0ffc120891b17061fbc343843500c644942b241e1880e111a0e6c6690cd6199c5ed410d839a04340a786e903661b2c209845103c611a42f986a303c2028c0d785430f9a1e3c3eb81e904822be404b851483d311a42f98af711d2309a0f1c413029e11440d98087048230642968a6683c3270c12089a513820a044df41cd821a053c3748413055e07340f089c1014611444df41e1821a0abc0e681b30482270a0d9c10d0c15069601185e882e314b42f4410d821a053c28f86dd185e053c36e810d139614ec26481ad14e50436332814f0c521b2c291851f02e2480c606810d104505c6291814f0d9618a48fe8c0f138604344118936829f104c0a781710a4e)) (q (ReplayFast.packedGroup 6 0x46a06ec72d01e9010e02180f50cce010c66c80f4808755c436080430cd607d408882ee808748042ce9236808326041108a0f0d460374506860728da43ac0df820713f613c4020812714121bfc42389e30732101c313804283d71084219404181ba2834a368221141e06fc4c0820713f613c433d860721d655c4267857703ea19acabc95c11412282c84a80410d0a1884a3781ea840f181c8759571099e19ec2c995bf249a0b141d581f52af2282206ec981040e199410e8287287a037410a42078442283c3088206844301744c0421d86460cf4ab88a0c842b16749008a08840f04b44f140ff92f6119407f41ff825a262a0fdc155013202fa0fac1f5137201744ba41f5817e06dc29d8027135a13c400781f5037629747bd41f5804e26b429789a9072626ba0f9c12d002d07b614785e283d7166cac18596812f07ac06481eb016e025a0f5c6070d7a02dc18681eb2a7e479c9a6808e83d702dc2c541d7816e024c0248087096e29c203ac413016e01d40d481d700ea06a4b118075035207ac06440218cf602dc350845b00420fbc2dc41eb816e4334032806b2196104c03a81a903d6024c94a85ae83d702dca7281eb068a03f20f5c0b72b6210a40bd41d7ab62025e2148456812b02dc0eb855a80eb01d40488f83012e02dc04981bb012a02dca7280af0695025e7c1807503da02dc0498097082607ac92294df076a03d490a804883db02dc2af41eb816e1ea4049924503b306eca6f82bf0e2d01d620980751f05008605b811b02420084249853c816f076405b814f0c2a0d242d341d9816e053c30a83492d120a1c0ec40b7816e18541a4813b029d07660b58fe70b6656bc54180c8829f18541a49689029e14fc4bc414f8c2a01ec05b814f0a4a02fa05bc0b70c2a0d24b4481d906e600a407380170a56002c156824102b9076630a8029016e06260c0836d006d060614782bd1fcd039e4bc805d13b902de30a832306925a240c480b701ce09f42d991792b5e438483080c92c4605540c08f8316961624b1c81d9066207a64978b4683b3017c6d0852b0045060607385b3016e438430a96892b5e03240aa818906460d240c08c7b125e300a0c0c1e9016d039e0c486150692039c05b807b0d6e176c2e9861506925a2400d82772e2e0324b118aff1ae9039e0c09040816f1854b44834900f61adc0c480b7017e14ac0ec40b78016039c05f81d9088658e48bc8fe7016e0af20ecc017146e41020c4c18903b107a630a81e38a7600a2073d48301ce4edc94f8fe720260a1c2f3418980f61adc2ed85d30c2a0d24b4491890a5e168c23b8029099e58e40c494830326051c94f81fb05ee15bc28941d98c2a00a405f41cb87b2411c1ea90548147147c0514033866600ca0e3c6dd0bd1069e6b781a680c3104403041bf8dba182a0dbc5270b4504d63038134827f0b9c2b14139802e13da06ac3ab22aa1814a3480d481b74f7409f813901b506ce1d38ffc81b704fc06d873d01f9036e1f180db027d05265148159146504e60a4913a81b7052406d81388347128c558413f863a00e40c9970f063904de9a681b680e30fdc23880548033019408c80190141002e0e586e9130601c4332805d2c2e594c50b800b142504ce2f481af017d049eab884cf05dd0446a3682bf0dcd03fe30886650be2044409387190d5a208c3cb87d70c6216742d280ff2a4e261a093c6110cca005ca938979026616742d285a9130e03d4b5492d124020edc92d897d0cb2147c09341338cca17c4a14863081ff1004b5483b70879005e09b813f0c22005c07f81a3026644bc0ae41a3944601744c441338cca0446a93898a81ff104c07f812b08ed03fe09f813701fe044409585a3017d044634c92b3104637ac0d140ff802e02fc29385a30a5a280c1208a0c81a70d540ff4017827e04dc20986a701fe034c099847700e20444353813300e206cc0df8241002e51f44fa4017a8fa27fc24785930d0e14b405181bb002e0f7c18a82f3194d06fe09986a700e20ff43088a0908361f34254869683671a9c038923f28fa2822099c6dd216a539409989f50a3e003c40f89fe8267390436e94e50092071c4df40d381fe04fc069813328fa01748a088310fae15cc07a413380a242d4a7281be81a703fcb4686a700e204fc069813313ea11e450e4133ad3e19044fc91290fd9034e09b813f0d4e01c424d80d3027e1a9c038811183661902069c3fd0c2217cc50e886110ca42743888935106204cc27c84fb01a61e3c3cb87d7022210f4a0685b50b5a1dba07fc0ff0d6601ec09b8413202e41849a194b908f5071e34f83fd0c2217cc7208383044a25f20dfca1d1c8227e20dcc9f900ba25f207fc13f0c2204dc209814f08ee06e407f41678a5a0ab207fc167099e1a9c03886a120b65a6c2f3897d0d0e4a8c2c980ff058a488480641b98c22059c35380710f0a1fbc3c58287099e0ff430885f303724d242d98deb1bde107417a823f201a3e441649164837306a40ea416783721b9c9228a1d13161f44143839902cd06e636086e720c1053e09f814f05fa06e402e84ae837b491407a41b980a24914b0580f50ae606ce3f887c50fb1053e09f81b300a206e44e68977029e50920dcc051248a0ff41a481b90f0a50943f887ef0f8a44943ec8a1d0a3e4c4c50489ff02aa51820dcd24501ea25d42d482528367) (q (ReplayFast.packedGroup 6 0x121c331807300a24a3c80b81e51f2a0acc01d408f804219ec00f804901860144960801d00a201d40618093006a295a00fc0c300a201cc010867b07b6216400f808f2095007e22e801f0151023e22e80a9073603d41438fe722ce405a00fc01f189205b2010c0510042030c04794b523e610a409094b7288e149406480be811f01cc0618021039a01448f9845d003a023c274855501660124aa983d301ce043c0a6805d037902ce061805107b902a6008816101522eb460f957915e902a61ac841527c203d2047c07300a247cc010885900a22fb4035c051018601cc0b081d70275008602891f300e60afc01080b30981008615f80510d7647cc06180210a9e01aca23814b0efa149424c808f252a02a209cc05d12fd03361cd86730b520852043c05d01e9007602880b702720334039817b010e0074265417b80a20afca3680af0ab5007611081ad00a240b41a5849b003a05ea0d6c1ab15ce0cdc4c041ab86760cd40fa40af80a253941a581ab015d05ee028817b017d02b6056902c82730144066813902f6057209cc54f00a202dc039911328da0d2c04b8a0f03ea282409c8980803b007404b417b80ea29f209dc9ab12fa04e44fa40cd819a030c0498a0e819b01cc06180930e5a2822061c051016d023689c8a3880e74914028c07300a2023409d8073011a00b4102408d80e60144046834901850236039802d035a02342ba817b2ab228f2046c02d00e60234028947d019a06b4a8e835305ae0cec0ec963f18fd076614385a906fe24843ba41ad80e60144061c093005a030a0d5c7a903b105ee333868b15b6184c0bd40cd882655c406640dd8426510a039c07328fa083c06e4073841e1ad41128aeb045228a4112820f0d6a2bac1148977116222b4191853b0d4206b42648af904562bd4247966d040245041ae86890e8220bc41a815f05160a243e286f50b4a4d141c08695035601ca115c53b035a304c2958af2845300b40004225844a024c35a86b30646083c4ba914106ba20bc3f087b701e9089635a86b30646083c06e9141105e1edc5134213a8622022107c3e902ff0cec02e415186924f542e2401d824e054424d94b70126537c9228bed0762007488f94fd007105a675d841e82af0d240498aad2b5e0d242d99623219a032208fc0212c4504761bc8fbe82171b8401686e881b30cfc05f40d3a9be54242db40bb81b2047a052c2031fcd01968c883cc806700cc05f402d805a1b0404686dd00ca14ec06940658a4e108a016c527005a147c03286650be229ac534941b0a462992032d601005b154403280a50da6149c36780bb046643e413d820f005a1f74112402d80ca1b4c36780bb21f216cc29380a50da6019436780bb21f200b4a9f810a81770294369828f0251019605280bb0a4655140328d910a4e00b4085c0bf219a05fa080c40d1e9e0de41bd8fac817702942938d910449029601682f280d35bbc13d402d823a149c11482a30da601ec36e86a30a7615242a685230d96147c3678109014a436488f816902164c8403f849b020202ec57f827b0b66083c14b8069079200b49a18722805b04240b4807f29ce084c73c9011201a3ba47239003200e106401640bb851e02fc34080bb29ce3eda080d2c702021c8a052c6cb07be120c03d86a3021215340aa808b046e02f4012838f0ad2029208ec6d30452149c11581570626022c9c580fb023a4d0c8f38d69017d055e86c82c902ad08ae36982330c523ed40ed95a305a6147c03d85490d960f7c085805b097e15ec1fa42298a4e1b4c96182a3260a0a3c05f86812bd9055e14786811f6d029636e86c1014a02340ab866511ea00ba113c0db1cd10896af380be84474404a59420180f6175a0c5c1bb012654740c5894283bf0c3cb899360803300644be4139840250c43e94105827204120dfd0b503bd01c60df807122a908763038aea84370ddc7af42118ab25c54917420d83be159a104c211041a0b620c2c21b11f1053e0a782f282f716a4172415b86b225da08fc34f2059041600b89dc81ff0d742c3409186b60bda027d2c708ad00d607f8209020a024c01a816b0696444c0c2855102f500d607f86070412078404981050122500c1cc804f066e1a04147874106be00d408f8b971d55013e30380930c1e289c027828714aa56cc0f08a5f284a28fca3e86c502b620c2104c093043a0824513421d866e13bc049833707d228b207fc0930d821b841a880fe842b4fcc92141cf839e02fa054c943015202be05781ba840f01b405f4107820e175461141ff850e052209bc23508a609bc13b4127826e049c80b413781265c3a093c093026d04463408fe681ff0e4405f40b3897e1244a4b40438b82057a020c04b1751007e0598c7e80330444005804312f61844232801f01ea00641cc87d0803325ec00580190082049c07f8988824f002c00c898b0cf655c4267924d0dfe25fa00fc04312f6044400580191316010433f83ab240216740df840b024e007c032824d2a21049e4c48599092a23b43f784e9224a49342bf897e803f0eac33f860528d24254ab88127099e007a0dfd201075618148aa843307ee4f0a08dd1350301044600c898b12ae14ec0db404383fe006602189890b320374900859d212a0eac30791410cca20c441787d70f8a18c4347926308ba13a42499155085a12fc02c801903b6) (ReplayFast.packedGroup 6 0x25624884c9000e00ec007801d001a07d403d800b09e20d4c350852f07a2024c314808f00ae08c413b8273032642ec0f78061210a52ca049c03b000e0bdc15e83571fa6057c1de89bc811f18a409b4087803a00ec00383530992021c9db80d10201021e00e800d03ea13240058007007613c4024858500e606a40dd94c9042249bc29787cb079e1f1404383771246407c81089492ae21f52043c01d00e653241e78fd31fb21f5495d9571129101ceaed837b043501867f1837b1ef9004e03d801d0b3a16c400993bf169e087c34a908510260b24379854106f60472024c049000d00ee003803b00930d4c04880ff001a51340fa403b899200742d995490a225874096801d0b6643840058d3f0075002600681f4800f00240ae80091302001c00e800b0992003c143804909e201cc7e44009800e13240248087011e024c00e800b001e02540d885e7050e3f2c33d85772ae2181c00e86a1051e16cc31490e10b021df469f844d0d961fac0f0806100ae00241a54095803a002c0398fc9050e021491f812d12f501ce00e800b0b6643847b281330a5e34fc03940938092021c0478007003a002c2648979050e003c2788fc90b6645e48708072811f0074120800a810f01ac024c007003a002c26484f1207a4edc2214007803a002c024800725f21f048db87af0d8213240438979010a181c275849d216220048e4894f12f60edc1fd832308ba2abc15e8740810f01740034085803225e2024c221000f001c507898100920bdc13f80bf06d650444e14007800e05540428087001a07d44a18370810f001c0428155001a07d404385eb1319021e1b39700810b1b4c0c4404986da02fa003c4890a2e1f0c8c380070092262c94589cc809301241b686d30301012600e81330da63c12003c0cb05ee0bf4244801d0016145c3df87d70e9e1d2c264824f0c260af412f80850092021c04788711316001c8b880e708ba044cab8408f803a093c14782bd0a5e06ec09990c2810f00740c74085803a13240c7801d001613ac127828f057a1324042852f001e06ec0998f44810b007412780eb131501d600e818a80e70074a50858080df0cec1948b0280cf167c2ca405f80be0c9c1d9846908ca2c12028c139140901363738fe6804358a4a5f9016803f05fc00e86c116920082006c01f00a214bc1578093001a278c29689e10d3a014400e801f0b4641ec27884891016449440085cb10e50036028801d003e168c296800d20f6204c37984a8801b10dc028801d003e168c02682af012627ec3088465002e48fc00680490c0e006433d83352af245c40da89fe809b019c157801f0126013403782ad20f6204c3798073095226f2039c01f0a5e0142037c01f0a5a0142033c2af003e024c00e800b053a0144157801f012601bc83d880b10121d943ad880d05ee0db4179835500ce46ec09181e7036501be17e8051055e007c049816680cf0d54175405180a2037400080510c1e0abc00f8093003a002c028866b00e65a6c03384f103625ca44fd86c301320a6c417815504b61d5423e8107001a4a1c15c4067803a0144039969b0b3a019c2c8806f0a56007a039d0fd20f101be157801f003a0264179805128b6339c035c01d0dcd019e00f801d00a21a8434486c3105e1f1483c892309d2019c04c80490cf6123c16e819b078a03c2033d2f3055e007c049801d137e1b9ca36810480a30abc00f809300ce0abc00f8093141e126c03589dd07fe01442ce8001288627344058099224a055428c406b803a48b2028c67b09360abc00f8093141e1a7400e866b05e6000414d89cd013201ac8808a1d0aba01bc510898b066a074c02894451f162814241868907ad01be157801f0126440450e801d0b421b9c80c406b855e007c0498001139a126c04c81550536283c33581d100d628844c583351b920adc50e87512402453c87289dc80d7007c1578093003a002c0e8829b0cd60abc4c5946f066a0adc3aa87590eea2054952907b05ee59fc50240518d3a19ac24486450df61d64404876320f6340a026c2af003e024c01a403ba01a0f9c7ab401f855e007a01ac01d00150086373902c803f081c00ec01f02560072008c0170021007e0108051016e007a010c051016e024c922802128da025c0938aad2c3e153c366402180a202dc0499245003a00d401081d6806b014400e80750a3e003c40f83428043148c15f817b015e511caa9811e803f0d2c042902c803b030c00e803b003e008401a81f500a247cc3038325009a06040f08c13025d0086010806a803f023c06180a9010e007c010801d00e60144056902d03ea07340378094815b030c1794095829e3ad200fc021003e030c02894b7012901be6e982b1056a572c7c7880b00de401434940a9810e030c0288093205a0cec19b8a26811f021c010803b018601cc0288049015a1cb44fa408781860d2c1918073018600840e6801d0d3a01242438087011e07d44bc89d903a61574a10408f810e01440ab83bf1fcd021e0288075007601cc04385f900420334024402180a253940618021069500ee061801d00e6014404784990075023e00e80730186008401dc10f01ee024c5604021803e030c039805109360afc0bd8f1f0131007e061801d00e6014435380210cf6007c024803b01ee040c960810e8077030c010867b003e023c0fa801d0092)))) (q (q (ReplayFast.packedGroup 6 0x2aaa006c00106a10016000810b0a42147c28e800515662a2c0008ab105da0d1c51940058002148400281550a3e14740068ac50a8a2a42006c51f0a3a14848a98a93080214643e08825266a28f2002c00509923bd40068011099214840028ef51e6203cc06d8e8100f2147c7c180c7295e1c8438780ab049e0dd4820835f2bc5004629080e12192405a006cf3101e614ec06480391cbe153c2a5817d20c2419c81683e1235e126ca499016800b1484027851f0286049c00294cf06e64102004c0010215001e00080ba8007000437281ec8003000c0038943000e002418b800100060a8c1a4801d0d420684a2d853527aa0dd43158011077200343a98015041a054c0c2820904e900460038151000500260008003000e00740e440018006001c1a4807b1d7600042ed80bd0d721b2c1ef4001800e000c1a48001034e0a3c00882d7001243641b58681101d00560018007069221fc39b8217037d0046003821d0005003600e83ea8013001c03a8000800f007400481bb000e14b400e8016800f000400e80090376008c00694c90352000c03d86a1275e00ac8b980290a6200441a695710d961b3c1d08007006a07c401d8465002900ee7928ec302f2395201ad3b103aa04f2003c0e1000d00ae00e8009037614bc00bc6e70023007400081bb000601ec01491f506990036000801d001253240dd800300f60774074852f0dce00a48fa4009800200740148001001205ac00e800d0022182c29780170b66552469f852d0a2200ac6bc842701f604d400e805e802f0004004800d101e005c004816b002214bc00e860b000601ec35080350c0e14b401d86290d96116201dcad304060e4c5664035801205ac008852d003a00240b580110c16005c001807b0d4234dc314803502de1b2c084403586da2bfa008c001003a1b9c81690b500de1cb4008400d816a000c6bb807f23ce4d0c08a400980120a3c01d800d0c5200d40718006806b00ec07e8000802f02dc001400d800601ec000801d0dce47d44f4400980123f9c00b800d0069005e0008009035e3d1a006c01d0b46011a004c009001a005a01ac01d038e1b9a00bc01d02663c02006c287001a005a004c283050e002400086a10292005c0d780350842011401f862b0c522bcc11d8b02808b000c00080e52aa61a84210845d050e01ec00e815915a618ac314862527862bf45a08b3d07520d64067806701e900d614380010292005c00493dd000601ec00e804502b22b4c01a836d28f600a435f4035803a00d40014045800602dc00081af050e00747ba846521362bca00bc01d16722bec2d1801680130004004803b011100260048001008a012c143828301fa007401f800115f606bc18e8003059638b41138129110a0db43858b0323364504123809c80970a1c57c40458002002400e832900d6168c0d7804515a60db401d83551eb9011647980008077000400e8028802f00740008159065207a2006c8ef0001002600e8133000207fc78040078d42029c05086070105000e00e806d0003000c000801d0016260405f852f002e25ec91f808480070074005800700060024003800112ee227c0228084801300044c04007931600060068001007627e40038174800300240258001009600ec0038a05139a12b451087532c2e199c50e404b800e012c15683492ae207cc1a1404b891e1a1c1ef80a2807700ec004404583f611f201dc6c1003a00d637380b6801b00d4303849b000e0074005803b2d36012c00682ad0a1227840f0889f05ee281413f852f037604cc1478f44801b02fc025800d03ea19a400e969b006a181c24d804525ce0b0c297945f032d0116025800d03ea00d424d806b0a5e0114161404b8076007491f800a807700d400389fb001a07d401d8c4b008b1a1c03d86070d420d24151811b032a0f7c031852d008900ee00e86692d36517c5074035806a003401d8c4a80931b9c1604041851e029201ac0410c0200d40268049030e012c0af404d808200240308007009a064415680730a5a0dbc025810c80e711448c440618d821fcc07f804d855e00ea020c049001a007424d80df008202dc228889f13b90126006803a808f0074026403b893600740b481f4803f1f5c2dd85708027119421f843d03be53a2008c01f01e9001e00384c9003a00ec00880bf008e06047f384d1050e004a023c0070076004405f8353003a011ca4180910326051a023c007002200ec7f3837b06a6132400e800b088613c47bf401382b6262a008c01d001a07d400584f10076001c26480110c061ad43738013296616c40078fe306ee40a2009c01d0dce1ad430185d30b0a01ec350868521820b7c1f6809b05a201cc05f8491299214bc1354011899201240078049000e00340fa801306a6547405f8007003a002c278803b002200ec00e800b09e2001c1a98046802314bc00e800d03ea161403d90c106a6002ca6480e900220bdc15e835703823f62008c52f0c421a8404793db0152015c22880108027012400e800d03ea01ec00584f10076001c1a984c90d42004c0438349001e02fc2978095012e194436780b10126023c04c8061299202a49394061969e0184164822281530074a64819329fa03a4b5c40998d42483ca59806120a60e840628948812f161403d86a1012d0256003800d03ea0d242c2807b0d42025404bc6cb05b9) (ReplayFast.packedGroup 6 0x5bd480b4017801a156c27486650d25005600286e7003100461438aad1fcd003e009803d001b003400b808f07d1001602080050a5e0a3c3408026800b00cc17b8011001e005400280210b45001600585f10bd2001426e851f149100560198b950a4e292a007c00b035e00749fb88250de642bc002836b001e005200ec5f108ca2072008c03305ee0074008802a803b1b04293800c802300cc03180230d8213f402f852d0019003e00e800f006605c401286cf0a5214b4008402583c600da00ec01d0c5200b4012803305ee01e404a401d803a00c2012d46b003a1a9403d83df21b24b0c084805b0bb617840458025071e07ac2b4402d801e00cc00e86c100760f7c86c92c32b4602f40aa803f001a00b4026403f806614bc0c6847712960bdc16b8d7880770254016809500f2003c297847700761f54806403b801e14bc23b809500f200cc9a680352cd6067c9c681ab0faa067201ac2f70067002412796c48063002436d402fa12a076c900821907561814017837d097e195c249805707f201648aa843301ca020402a8c8b0a0e4344126402fa12a076c90082190cfe045c08c805901aa01c2016c6c100160036006803a8027004c00b402780123f9a006c00d00370024039400d801a148c006801b0a3e0184002803f006a07e405f400d801a05ac05f808900fe06ec03780671df900360068026800b00140168532800b0014247802f005a00cc006803107be2962018c033005e012c8e08a4506d200c2019c0330096588440d907122822a4a002c0051526012c005802d150e596441386f5037604cc51682872c123d1c1a98031051d00ce332804a806318a4008402d805a00be5328355009600cc545402d809600bc549802d00365094009402f817e058c0254005809602fc0058665008a010c35688210f8a0014018802f06c2452c54a402facb600ba026ca4b148e01dc5214005808a00140e240458016134a020c01d004f002489a401589e20102009c00b004e28f400a8013146217c402285e90a46137451640458016002481681e3017d004e2f88027147a004c28f85e8802701140138a3d002a21dc00586af1046208440d88270f2e1f5c3e2914f0dea0134516840128321844232830f0a3218ecb49828b0262004a026c0270a5228f2022c5f1004e28f400a8353001e17a42948a2d008a1f2402684650a8501360138a3d06a6003c0994027817e28cc1b08a31017228b4005866526225904410881b144a1f14838835d0d2202342ce83c6802b2604519801515f201f4b5b40158cca0dac0078b390a5a0054597400b8672010c19f81f5067a0c8c00580d92ab20bdc4c586650d8a20b4377962080170cfc095833d067e002c4c089792566206c8a791b712fe009c021800b06720cfc0fa833d12f22604191806b131600646169559012100660dd81331f05002e19e833f001600649158980808b4494377925d2319010e0048006807b0cac999881b215a46fa01bc01d028900861b5800e80370da400740118012003c2c186da801f00b428f80110b9a4624293801b001e2aa40308a69045e0ccc05f400f802200b429380210b9a191c28f800f0a46462402986a3013e1772010c02d0022173400d85272312147c2918045008608b409280868023149c0168037007a008400880c8807b00f4010d5d300410046016851f001e00442ad91892ba6034c36640118a3e003c2a7803d005a147c8c484bb01ca148c06081cb0a9e14ec01b804f20ce3cc477a85dd00225c8a022c011152900f601e802d0a4e0fc401b403d805a147c293918902822ca40fb95eb006e060ca7381fd027d008601685270221007636b801b801a148c016865300364c14293801d007a57ac010403da28a03e2010c2330c521a1403490f8803b003400d85270ca64c1411986290a461a149a195452bd651cc13d401b801a00b400d801d260e008200dc01d0036574a00ec00d005a3f9c340801b8a4e0036343800d034900567f8914c801b1b2c343801b005200342848014801b1b2c343800d01a2405a006c6cb001a1a1434385b9277241fca3885dc80371b2c36b86850d0e194c32396ad063251ac18d819903fa08e409f80d126864d3c00d93b900ca45cc07d80ef090258e200dd02d22e649d4877803d030100560d89066801b0074006868703490036343800d0a4e28c2006c68700820074343800d002a00b40d2401586d2006c34383430ca64c140aa96ad0646119c022844913f5003632996ad003a06dc006802900150036343800d0d0a1944323804d00220a9400a404da7fe01842ff87f51046208438487d70f8a0a1ca208a1f19c90076343809700c214bc0268045003a06bc0ea40978d0e010432996ad0a761a14343802912fe099450040418012010204ac0092059000600680012059024e1ff87e728c101ce03996c0808f01740234001800226da047c001039d022600081a2810f00042554083800205ca03fc001041501e60008176806300040184075800259ca039c00115b101be00091d280d70004372406780020d3a031c001173101860008aaa80bf00045c8404d8002324a025c0011521011e0008988808b0004501403f80022ac201dc001158900e60008a22806b0004539402b80022e7a011c00116fd00760008b34802f000451d4015800232da008c0010a76147c5448aa307ca)) (q (ReplayFast.packedGroup 3 0x24c07380d725fe006602e914b0109005e021800905465a12009c0430012487c0c04011801a005c0218005002a0024008898b0cca004c15182c12b6e002cb0b815514422ccc25681b88023010c00a8009002600440c095a30646239200bc043000a057200ac043000a011c01c401380125a12008c011002a004c00483530582424441686ef27ed004e009800c802b003400d801380120d9c0034011800a010a007c28700164734411866d003e1724a1e400d801e004400a8a75001a17c433292cd001220843e2943702be46240e18012802b1c7c00640118012004c00a8011001a002c98888210f8a004c1438fe7002e) (q (ReplayFast.packedGroup 2 0x20c0064003801a0024014806d000e556400280030e3e0122000c0430012003400083670301000600a80130022010c0028009001600d41198051000201d40aa815d0126039c00c898b166627e4007802f1439004e00481810022010c00680172b6e05940aa80ed00260c8c00a859d000a0024028800102ba) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33976 : (runProg 6 (evenMask 217) (s33976,get4 s33976 0) p33976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s33976 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R (R Z7704 u28 28) u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4871 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5524 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4068 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u56 Z1186 56),(R Z4996 u15 15),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2082 u120 120),Z5707,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2981 121),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z5113 u86 86),Z1470,Z1470⟩,⟨Z2270,Z5841,Z2270,Z2270⟩,⟨Z3359,(R (R Z7303 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z664,(R (R (R Z4760 u78 78) u86 86) u109 109),Z664,Z664⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5267,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2609,Z6322,Z2609,Z2609⟩,⟨Z3641,(R (R Z7484 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7754,(R u65 Z32 65)⟩,⟨Z1023,(R Z4897 u78 78),Z1023,Z1023⟩,⟨Z1954,Z5546,Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R (R Z6775 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4116 u15 15),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5020 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4570,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1499,(R Z5147 u86 86),Z1499,Z1499⟩,⟨(R u111 Z2434 111),Z6010,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3427,(R (R Z7379 u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u111 Z747 111),(R Z4782 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1743,Z5297,Z1743,Z1743⟩,⟨(R u60 Z2668 60),Z6430,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3707,(R (R Z7587 u28 28) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3977 u78 78) u86 86),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z4923 u15 15),Z1088,Z1088⟩,⟨(R Z2002 u47 47),Z5570,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6829 u28 28),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z333,(R Z4182 u86 86),Z333,Z333⟩,⟨Z1317,(R Z5046 u15 15),Z1317,Z1317⟩,⟨(R Z2185 u110 110),(R Z5766 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3211,(R (R Z7148 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),Z4667,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1517,(R (R Z5171 u86 86) u109 109),Z1517,Z1517⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6122,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3503,Z7424,Z3503,Z3503⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4817 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1789,(R Z5355 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6502 u28 28),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3739,(R (R Z7648 u46 46) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4025 u78 78),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u68 Z166 68)⟩,⟨Z1158,(R Z4951 u15 15),Z1158,Z1158⟩,⟨(R u56 Z2033 56),Z5670,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2945 121),(R Z6883 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4290,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R Z5077 u86 86),Z1340,Z1340⟩,⟨(R u111 Z2228 111),Z5800,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7215,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4740 u15 15) u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u27 Z1566 27),Z5225,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6226,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3577,(R (R Z7449 u46 46) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z914,(R Z4850 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),Z5383,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R (R Z6614 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3787,(R (R Z7678 u46 46) u110 110),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R (R Z7717 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z4877 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5531,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6716,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4082 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5003 u15 15),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),Z7053,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1474,(R Z5129 u86 86),Z1474,Z1474⟩,⟨(R Z2289 u124 124),Z5855,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3382,(R (R Z7339 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨Z733,(R (R Z4766 u78 78) u86 86),Z733,Z733⟩,⟨(R u1 Z1663 1),Z5271,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u59 59),Z6342,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,Z7761,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4907 u15 15) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,Z5552,Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z6783,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R Z4124 u86 86),Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5024 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z5741,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7107 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4594,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1503 32),(R Z5151 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2444 111),Z6034,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3445,Z7386,Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4788 u78 78),Z758,Z758⟩,⟨Z1750,Z5328,Z1750,Z1750⟩,⟨(R u60 (R u56 Z2677 56) 60),Z6462,(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,⟨Z3713,(R Z7622 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3984 u78 78),(R (R Z7813 u46 46) u110 110),(R u4 Z144 4)⟩,⟨Z1100,(R Z4928 u15 15),Z1100,Z1100⟩,⟨Z2010,Z5579,Z2010,Z2010⟩,⟨(R u121 Z2932 121),(R (R Z6838 u28 28) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1325,(R Z5059 u86 86),Z1325,Z1325⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨(R (R Z3237 u47 47) u59 59),(R (R Z7163 u46 46) u110 110),(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨(R u68 Z583 68),Z4676,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,(R Z5178 u86 86),Z1533,Z1533⟩,⟨(R u111 Z2486 111),Z6150,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3530,Z7432,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R Z4821 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5363,Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z6515 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3759,Z7655,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4031 u78 78),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u68 Z170 68)⟩,⟨Z1163,(R Z4970 u15 15),Z1163,Z1163⟩,⟨(R u56 Z2044 56),Z5675,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z6942 u46 46) u110 110),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4390 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5081 u86 86),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2242,Z5806,Z2242,Z2242⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z7244 u28 28) u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4744 u15 15) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1594,Z5229,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6250 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R Z7460 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u27 Z932 27),(R Z4854 u78 78),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u68 Z1851 68),(R Z5395 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R Z7687 u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R (R (R Z7723 u28 28) u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4883 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z5535,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6737 u28 28),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z228,(R (R Z4090 u15 15) u109 109),Z228,Z228⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5010 u15 15),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2117 121),Z5719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z7067 u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z461,Z4530,Z461,Z461⟩,⟨Z1479,(R Z5136 u86 86),Z1479,Z1479⟩,⟨(R Z2293 u124 124),Z5962,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3390,(R (R (R Z7349 u28 28) u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨Z739,(R Z4772 u78 78),Z739,Z739⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6374,Z2649,Z2649⟩,⟨Z3677,(R (R Z7553 u46 46) u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R Z7781 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4912 u15 15) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u110 110),Z5558,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6792 u64 64),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z315,(R Z4135 u86 86),Z315,Z315⟩,⟨Z1294,(R (R Z5034 u15 15) u109 109),Z1294,Z1294⟩,⟨Z2166,Z5754,Z2166,Z2166⟩,⟨(R Z3183 u46 46),(R Z7119 u28 28),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z545 u91 91),Z4616,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1508,(R Z5158 u86 86),Z1508,Z1508⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z6058 u28 28),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3470,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R u32 Z777 32),(R Z4792 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1762,(R Z5332 u109 109),Z1762,Z1762⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z6478 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3725,(R Z7635 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3996 u78 78),(R Z7822 u64 64),(R u4 Z156 4)⟩,⟨Z1132,(R Z4935 u15 15),Z1132,Z1132⟩,⟨(R u111 Z2014 111),Z5654,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2937 121),(R Z6855 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4220,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1330,(R Z5064 u86 86),Z1330,Z1330⟩,⟨(R (R Z2212 u47 47) u59 59),Z5778,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨Z3246,Z7173,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z590 68),Z4702,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5192 u86 86),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u111 Z2490 111),Z6174,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3563,(R Z7436 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z4839 u78 78),Z864,Z864⟩,⟨Z1817,Z5367,Z1817,Z1817⟩,⟨(R u53 Z2736 53),(R Z6526 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3763,(R Z7666 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4045 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R Z4974 u15 15),Z1176,Z1176⟩,⟨Z2060,(R Z5681 u109 109),Z2060,Z2060⟩,⟨(R u57 Z2953 57),(R Z6970 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5103 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2248 60),(R Z5821 u109 109),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3333,(R (R Z7279 u46 46) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4750 u15 15) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5247,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2581,(R (R Z6278 u46 46) u110 110),Z2581,Z2581⟩,⟨Z3614,Z7472,Z3614,Z3614⟩⟩,⟨⟨Z950,(R (R Z4860 u78 78) u109 109),Z950,Z950⟩,⟨(R u68 Z1859 68),Z5402,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6666,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3828,(R Z7692 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R (R Z7732 u28 28) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4889 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5542,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6747 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R Z4098 u15 15),Z249,Z249⟩,⟨Z1235,(R Z5014 u15 15),Z1235,Z1235⟩,⟨(R Z2131 u109 109),(R Z5726 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7076,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z482,Z4554,Z482,Z482⟩,⟨Z1495,(R (R Z5140 u86 86) u109 109),Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u47 47),Z5982,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3418,(R (R Z7358 u46 46) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z743,(R (R Z4776 u78 78) u109 109),Z743,Z743⟩,⟨Z1712,(R Z5290 u109 109),Z1712,Z1712⟩,⟨Z2663,Z6394,Z2663,Z2663⟩,⟨Z3686,(R (R Z7574 u46 46) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3973 u15 15) u78 78),(R Z7786 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4916 u15 15) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,(R Z5564 u109 109),Z1981,Z1981⟩,⟨(R (R u56 Z2885 56) u64 64),Z6823,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z328,(R (R Z4158 u86 86) u109 109),Z328,Z328⟩,⟨(R Z1311 u28 28),(R Z5040 u15 15),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2178,Z5760,Z2178,Z2178⟩,⟨Z3206,(R (R Z7133 u46 46) u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z555 4),(R Z4644 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1513 32),(R (R Z5165 u86 86) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R (R Z6086 u46 46) u110 110),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3491,Z7411,Z3491,Z3491⟩⟩,⟨⟨(R Z806 u78 78),(R Z4798 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1776,Z5339,Z1776,Z1776⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6493 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3733,(R Z7641 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4018 u78 78) u109 109),(R Z7832 u64 64),(R u68 Z162 68)⟩,⟨Z1151,(R Z4941 u15 15),Z1151,Z1151⟩,⟨(R u111 Z2023 111),Z5663,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2941 121),(R Z6873 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R Z5071 u86 86),Z1336,Z1336⟩,⟨(R u111 Z2221 111),(R Z5790 u109 109),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u111 Z3257 111),Z7196,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z609,(R (R Z4734 u15 15) u78 78),Z609,Z609⟩,⟨(R u32 Z1557 32),Z5201,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2500,(R Z6190 u28 28),Z2500,Z2500⟩,⟨Z3570,(R Z7442 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z894,(R Z4843 u78 78),Z894,Z894⟩,⟨(R u4 Z1827 4),Z5375,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z6550,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3780,Z7673,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4052 u15 15) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R Z4992 u15 15),Z1180,Z1180⟩,⟨Z2078,Z5691,Z2078,Z2078⟩,⟨(R u121 Z2977 121),(R (R (R Z6988 u28 28) u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4474,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5107 u86 86) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2259 60),(R Z5827 u109 109),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z4756 u78 78) u86 86),Z657,Z657⟩,⟨(R u32 Z1609 32),Z5257,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2600,Z6302,Z2600,Z2600⟩,⟨Z3619,(R Z7478 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z967 u91 91),(R Z4867 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z5417,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3832,(R Z7699 u28 28),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R (R (R Z7708 u28 28) u46 46) u110 110),(R u1 Z6 1)⟩,⟨(R u4 Z976 4),(R Z4874 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5525,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R (R (R Z6699 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4076 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z5000 u15 15),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨(R u121 Z2982 121),(R Z7036 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R Z5114 u86 86),Z1471,Z1471⟩,⟨Z2272,Z5842,Z2272,Z2272⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩,⟨⟨Z666,(R (R Z4761 u78 78) u86 86),Z666,Z666⟩,⟨(R (R u32 Z1630 32) u64 64),Z5268,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2610,Z6326,Z2610,Z2610⟩,⟨Z3642,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R (R Z7755 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4903 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z5549,Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z6777,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4118 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R (R Z5021 u15 15) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7084 u28 28),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1500,(R Z5148 u86 86),Z1500,Z1500⟩,⟨(R u111 Z2435 111),(R (R Z6014 u46 46) u110 110),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3430,Z7381,Z3430,Z3430⟩⟩,⟨⟨(R u111 Z749 111),(R Z4783 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1744,Z5298,Z1744,Z1744⟩,⟨Z2670,(R (R Z6434 u46 46) u110 110),Z2670,Z2670⟩,⟨Z3708,(R Z7604 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3978 u78 78) u86 86),(R Z7802 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z4925 u15 15),Z1093,Z1093⟩,⟨(R Z2003 u47 47),Z5571,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6830 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R Z4186 u86 86),Z334,Z334⟩,⟨Z1319,(R Z5050 u15 15),Z1319,Z1319⟩,⟨Z2186,(R Z5767 u109 109),Z2186,Z2186⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),Z7158,(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4670,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,(R Z5172 u86 86),Z1518,Z1518⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6126 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3505,Z7428,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4818 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z5356,Z1802,Z1802⟩,⟨(R u53 Z2726 53),(R Z6510 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3741,Z7650,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4026 u78 78),(R Z7842 u64 64),(R u68 Z167 68)⟩,⟨Z1160,(R Z4967 u15 15),Z1160,Z1160⟩,⟨(R u56 Z2036 56),Z5671,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1352 27),(R Z5078 u86 86),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u111 Z2232 111),Z5801,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7220,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z637,(R (R Z4741 u15 15) u78 78),Z637,Z637⟩,⟨Z1568,Z5226,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6234,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,(R Z7452 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4851 u78 78) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1837 4),Z5389,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3789,Z7680,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7718 u28 28),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4878 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z5532,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z4084 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z5004 u15 15) u109 109),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u57 Z2100 57),Z5715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7057 u28 28),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1475,(R (R Z5130 u86 86) u109 109),Z1475,Z1475⟩,⟨Z2290,Z5856,Z2290,Z2290⟩,⟨Z3384,(R Z7342 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z734,(R (R Z4767 u78 78) u86 86),Z734,Z734⟩,⟨(R u65 Z1689 65),Z5275,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u59 59),(R Z6346 u64 64),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3672,(R Z7512 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R (R Z7764 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4909 u15 15) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1971 u110 110),Z5553,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2848 117),Z6787,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4126 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5027 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z5742,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3180 u64 64),(R (R Z7114 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨(R u32 Z1504 32),(R Z5155 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2445 111),Z6042,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3446,(R Z7387 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z770 32),(R Z4789 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1755,Z5329,Z1755,Z1755⟩,⟨(R u60 (R u56 Z2683 56) 60),Z6466,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,⟨Z3716,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3986 u78 78),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u4 Z148 4)⟩,⟨Z1101,(R (R Z4929 u15 15) u109 109),Z1101,Z1101⟩,⟨(R u111 Z2011 111),Z5580,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2933 121),Z6843,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4210,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1326,(R Z5061 u86 86),Z1326,Z1326⟩,⟨Z2193,Z5773,Z2193,Z2193⟩,⟨(R u111 Z3243 111),(R (R Z7168 u46 46) u110 110),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u68 Z586 68),Z4686,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5181 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u111 Z2487 111),(R (R Z6153 u46 46) u110 110),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3531,(R Z7433 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z4824 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5364,Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R (R (R Z6517 u28 28) u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3760,(R (R Z7656 u46 46) u110 110),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4032 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R (R Z4971 u15 15) u109 109),Z1165,Z1165⟩,⟨(R u56 Z2047 56),Z5678,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6945 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z379 68),Z4394,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5082 u86 86),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2243,Z5816,Z2243,Z2243⟩,⟨Z3319,(R (R Z7247 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4745 u15 15) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1595,Z5230,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6254,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R (R Z7464 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u27 Z935 27),(R Z4857 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1853 68),(R Z5396 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R (R Z6657 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3823,(R Z7688 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R (R Z7726 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4884 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6738,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z242,(R (R Z4092 u15 15) u109 109),Z242,Z242⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5011 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z7070,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z462,Z4546,Z462,Z462⟩,⟨Z1481,(R Z5137 u86 86),Z1481,Z1481⟩,⟨(R Z2294 u124 124),Z5966,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3412,(R (R Z7352 u28 28) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u111 Z740 111),(R Z4773 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6378,Z2658,Z2658⟩,⟨Z3680,(R Z7556 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,Z7782,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),(R Z5559 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z6795 u28 28),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z321,(R Z4136 u86 86),Z321,Z321⟩,⟨Z1296,(R (R Z5035 u15 15) u109 109),Z1296,Z1296⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨Z3197,(R (R (R Z7124 u28 28) u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z546,(R Z4622 u109 109),Z546,Z546⟩,⟨Z1510,(R Z5159 u86 86),Z1510,Z1510⟩,⟨(R u111 (R Z2449 u109 109) 111),Z6074,(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3471,(R Z7397 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u32 Z778 32),(R Z4793 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1763,Z5333,Z1763,Z1763⟩,⟨(R (R Z2714 u120 120) u124 124),Z6486,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3727,(R Z7637 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),Z7825,(R u4 Z158 4)⟩,⟨Z1134,(R Z4936 u15 15),Z1134,Z1134⟩,⟨(R u111 Z2018 111),Z5656,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2938 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1331,(R (R Z5065 u86 86) u109 109),Z1331,Z1331⟩,⟨(R (R Z2215 u47 47) u59 59),Z5782,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨(R u111 Z3247 111),Z7176,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u68 Z592 68),Z4730,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨Z2497,Z6178,Z2497,Z2497⟩,⟨Z3564,(R Z7438 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z882,(R Z4840 u78 78),Z882,Z882⟩,⟨Z1818,Z5372,Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R (R Z6529 u28 28) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3775,Z7668,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z175,(R Z4046 u78 78),Z175,Z175⟩,⟨Z1177,(R Z4977 u15 15),Z1177,Z1177⟩,⟨Z2067,(R Z5685 u109 109),Z2067,Z2067⟩,⟨(R u57 Z2954 57),Z6976,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5104 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2249,(R Z5822 u109 109),Z2249,Z2249⟩,⟨Z3337,(R Z7282 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R Z4751 u78 78) u86 86),Z653,Z653⟩,⟨(R (R Z1602 u91 91) u96 96),Z5248,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3615,(R Z7473 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z956,(R Z4861 u78 78),Z956,Z956⟩,⟨(R u68 Z1860 68),Z5403,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6669 u64 64),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3829,(R (R (R Z7693 u28 28) u46 46) u110 110),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7740 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4892 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1945 u46 46),(R Z5543 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),Z6749,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R Z4100 u15 15),Z250,Z250⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5015 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2136,(R Z5730 u109 109),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7077,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4562,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1496,(R Z5141 u86 86),Z1496,Z1496⟩,⟨(R Z2320 u46 46),Z5990,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,(R Z7361 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u111 Z744 111),(R Z4777 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1729,(R Z5291 u109 109),Z1729,Z1729⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3689,(R Z7577 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3974 u15 15) u78 78),(R (R Z7787 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,(R (R Z4919 u15 15) u86 86),Z1077,Z1077⟩,⟨Z1984,(R Z5565 u109 109),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R (R Z6825 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z329,(R Z4162 u86 86),Z329,Z329⟩,⟨Z1313,(R Z5041 u15 15),Z1313,Z1313⟩,⟨Z2182,(R Z5761 u109 109),Z2182,Z2182⟩,⟨(R Z3207 u110 110),Z7135,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),Z4650,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1514 32),(R (R Z5166 u86 86) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3495,(R Z7412 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4814 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1777,Z5352,Z1777,Z1777⟩,⟨(R u53 Z2721 53),(R Z6495 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,(R (R Z7642 u28 28) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4020 u78 78) u109 109),(R (R Z7833 u46 46) u110 110),(R u68 Z163 68)⟩,⟨Z1152,(R Z4942 u15 15),Z1152,Z1152⟩,⟨Z2026,(R Z5664 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R (R Z6874 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4250,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R Z5072 u86 86),Z1337,Z1337⟩,⟨(R u111 Z2222 111),(R Z5794 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3259,Z7197,Z3259,Z3259⟩⟩,⟨⟨Z618,(R (R Z4735 u15 15) u78 78),Z618,Z618⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5207,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2506 u110 110),Z6206,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3572,(R (R Z7443 u28 28) u64 64),Z3572,Z3572⟩⟩,⟨⟨Z899,(R Z4844 u78 78),Z899,Z899⟩,⟨(R u4 Z1828 4),Z5376,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R (R Z6554 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3783,(R (R Z7674 u46 46) u110 110),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4056 u15 15),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1181,(R Z4993 u15 15),Z1181,Z1181⟩,⟨(R Z2079 u120 120),Z5692,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2978 121),(R (R Z6991 u28 28) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5108 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u60 Z2261 60),(R Z5830 u109 109),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3352,(R Z7296 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z658,(R (R Z4757 u78 78) u86 86),Z658,Z658⟩,⟨(R u32 Z1614 32),Z5259,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2605,(R Z6306 u28 28),Z2605,Z2605⟩,⟨Z3620,(R (R Z7479 u46 46) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4868 u78 78) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z6685 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3833,(R Z7700 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7711 u28 28) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4875 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z5526,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4078 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),(R Z5001 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2086 57),(R Z5709 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z5127 u86 86),Z1472,Z1472⟩,⟨Z2279,Z5845,Z2279,Z2279⟩,⟨Z3375,(R Z7306 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z669,(R (R Z4762 u78 78) u86 86),Z669,Z669⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5269 u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2611,Z6330,Z2611,Z2611⟩,⟨Z3644,(R Z7488 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z4904 u15 15) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z5550,Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z6781,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4120 u15 15),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R Z5022 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z5737,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7085,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4586,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1501 32),(R (R Z5149 u86 86) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2436 111),Z6022,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3441,Z7383,Z3441,Z3441⟩⟩,⟨⟨(R u111 Z750 111),(R Z4785 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1746,Z5302,Z1746,Z1746⟩,⟨(R u60 (R u56 Z2671 56) 60),Z6442,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,⟨Z3710,(R Z7617 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3980 u78 78) u86 86),(R Z7807 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,(R Z4926 u15 15),Z1097,Z1097⟩,⟨(R u111 Z2005 111),Z5572,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z6831 u28 28),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,(R Z5056 u15 15),Z1320,Z1320⟩,⟨(R Z2187 u110 110),Z5768,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3233 u59 59) u64 64),(R (R Z7159 u46 46) u110 110),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4672,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1519,(R Z5176 u86 86),Z1519,Z1519⟩,⟨(R (R Z2480 u46 46) u64 64),Z6142,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3527,Z7429,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4819 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5357,Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z6513 u28 28),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3756,(R Z7651 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4027 u78 78),(R (R Z7844 u46 46) u110 110),(R u68 Z168 68)⟩,⟨Z1161,(R Z4968 u15 15),Z1161,Z1161⟩,⟨(R u56 Z2038 56),Z5673,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6934,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1353 27),(R Z5079 u86 86),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u111 Z2234 111),Z5802,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7225,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z639,(R (R Z4742 u15 15) u78 78),Z639,Z639⟩,⟨(R u27 Z1571 27),(R Z5227 u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6238,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩,⟨⟨(R Z916 u86 86),(R Z4852 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5390 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R (R Z6638 u46 46) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3801,(R (R Z7683 u46 46) u110 110),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R (R Z7719 u28 28) u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z4881 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z5533,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6732,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4086 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5005 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2102 57),Z5716,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 Z3066 60),Z7058,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z440,(R Z4522 u109 109),Z440,Z440⟩,⟨Z1476,(R Z5131 u86 86),Z1476,Z1476⟩,⟨(R Z2291 u124 124),Z5862,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3385,(R Z7343 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u111 Z735 111),(R Z4768 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u65 Z1692 65),Z5276,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2639 u59 59),Z6350,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3674,(R Z7513 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4910 u15 15) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1972 u110 110),Z5554,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2871 56),(R (R Z6789 u46 46) u110 110),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4133 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5028 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2162 u46 46),Z5752,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7117 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4604,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1505,(R Z5156 u86 86),Z1505,Z1505⟩,⟨(R u111 Z2446 111),Z6046,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3451,(R (R Z7388 u46 46) u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z772 32),(R Z4790 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1760,Z5330,Z1760,Z1760⟩,⟨(R u60 (R u56 Z2684 56) 60),Z6470,(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,⟨Z3719,(R Z7633 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3988 u78 78),(R Z7817 u64 64),(R u4 Z152 4)⟩,⟨Z1102,(R Z4930 u15 15),Z1102,Z1102⟩,⟨(R u111 Z2012 111),Z5586,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2934 121),(R (R Z6844 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4212,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1327,(R Z5062 u86 86),Z1327,Z1327⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨Z3244,(R (R (R Z7169 u46 46) u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),Z4690,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5182 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2488 111),(R (R Z6154 u46 46) u110 110),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3534,(R Z7434 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4825 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5365 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R (R (R Z6518 u28 28) u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3761,(R Z7659 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4042 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,(R Z4972 u15 15),Z1167,Z1167⟩,⟨Z2052,Z5679,Z2052,Z2052⟩,⟨(R u57 Z2951 57),Z6964,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5086 u86 86),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u60 Z2245 60),(R Z5817 u109 109),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3323,(R Z7264 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4746 u15 15) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1599,Z5233,Z1599,Z1599⟩,⟨Z2560,Z6274,Z2560,Z2560⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩,⟨⟨Z940,(R Z4858 u78 78),Z940,Z940⟩,⟨(R u68 Z1854 68),Z5397,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R (R Z6658 u46 46) u110 110),Z2753,Z2753⟩,⟨Z3826,(R Z7689 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R (R (R Z7728 u28 28) u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4887 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z5540,Z1928,Z1928⟩,⟨(R u53 Z2817 53),(R (R Z6744 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z243,(R Z4094 u15 15),Z243,Z243⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5012 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7071 u28 28),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z464,Z4549,Z464,Z464⟩,⟨Z1485,(R Z5138 u86 86),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u47 47),Z5974,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3413,Z7353,Z3413,Z3413⟩⟩,⟨⟨(R u111 Z741 111),(R Z4774 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u65 Z1703 65),(R Z5285 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6382,Z2660,Z2660⟩,⟨Z3683,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R (R Z7783 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4914 u15 15) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1976 u110 110),(R Z5560 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6818 u28 28),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z323,(R Z4142 u86 86),Z323,Z323⟩,⟨Z1305,(R Z5036 u15 15),Z1305,Z1305⟩,⟨Z2176,Z5756,Z2176,Z2176⟩,⟨Z3199,(R (R Z7127 u28 28) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),(R Z4626 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1511 32),(R Z5163 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R Z2450 u109 109) 111),Z6078,(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3472,(R Z7400 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u15 15),(R Z4794 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1764,Z5335,Z1764,Z1764⟩,⟨(R Z2716 u124 124),(R Z6489 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3729,(R Z7638 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4010 u78 78),(R Z7826 u64 64),(R u68 Z160 68)⟩,⟨Z1135,(R Z4938 u15 15),Z1135,Z1135⟩,⟨(R u111 Z2020 111),Z5657,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2939 121),Z6869,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1333,(R Z5066 u86 86),Z1333,Z1333⟩,⟨(R u111 Z2216 111),Z5788,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u111 Z3254 111),(R (R Z7184 u46 46) u110 110),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z599,Z4732,Z599,Z599⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5198,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2498,Z6182,Z2498,Z2498⟩,⟨Z3566,(R Z7439 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z887,(R (R Z4841 u78 78) u109 109),Z887,Z887⟩,⟨(R u4 Z1822 4),Z5373,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),(R (R Z6530 u28 28) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3776,(R (R Z7669 u46 46) u110 110),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4048 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R Z4978 u15 15),Z1178,Z1178⟩,⟨Z2071,(R Z5686 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2955 57),(R (R Z6978 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4420,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5105 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2254 60),(R Z5823 u109 109),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3339,(R (R (R Z7289 u46 46) u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R Z4752 u78 78) u86 86),Z654,Z654⟩,⟨(R (R Z1604 u91 91) u96 96),Z5249,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,Z6294,Z2585,Z2585⟩,⟨Z3616,(R (R Z7475 u46 46) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R Z964 u91 91),(R Z4862 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z5407,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6670 u64 64),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3830,(R (R Z7696 u28 28) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7744 u46 46) u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4893 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),Z5544,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),Z6764,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R Z4104 u15 15),Z251,Z251⟩,⟨(R u57 Z1242 57),(R Z5016 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5731 u109 109),Z2138,Z2138⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7078 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4564,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1497,(R Z5142 u86 86),Z1497,Z1497⟩,⟨(R u111 Z2432 111),Z6002,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3424,(R (R Z7366 u46 46) u110 110),Z3424,Z3424⟩⟩,⟨⟨Z745,(R Z4778 u78 78),Z745,Z745⟩,⟨Z1734,Z5293,Z1734,Z1734⟩,⟨Z2666,(R Z6406 u28 28),Z2666,Z2666⟩,⟨Z3691,(R (R (R Z7584 u28 28) u46 46) u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3975 u15 15) u78 78),(R Z7790 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R (R Z4920 u15 15) u86 86),Z1079,Z1079⟩,⟨(R Z1998 u47 47),Z5566,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z6827,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z330,(R Z4166 u86 86),Z330,Z330⟩,⟨(R Z1314 u28 28),(R Z5042 u15 15),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2183 u110 110),(R Z5762 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3208 u110 110),(R Z7136 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z561 4),Z4665,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1515 32),(R (R Z5167 u86 86) u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2472,Z6106,Z2472,Z2472⟩,⟨Z3498,Z7421,Z3498,Z3498⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4815 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z6497 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3737,Z7643,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4022 u78 78),(R Z7836 u64 64),(R u68 Z164 68)⟩,⟨Z1153,(R Z4945 u15 15),Z1153,Z1153⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R (R Z6879 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4274,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R Z5074 u86 86),Z1338,Z1338⟩,⟨Z2224,(R Z5795 u109 109),Z2224,Z2224⟩,⟨Z3293,(R (R Z7198 u46 46) u110 110),Z3293,Z3293⟩⟩,⟨⟨Z619,(R (R Z4737 u15 15) u78 78),Z619,Z619⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5223,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6214,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7444,Z3574,Z3574⟩⟩,⟨⟨(R Z911 u86 86),(R Z4848 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1833 4),Z5381,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6581,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3784,Z7676,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4058 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z4994 u15 15) u109 109),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z5693,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2979 121),(R Z7008 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4482 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5109 u86 86),Z1447,Z1447⟩,⟨Z2264,(R Z5837 u109 109),Z2264,Z2264⟩,⟨Z3353,Z7297,Z3353,Z3353⟩⟩,⟨⟨Z660,(R (R Z4758 u78 78) u86 86),Z660,Z660⟩,⟨(R u32 Z1620 32),Z5261,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2607,Z6314,Z2607,Z2607⟩,⟨Z3633,Z7481,Z3633,Z3633⟩⟩,⟨⟨(R Z969 u91 91),(R Z4869 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),Z5522,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z6694 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3835,(R (R (R Z7701 u28 28) u46 46) u110 110),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R (R (R Z7714 u28 28) u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z4876 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5527,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z6710 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4080 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z5002 u15 15),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3037 121),Z7048,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4514,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R Z5128 u86 86),Z1473,Z1473⟩,⟨Z2281,Z5852,Z2281,Z2281⟩,⟨Z3376,Z7330,Z3376,Z3376⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4763 u78 78) u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5270,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2623,(R (R Z6334 u46 46) u110 110),Z2623,Z2623⟩,⟨Z3651,(R Z7501 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R (R Z7759 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z4905 u15 15) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,(R Z5551 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z6782 u28 28),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4122 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R Z5023 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2158 u46 46),Z5738,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3158,(R (R Z7091 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z526,(R Z4590 u109 109),Z526,Z526⟩,⟨(R u32 Z1502 32),(R Z5150 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2437 111),Z6030,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3443,(R (R Z7384 u46 46) u110 110),Z3443,Z3443⟩⟩,⟨⟨Z752,(R Z4787 u78 78),Z752,Z752⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u56 Z2673 56),(R Z6449 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3712,Z7621,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R Z7811 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z4927 u15 15),Z1098,Z1098⟩,⟨(R u111 Z2008 111),Z5576,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2930 121),(R (R (R Z6835 u28 28) u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1322,(R Z5057 u86 86),Z1322,Z1322⟩,⟨(R Z2188 u110 110),Z5769,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z7162 u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1520,(R Z5177 u86 86),Z1520,Z1520⟩,⟨(R u111 Z2485 111),Z6146,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3528,(R (R Z7430 u46 46) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4820 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5362,Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z6514 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3758,Z7654,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4028 u78 78),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u68 Z169 68)⟩,⟨Z1162,(R Z4969 u15 15),Z1162,Z1162⟩,⟨(R u56 Z2040 56),Z5674,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6940,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z377 68),Z4382,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1358 27),(R (R Z5080 u86 86) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2239,Z5805,Z2239,Z2239⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7237 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4743 u15 15) u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1593,Z5228,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6246,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R (R Z7457 u46 46) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z917,(R Z4853 u78 78),Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z5391 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3803,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7722 u28 28) u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z5534 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6733,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z225,(R Z4088 u15 15),Z225,Z225⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5006 u15 15),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2112 121),Z5718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7064 u46 46) u110 110),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨Z1478,(R Z5132 u86 86),Z1478,Z1478⟩,⟨(R Z2292 u124 124),Z5954,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3386,(R Z7344 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u111 Z738 111),(R Z4770 u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u65 Z1694 65),Z5278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z6358 u28 28),Z2648,Z2648⟩,⟨Z3675,(R (R Z7521 u28 28) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R Z7768 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4911 u15 15) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,Z5557,Z1973,Z1973⟩,⟨(R u56 Z2878 56),Z6791,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z310,(R Z4134 u86 86),Z310,Z310⟩,⟨Z1288,(R (R Z5029 u15 15) u109 109),Z1288,Z1288⟩,⟨Z2164,(R Z5753 u109 109),Z2164,Z2164⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7118 u28 28),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4614,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1506,(R (R Z5157 u86 86) u109 109),Z1506,Z1506⟩,⟨(R u111 Z2447 111),Z6054,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3469,(R (R Z7393 u46 46) u110 110),Z3469,Z3469⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4791 u78 78) u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1761,Z5331,Z1761,Z1761⟩,⟨Z2696,Z6474,Z2696,Z2696⟩,⟨Z3722,(R Z7634 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3994 u78 78),(R (R Z7819 u46 46) u110 110),(R u4 Z154 4)⟩,⟨Z1129,(R Z4931 u15 15),Z1129,Z1129⟩,⟨Z2013,Z5653,Z2013,Z2013⟩,⟨(R u121 Z2936 121),(R (R Z6852 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4214,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5063 u86 86),Z1328,Z1328⟩,⟨(R (R Z2210 u47 47) u59 59),Z5777,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u111 Z3245 111),(R Z7172 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u68 Z589 68),Z4692,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5186 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u111 Z2489 111),Z6170,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3540,(R Z7435 u28 28),Z3540,Z3540⟩⟩,⟨⟨Z859,(R Z4838 u78 78),Z859,Z859⟩,⟨Z1816,Z5366,Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R (R (R Z6519 u28 28) u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3762,(R (R Z7663 u46 46) u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4044 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,(R Z4973 u15 15),Z1174,Z1174⟩,⟨Z2058,(R Z5680 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2952 57),Z6969,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5087 u86 86),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2246,(R Z5818 u109 109),Z2246,Z2246⟩,⟨Z3331,(R Z7277 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4749 u15 15) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5234,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2576,(R (R Z6277 u46 46) u110 110),Z2576,Z2576⟩,⟨Z3613,(R (R Z7470 u46 46) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z944,(R Z4859 u78 78),Z944,Z944⟩,⟨(R u68 Z1857 68),Z5401,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z6659 u46 46) u110 110),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3827,(R Z7691 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4888 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨(R u53 Z2818 53),Z6746,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4096 u15 15),Z248,Z248⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5013 u15 15) u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5725 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7072,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z476,Z4551,Z476,Z476⟩,⟨Z1487,(R Z5139 u86 86),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u47 47),Z5978,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩,⟨⟨Z742,(R Z4775 u78 78),Z742,Z742⟩,⟨Z1706,(R Z5286 u109 109),Z1706,Z1706⟩,⟨Z2661,(R (R Z6386 u46 46) u110 110),Z2661,Z2661⟩,⟨Z3684,(R Z7567 u28 28),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z3898 u15 15),Z7785,Z88⟩,⟨(R u117 Z1067 117),(R (R Z4915 u15 15) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z5561 u109 109),Z1977,Z1977⟩,⟨(R (R u56 Z2884 56) u64 64),Z6819,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z327,(R Z4150 u86 86),Z327,Z327⟩,⟨(R Z1310 u28 28),(R Z5037 u15 15),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨(R Z3205 u110 110),Z7132,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4642 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1512 32),(R Z5164 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 (R Z2451 u109 109) 111),Z6082,(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3475,(R (R Z7407 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4797 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,Z5338,Z1765,Z1765⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6491 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3730,(R (R (R Z7639 u28 28) u46 46) u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z161 68)⟩,⟨Z1137,(R Z4940 u15 15),Z1137,Z1137⟩,⟨(R u111 Z2021 111),Z5662,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2940 121),(R (R Z6870 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R Z5067 u86 86),Z1335,Z1335⟩,⟨(R u111 Z2220 111),(R Z5789 u109 109),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u111 Z3256 111),Z7190,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z605,(R (R (R Z4733 u15 15) u78 78) u86 86),Z605,Z605⟩,⟨(R u32 Z1555 32),Z5199,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2499,Z6186,Z2499,Z2499⟩,⟨Z3568,(R (R (R Z7440 u28 28) u46 46) u110 110),Z3568,Z3568⟩⟩,⟨⟨Z888,(R Z4842 u78 78),Z888,Z888⟩,⟨(R u4 Z1825 4),(R Z5374 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),(R (R Z6531 u28 28) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3778,(R Z7672 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4049 u15 15) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R Z4991 u15 15),Z1179,Z1179⟩,⟨(R Z2077 u120 120),Z5687,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2956 57),(R Z6981 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4470,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5106 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u60 Z2258 60),(R Z5826 u109 109),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3341,(R Z7292 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z655,(R (R Z4754 u78 78) u86 86),Z655,Z655⟩,⟨(R u32 Z1608 32),Z5251,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2598,Z6298,Z2598,Z2598⟩,⟨Z3617,Z7477,Z3617,Z3617⟩⟩,⟨⟨Z966,(R Z4863 u78 78),Z966,Z966⟩,⟨(R u68 Z1863 68),Z5411,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R (R Z6674 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3831,(R Z7697 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,Z7749,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4896 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),Z5545,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),Z6769,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z254,(R Z4114 u15 15),Z254,Z254⟩,⟨(R u57 Z1244 57),(R Z5019 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2140,Z5732,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7080,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4566,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1498,(R Z5146 u86 86),Z1498,Z1498⟩,⟨(R u111 Z2433 111),Z6006,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3425,(R (R Z7373 u46 46) u110 110),Z3425,Z3425⟩⟩,⟨⟨(R u111 Z746 111),(R Z4779 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1736,Z5296,Z1736,Z1736⟩,⟨(R u56 Z2667 56),Z6422,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,(R Z7586 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3976 u15 15) u78 78),(R (R Z7792 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4921 u15 15),Z1082,Z1082⟩,⟨(R Z2001 u47 47),Z5567,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),(R Z6828 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z332,(R Z4168 u86 86),Z332,Z332⟩,⟨Z1315,(R Z5045 u15 15),Z1315,Z1315⟩,⟨(R Z2184 u110 110),(R Z5763 u109 109),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7141 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z564 4),Z4666,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1516 32),(R (R Z5170 u86 86) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6110,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3500,(R Z7423 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u96 96),(R Z4816 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z6498 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3738,Z7647,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4024 u78 78),(R (R Z7838 u46 46) u110 110),(R u68 Z165 68)⟩,⟨Z1154,(R Z4946 u15 15),Z1154,Z1154⟩,⟨Z2032,Z5666,Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4282 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R Z5076 u86 86),Z1339,Z1339⟩,⟨(R u111 Z2226 111),Z5797,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7200,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4739 u15 15) u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1562 32),Z5224,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6218 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7448,Z3575,Z3575⟩⟩,⟨⟨(R Z913 u86 86),(R Z4849 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1834 4),(R Z5382 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R (R Z6586 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3786,(R Z7677 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4066 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1184 32),(R Z4995 u15 15),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2081 u120 120),Z5697,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2980 121),(R (R Z7023 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,(R Z5110 u86 86),Z1469,Z1469⟩,⟨Z2269,Z5838,Z2269,Z2269⟩,⟨Z3355,Z7302,Z3355,Z3355⟩⟩,⟨⟨Z663,(R (R Z4759 u78 78) u86 86),Z663,Z663⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5266,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2608,Z6318,Z2608,Z2608⟩,⟨Z3635,(R Z7482 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z970,(R Z4870 u78 78),Z970,Z970⟩,⟨(R u53 Z1879 53),Z5523,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3837,(R Z7703 u28 28),Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33976 ok33976)

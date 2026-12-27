import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27952 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 98962086723614) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1022418281220735008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 14765293604) (lf 16175194287) (lf 16175194287))) (node (node (lf 1006739467) (lf 1035923580733145134) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227842846736) (lf 8412553062806469427246) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854576788) (lf 16845946950) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1040503) (lf 15571075176) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 1026943869403299936) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 9371981919621785370682) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 90169483231246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211535)) (node (node (lf 18144022454295) (lf 1026922976333217820) (lf 18144022454295) (lf 18144022454295)) (node (lf 125907840344261) (lf 124803965501452) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 101165136543766) (lf 132506789404841) (lf 132506789404841)) (lf 3359055))) (node (node (node (lf 1204363) (lf 98965106622492) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 112155421147166) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 1022425978070679588) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 107763951239216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887797105876965343236) (lf 1080962875541815348) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482931) (lf 8855446057362144362542) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 2056414) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338862694456)) (node (node (lf 14429642899) (lf 1135033558861054054) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 1144026463994593356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 827491) (lf 999906878945787918) (lf 827491) (lf 827491)) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 123151745400860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035945575462789254) (lf 1022431474152505358) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 8560081968405024210970) (lf 811083) (lf 811083)) (lf 3359067))) (node (node (node (lf 1105927) (lf 139646903238684) (lf 1105927) (lf 1105927)) (node (lf 846773498378748044) (lf 1008923970718318622) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1080987069898653840) (lf 124806381420592) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 107764756545596) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 1008918475643289676) (lf 2214731791) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1135006070466101300) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288921) (lf 84671790792716) (lf 6510288921) (lf 6510288921)) (lf 1139548161054572732)) (node (node (lf 14563877015) (lf 125351036698652) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 1135024762163773526) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 990876590349172756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260711)) (node (node (lf 12148056227) (lf 131948912263196) (lf 12148056227) (lf 12148056227)) (node (lf 15638012103) (lf 1022431474555158548) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 999917874867535898) (lf 2056363) (lf 2056363)) (lf 3408231))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729566) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 1035953265466703902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14161584277) (lf 138003608993852) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 118760409858116) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 12416606375) (lf 1008908577555464250) (lf 12416606375) (lf 12416606375)) (node (lf 16980386013) (lf 5682272792713718054926) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 12483518602) (lf 1144009971319816220) (lf 12483518602) (lf 12483518602)) (node (lf 1597507) (lf 9371981942711529554020) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 9932619796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3350935)) (node (node (lf 15503581351) (lf 1144046255204073500) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 15234940950) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 990906277968871456) (lf 1941733) (lf 1941733)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 1135006070465789982) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 1022425977802244128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 96768163708966) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 13959454800) (lf 48934106488855) (lf 48934106488855)) (lf 8523800663)) (node (node (lf 10182728842672787832836) (lf 1135030260326170720) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622761) (lf 963882476215320652) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 91268994875406) (lf 123710025179345) (lf 123710025179345)) (lf 3326223)) (node (node (lf 34636831121431) (lf 1144016568389681180) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 124809469067276) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 122060555862038) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127))) (node (node (node (lf 1597587) (lf 117653515763717) (lf 1597587) (lf 1597587)) (node (lf 11879669925) (lf 1080976068271767582) (lf 11879669925) (lf 11879669925)) (node (lf 101553310987325458780586000) (lf 1022435873675477028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587504) (lf 14765391920) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171471) (lf 102263507501114) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 9372080992216517935150) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 7674485122781442850828) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 2214797335) (lf 1135039056419192944) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 8855473095452583051340) (lf 1548349) (lf 1548349)) (node (lf 1859779) (lf 999913476015652878) (lf 1859779) (lf 1859779)) (lf 3490079)) (node (node (lf 15100813465) (lf 138546787237916) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 15234875406) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 990895282449776666) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 581639) (lf 98964972404766) (lf 581639) (lf 581639)) (node (lf 1062952877562298508) (lf 1144031961552699422) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107619411) (lf 124809335144496) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 14765490236) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1080976069681348684) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 8855473082258443518004) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (lf 1720444884832141422)) (node (node (lf 12416458905) (lf 139646432690204) (lf 12416458905) (lf 12416458905)) (node (lf 69823216607263) (lf 1080987063388209242) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (lf 3244337)) (node (node (lf 15369412773) (lf 1035951066443415580) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 15234924564) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 14765211674) (lf 7584194661) (lf 7584194661)) (lf 3359083))) (node (node (node (lf 1646727) (lf 138547525812254) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1080990361923141662) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 114355853721662) (lf 16443449541) (lf 16443449541)) (node (lf 1024117) (lf 118760544075846) (lf 1024117) (lf 1024117))) (node (node (lf 1543675923) (lf 1080981567373705302) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 8855401027962940342330) (lf 16577405079) (lf 16577405079)) (node (lf 140202833862871) (lf 82472901722126) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 33537319477275) (lf 963869282075574300) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 9372026979807314968678) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 14765162516) (lf 62129454243941) (lf 62129454243941)) (lf 3227973)) (node (node (lf 3288670247) (lf 95662746484766) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 137999044558874) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 14765260832) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726469) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 963872580610506782) (lf 3959808043) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 124809469231136) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992432) (lf 11140579366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 9371864819434403758126) (lf 1450153) (lf 1450153)) (node (lf 122610110882003) (lf 1044959922616074328) (lf 122610110882003) (lf 122610110882003)) (lf 2089207)) (node (node (lf 12147957909) (lf 1080989263820882020) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 1144026463994495052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890961569) (lf 8560117990604973473806) (lf 123709890961569) (lf 123709890961569)) (lf 3277077)) (node (node (lf 34636696870927) (lf 1008918473160097820) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 1022398488803180558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 720660606935629850) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359063))) (node (node (node (lf 106501) (lf 125353386082332) (lf 106501) (lf 106501)) (node (lf 12685025445) (lf 6040436766) (lf 12685025445) (lf 12685025445)) (node (lf 132506252353741) (lf 1022413883576811558) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 103366441533496) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81605370651179753903570950) (lf 1135009369605242938) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 7231790286609372577804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 3825410069) (lf 95660598870044) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 131948912263246) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280644) (lf 14765113358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 2617548835) (lf 1026938369496236060) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1022405086275698708) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 936833390257618970) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 1630343) (lf 5234737159) (lf 1630343) (lf 1630343)) (node (lf 34637904994347) (lf 131948912263198) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728707) (lf 16845766704) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 13959299134) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 125351037091845) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 7896125300132025040954) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 114358605185036) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902529086)) (node (node (lf 32437673631771) (lf 95662746484764) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685025441) (lf 1135033558256894042) (lf 12685025441) (lf 12685025441)) (node (lf 135805726957799) (lf 738671706910261268) (lf 135805726957799) (lf 135805726957799)) (lf 3309881)) (node (node (lf 10846892702916925472774) (lf 1035953265466703900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 7674638256163890004000) (lf 7315693645) (lf 7315693645)) (lf 3408241))) (node (node (node (lf 1646725) (lf 810743599498428462) (lf 1646725) (lf 1646725)) (node (lf 1071953480082866342) (lf 1144052852273938462) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832672917) (lf 2056254) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 118761215164496) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 126452763508826) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705766) (lf 1080966172667232314) (lf 135252279705766) (lf 135252279705766)) (node (lf 17047486687) (lf 84671925010446) (lf 17047486687) (lf 17047486687)) (lf 3293449)) (node (node (lf 18143888187405) (lf 1080962874132037660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 693636810148102166) (lf 7047274537) (lf 7047274537)) (lf 3211591)) (node (node (lf 3825541157) (lf 1035923578652311582) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 124809469181978) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584210991) (lf 96768029491236) (lf 7584210991) (lf 7584210991)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 95666437472284) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1035930175722176542) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 1022408385884373028) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 101166881374256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7453250302387237781643) (lf 1008905281503756340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 8855401021365870575662) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 2056412) (lf 119311441649815) (lf 119311441649815)) (lf 7852597337)) (node (node (lf 84023517438318590189256710) (lf 1144039658604183652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124557991190806554) (lf 9298122895628379537484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1013431976714764448) (lf 120955809021966) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227927)) (node (node (lf 1318945) (lf 1135019264605519900) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1022407284896333838) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 8560009910810986151962) (lf 893003) (lf 893003)) (lf 3178841))) (node (node (node (lf 1155205) (lf 138547391594524) (lf 1155205) (lf 1155205)) (node (lf 15906250893) (lf 131948912164894) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353681) (lf 1022435873809694758) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 14765457464) (lf 958515) (lf 958515))) (node (node (lf 95667176464518) (lf 963882476215304197) (lf 95667176464518) (lf 95667176464518)) (node (lf 33538930286613) (lf 1080962874132250676) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288983) (lf 5903633720499123699724) (lf 6510288983) (lf 6510288983)) (lf 1711436586065690684)) (node (node (lf 5973155865) (lf 5234737180) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1035953265466703950) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 675621312126959636) (lf 134705812644005) (lf 134705812644005)) (lf 3260709)) (node (node (lf 11476983971) (lf 1144031961552699420) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 990900780007997466) (lf 1958059) (lf 1958059)) (lf 3391845))) (node (node (node (lf 335889) (lf 123151745007621) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 1035951066443415582) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836819) (lf 1022435875017654328) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 999907982081310788) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 131950455947342) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 8855355991966666555450) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547386998810) (lf 14899314700) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 140204511772894)) (node (node (lf 85231410240267290920763402) (lf 1026916379263352860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12617973920) (lf 8486529217773582450784) (lf 12617973920) (lf 12617973920)) (node (lf 135805324288167) (lf 846758097967349780) (lf 135805324288167) (lf 135805324288167)) (lf 3473723)) (node (node (lf 11745435815) (lf 1080990361923141660) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 103364830920736) (lf 16175177933) (lf 16175177933)) (lf 3359091))) (node (node (node (lf 1384601) (lf 95666571952174) (lf 1384601) (lf 1384601)) (node (lf 1071952929991475342) (lf 837765193437495342) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990910679371776148) (lf 1022435875957178438) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 14765719640) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 138546787336199) (lf 10403111059) (lf 10403111059)) (node (lf 135251876954262) (lf 9298167921729048674362) (lf 135251876954262) (lf 135251876954262)) (node (lf 53332287299617) (lf 999887087736193038) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 10478020867438799962132) (lf 102259816349724) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940561512800755716) (lf 1022408384273760268) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584161833) (lf 720658407912374294) (lf 7584161833) (lf 7584161833)) (lf 3342663)) (node (node (lf 7046897705) (lf 837768490630152222) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 16845586458) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 936838887815757860) (lf 8523735087) (lf 8523735087)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 1008905279020367902) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1022420480244023328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 14899511332) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812045835) (lf 1080959575597105157) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 8486340039101441851438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 1035951068523839584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212121) (lf 7674593210272011567118) (lf 123710025212121) (lf 123710025212121)) (lf 3244303)) (node (node (lf 18144022454287) (lf 1035930175722176540) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576645) (lf 1022425976460066828) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 103364159832086) (lf 132506789388489) (lf 132506789388489)) (lf 3408207))) (node (node (node (lf 1335435) (lf 102258473926661) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 963882476215304222) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 936838889090973732) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 108863462883376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758472331) (lf 1135006071070359604) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 8855473078959908634670) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 15571116136) (lf 135804653068487) (lf 135804653068487)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 1135033558995271782) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126003273486385306) (lf 8855446073854818779212) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843875) (lf 107761669537806) (lf 843875) (lf 843875)) (lf 3490077)) (node (node (lf 87046200935750735069642768) (lf 125351037091868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575395639430) (lf 1022435872199081998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 96767358402586) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 122887) (lf 139646432673799) (lf 122887) (lf 122887)) (node (lf 1062952877965000868) (lf 1026938369496236062) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080987069898621072) (lf 1022425978875985968) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 108864268189756) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1026932871938015237) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 9298167918430513791028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 6493974566855176880140) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1139548160517701820)) (node (node (lf 10805780629) (lf 126450682544156) (lf 10805780629) (lf 10805780629)) (node (lf 34638576082975) (lf 8855446079352376918102) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003056068993060733092) (lf 999883789603913748) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309863)) (node (node (lf 15369281699) (lf 138546787336220) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 1022435872601735188) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 118757591285786) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 1187975) (lf 131950455947294) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1080989262411497502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836805) (lf 1044959920737026108) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 14765555780) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1026938371845161046) (lf 14027071633) (lf 14027071633)) (node (lf 12416606359) (lf 1035930175722340410) (lf 12416606359) (lf 12416606359)) (node (lf 139103322218701) (lf 5903633721598635327502) (lf 139103322218701) (lf 139103322218701)) (lf 3416479)) (node (node (lf 102264984453258) (lf 837768490630152220) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 9298240002412830916708) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 8560181044298291658772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 1144052852273938460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1022405086678351898) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484301) (lf 8560226086891635212320) (lf 16980484301) (lf 16980484301)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1144013269854748702) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 1022431475360464928) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 101166210285606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 918829986730311726) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 15235416144) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7986798679)) (node (node (lf 10182836929063844724740) (lf 1144037459580928096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 112156226469964) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 990888684574605326) (lf 123710025179297) (lf 123710025179297)) (lf 3178773)) (node (node (lf 34636831121423) (lf 112155421147164) (lf 34636831121423) (lf 34636831121423)) (node (lf 56630151028807) (lf 1044959917515800588) (lf 56630151028807) (lf 56630151028807)) (node (lf 8855486620552901755048) (lf 14765178902) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244369))) (node (node (node (lf 1597603) (lf 117653515763719) (lf 1597603) (lf 1597603)) (node (lf 11879669901) (lf 1135019264605519902) (lf 11879669901) (lf 11879669901)) (node (lf 101553901350691461298454544) (lf 124809469263908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 14899609648) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 43433863553039) (lf 102263507599418) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466531) (lf 837768491972378676) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 999877191997177868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 3825410071) (lf 1144046255673950320) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504349) (lf 9298239989218691383372) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (lf 3178785)) (node (node (lf 15100813457) (lf 139646433083420) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 16845488142) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 999902481704517658) (lf 1941731) (lf 1941731)) (lf 3539291))) (node (node (node (lf 1171591) (lf 102263507337246) (lf 1171591) (lf 1171591)) (node (lf 1062952877964951692) (lf 123151745499166) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5839151171) (lf 124809469362224) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 14899707964) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1135019265209892940) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 9298239976024551850036) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 96766418878476) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529086)) (node (node (lf 14563942553) (lf 810743593928343580) (lf 14563942553) (lf 14563942553)) (node (lf 1432179320012783646) (lf 1035953265466703962) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798918) (lf 990879888884105236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 8412526037914533249156) (lf 1080987063388209180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 16845537300) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 14899429402) (lf 8389533805) (lf 8389533805)) (lf 3457387))) (node (node (node (lf 1187973) (lf 139646903238686) (lf 1187973) (lf 1187973)) (node (lf 131403519221927) (lf 1135033558256893982) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564237461) (lf 124809065988158) (lf 14564237461) (lf 14564237461)) (node (lf 958565) (lf 14765572166) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 1144031962022789206) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1008908577555562554) (lf 12013854871) (lf 12013854871)) (node (lf 139653010940118) (lf 693632412101591054) (lf 139653010940118) (lf 139653010940118)) (lf 3211529)) (node (node (lf 15944730714125) (lf 98962086723612) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 9372081028500401651824) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 14899380244) (lf 7047274597) (lf 7047274597)) (lf 3260741)) (node (node (lf 3825541159) (lf 963865983540641822) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 1022425977399590938) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 14899478560) (lf 7584211047) (lf 7584211047)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 2013495301) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 102260621656094) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551566) (lf 1044959918857977888) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 14765309990) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 98964972617780) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1008901980485697582) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 15235481688) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975)) (node (node (lf 810731505810817156) (lf 1080989263955099748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 963882476483821644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890896033) (lf 101164599672846) (lf 123709890896033) (lf 123709890896033)) (lf 3326229)) (node (node (lf 34636696838159) (lf 1026932871938015260) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217821732469624815622) (lf 1022399588314824718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 7674566195271317061658) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 172037) (lf 126452897726492) (lf 172037) (lf 172037)) (node (lf 11879620749) (lf 123151745400862) (lf 11879620749) (lf 11879620749)) (node (lf 123709085556881) (lf 124805710331942) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 12348538936) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 1135009369739460666) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 7674512144379207122956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756268)) (node (node (lf 5972893717) (lf 98959536406556) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 138546787336270) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 14899331086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 11208532131) (lf 1035945568885194780) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1022407285298987028) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 122056125956122) (lf 1958115) (lf 1958115)) (lf 3490145))) (node (node (node (lf 139271) (lf 9060335646) (lf 139271) (lf 139271)) (node (lf 26941189349391) (lf 138546787336222) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 124806918291512) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 1802302) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 125353251864654) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 918836584605384762) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 122060555780108) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 140204310388959)) (node (node (lf 50029859676187) (lf 963865983540641820) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416589985) (lf 1135039055815114842) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777095) (lf 8560027921910960783380) (lf 131407277777095) (lf 131407277777095)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 1080989262411497500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 96767761055776) (lf 8389501005) (lf 8389501005)) (lf 3441009))) (node (node (node (lf 1253521) (lf 837765197128482862) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 6862999539014284247086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482261) (lf 15235317828) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 14765654096) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 131950321729626) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705750) (lf 1135009369000984634) (lf 135252279705750) (lf 135252279705750)) (node (lf 139653010940118) (lf 6493974567954688507918) (lf 139653010940118) (lf 139653010940118)) (lf 3326217)) (node (node (lf 33537319477269) (lf 1135006070465789980) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953832472922519257092) (lf 1022401787203895308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161893) (lf 990876590483390486) (lf 7584161893) (lf 7584161893)) (lf 3227975)) (node (node (lf 7046766629) (lf 1080959575597105182) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 138003608715290) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 828752495550857252) (lf 8523735143) (lf 8523735143)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 95666571690012) (lf 1138823) (lf 1138823)) (node (lf 1532075) (lf 1080966172666970142) (lf 1532075) (lf 1532075)) (node (lf 62127843434573) (lf 1022413883442593828) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 103365904662576) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 1026919680013271092) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1080959575597465646) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 127558584352872) (lf 135804250415255) (lf 135804250415255)) (lf 7047159865)) (node (node (lf 10256777027746147745798) (lf 1144039658738401380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 9371909871923351961676) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714698912) (lf 122055320649742) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277079)) (node (node (lf 18144022470681) (lf 1144026463994478620) (lf 18144022470681) (lf 18144022470681)) (node (lf 963880284776317062) (lf 1022413881966198798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 87971265249306) (lf 892971) (lf 892971)) (lf 3211609))) (node (node (node (lf 1220741) (lf 138546786828295) (lf 1220741) (lf 1220741)) (node (lf 12684927117) (lf 138546787237918) (lf 12684927117) (lf 12684927117)) (node (lf 1080987069898653896) (lf 1044959919260631078) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974947) (lf 14899675192) (lf 974947) (lf 974947))) (node (node (lf 95667109314694) (lf 963882479369502796) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638464533) (lf 1135006070466002996) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 82472767504396) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675347516)) (node (node (lf 10268893333) (lf 117653515780124) (lf 10268893333) (lf 10268893333)) (node (lf 1548469) (lf 1135039055815114830) (lf 1548469) (lf 1548469)) (node (lf 128108474179749) (lf 82473304375316) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)) (node (node (lf 1351717) (lf 123151745499164) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1022420479438716948) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 999913476820959258) (lf 1859787) (lf 1859787)) (lf 3424613))) (node (node (node (lf 598033) (lf 123151745007623) (lf 598033) (lf 598033)) (node (lf 34637770743823) (lf 1080987063388209182) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564352197) (lf 1044959920468590648) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 139646903238734) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 9298077849736501100602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 127552744914956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140204511707358)) (node (node (lf 102264984453258) (lf 1035923578652311580) (lf 102264984453258) (lf 102264984453258)) (node (lf 12617908384) (lf 8855464099248444571744) (lf 12617908384) (lf 12617908384)) (node (lf 128108608413863) (lf 990895282047123476) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 11745419427) (lf 1135033558256893980) (lf 11745419427) (lf 11745419427)) (node (lf 13758980235) (lf 1022435872735952918) (lf 13758980235) (lf 13758980235)) (node (lf 1974509) (lf 10737926176) (lf 1974509) (lf 1974509)) (lf 3391859))) (node (node (node (lf 1646745) (lf 963865986829303854) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 7896044228741662457902) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691476) (lf 124809469542470) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 14899937368) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 139646903238746) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8486529196882861523002) (lf 1515577) (lf 1515577)) (node (lf 193520556769360) (lf 87970459942926) (lf 193520556769360) (lf 193520556769360)) (lf 3260685)) (node (node (lf 10478020867438799962124) (lf 963872580610506780) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758931139) (lf 1022413881831981068) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404901) (lf 999887088273063958) (lf 132506789404901) (lf 132506789404901)) (lf 3375437)) (node (node (lf 11342766245) (lf 918833285130780702) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1022407286104293408) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 11006361636) (lf 7449731119) (lf 7449731119)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 1026919677798285342) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 124805307678752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812062219) (lf 1080959577006932014) (lf 1812062219) (lf 1812062219)) (node (lf 1369155862660448272) (lf 8855274920576303972398) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 48934106587207) (lf 124809469624400) (lf 48934106587207) (lf 48934106587207)) (lf 974935)) (node (node (lf 1220629) (lf 1035951068658057312) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 9372026955618059157562) (lf 1515689) (lf 1515689)) (node (lf 123710025212113) (lf 990883187016384526) (lf 123710025212113) (lf 123710025212113)) (lf 3260687)) (node (node (lf 34636831121435) (lf 1080966172666970140) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369609413) (lf 1022431474018287628) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 10066837526) (lf 132506789388457) (lf 132506789388457)) (lf 3440975))) (node (node (node (lf 1597579) (lf 102263641554972) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 112156226453534) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 1022431475628900388) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 114361021104176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758505101) (lf 1135006071204577332) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 9298239972726016966702) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 5903597691702104670220) (lf 122609976533143) (lf 122609976533143)) (lf 1040507)) (node (node (lf 1253401) (lf 1144040758115811430) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 8486529206778466173004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 999907978457432078) (lf 1876195) (lf 1876195)) (lf 3522845)) (node (node (lf 10625756950164884619280) (lf 126450682937372) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646665) (lf 124809469083662) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 999900282681229338) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 188423) (lf 95660598870021) (lf 188423) (lf 188423)) (node (lf 1062946280492531852) (lf 1080981565829988382) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8855446076609772716176) (lf 1022431476434206768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 114361826410556) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 1026932874152804428) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 8486529193584326639668) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 7674566187574735667212) (lf 15101272279) (lf 15101272279)) (lf 9335178535360133824700)) (node (node (lf 12416393365) (lf 131948911771676) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 8486529212276024311894) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 8559982885914686996500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457327)) (node (node (lf 12148088997) (lf 139646433181724) (lf 12148088997) (lf 12148088997)) (node (lf 14564270277) (lf 124809469132820) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 122060555894810) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383))) (node (node (node (lf 1253511) (lf 138546786844677) (lf 1253511) (lf 1253511)) (node (lf 97318524510375) (lf 1135032458745249822) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 15235252284) (lf 16443482329) (lf 16443482329)) (node (lf 9224480056518695862450) (lf 14899773508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 1080966172667134010) (lf 12416508055) (lf 12416508055)) (node (lf 16980353229) (lf 675618013592076302) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 18143888236565) (lf 918833285130780700) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 9372026978707803340900) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 114359142055956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)) (node (node (lf 1384489) (lf 837765192095219742) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1022418280818081818) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2072813) (lf 114359947362336) (lf 2072813) (lf 2072813)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 9059942405) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 918836583665713182) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 103365233573926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 1144009971790233646) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 7896125293534955274286) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 124809335472216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114783975)) (node (node (lf 10182836931263069331460) (lf 1035953267547095140) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 1080976068271784012) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 8560081961807954444302) (lf 123710025113761) (lf 123710025113761)) (lf 3195157)) (node (node (lf 17044242358287) (lf 963882476215304220) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687948871) (lf 15234859020) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 14899396630) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967565) (lf 1144026463994478622) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461164236816) (lf 1044959919126413348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 127555160834096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 43433863667727) (lf 1026922978548154426) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466515) (lf 837768492777685044) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 78074720927756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 5972893719) (lf 1144052852743716988) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 9372026965513663807564) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 123156108083344) (lf 117653784674332) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028807) (lf 1022399588717477908) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8560136011600552755226) (lf 2056429) (lf 2056429)) (lf 3318163))) (node (node (node (lf 1237127) (lf 102263641554974) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 125351037190174) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1044959919931719728) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 127555966140476) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1144026464464650316) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9372080995515052818484) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 103363488743436) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884832141374)) (node (node (lf 14564139161) (lf 837765192095219740) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 1080989262411497562) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 8560009907512451268628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565)) (node (node (lf 1368103) (lf 1135030259721961500) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1022401787874983958) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 127553684439066) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1253509) (lf 139647037456414) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 1135039055815114782) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449493) (lf 127558583386174) (lf 16443449493) (lf 16443449493)) (node (lf 958517) (lf 14899789894) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 1144031962157006934) (lf 5570207763) (lf 5570207763)) (node (lf 16577257623) (lf 1026922976333479994) (lf 16577257623) (lf 16577257623)) (node (lf 15034212566) (lf 999883789201260558) (lf 15034212566) (lf 15034212566)) (lf 3227913)) (node (node (lf 33537051025429) (lf 1008905279020367900) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 1022395190134030348) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 127553281785876) (lf 7584161895) (lf 7584161895)) (lf 3342661)) (node (node (lf 7046766631) (lf 95663551791134) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 1022431474957811738) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 127554087092256) (lf 8523751535) (lf 8523751535)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 2013495303) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1008908577555300382) (lf 3959775243) (lf 3959775243)) (node (lf 12322920480632667160590) (lf 15235022880) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488242360368) (lf 14899527718) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476885643) (lf 963869285229969460) (lf 11476885643) (lf 11476885643)) (node (lf 1450129) (lf 1080959575597367342) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 15235530972) (lf 135804653084887) (lf 135804653084887)) (lf 2023655)) (node (node (lf 1237015) (lf 1135032459349426276) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8486466156383682871372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 8560136005003482988558) (lf 123709622460577) (lf 123709622460577)) (lf 3162391)) (node (node (lf 10551816850933027127310) (lf 1035940071326973980) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 98531217821735768226848774) (lf 1022401787338113038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 990879889286758426) (lf 893027) (lf 893027)) (lf 3473751))) (node (node (node (lf 303109) (lf 131950321729564) (lf 303109) (lf 303109)) (node (lf 15906250917) (lf 125351037091870) (lf 15906250917) (lf 15906250917)) (node (lf 132505178579089) (lf 1022425978204897318) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 114361557975096) (lf 958563) (lf 958563))) (node (node (lf 783705509597364358) (lf 1144016568860000314) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 9371783757939645825076) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 990873291277369356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 3825475609) (lf 102258473943068) (lf 3825475609) (lf 3825475609)) (node (lf 1548475) (lf 139646433181774) (lf 1548475) (lf 1548475)) (node (lf 107598678076771388835266596) (lf 127552879132686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 11476967587) (lf 1080981565829988380) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1022408384810631188) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 10335272986) (lf 2056431) (lf 2056431)) (lf 3514795))) (node (node (node (lf 139269) (lf 117656804573214) (lf 139269) (lf 139269)) (node (lf 34637904994343) (lf 139646433181726) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1022425979412856888) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1818686) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 126452763508814) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 8265060181606887161914) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547387064394) (lf 1044956069225103372) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1148555360443678942)) (node (node (lf 50031738724379) (lf 95663551791132) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442483872) (lf 1144046255204073562) (lf 103366442483872) (lf 103366442483872)) (node (lf 131407277777063) (lf 96766955749396) (lf 131407277777063) (lf 131407277777063)) (lf 3391803)) (node (node (lf 10847144904496058220550) (lf 1135032458745249820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107537483) (lf 1022418280549646358) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 990895282852429856) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 1384593) (lf 837765197262700590) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866318) (lf 9297969756748374245422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443285653) (lf 16845930564) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 14899871824) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 138546787336197) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 1144016568389943354) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17047478486) (lf 720654009865863182) (lf 17047478486) (lf 17047478486)) (lf 3178765)) (node (node (lf 33537319477261) (lf 1144013269854748700) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681079912863791333380) (lf 1022405085738827788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258153) (lf 999883789738131478) (lf 7047258153) (lf 7047258153)) (lf 3260743)) (node (node (lf 3825606697) (lf 1135002771930857502) (lf 3825606697) (lf 3825606697)) (node (lf 130306960662733) (lf 1044959918455324698) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 846766894060372004) (lf 7449927759) (lf 7449927759)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 98959536390149) (lf 1204359) (lf 1204359)) (node (lf 1400971) (lf 1135009369000722462) (lf 1400971) (lf 1400971)) (node (lf 62127843434569) (lf 1022418281489170468) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 120958090723376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887580933094851559428) (lf 1026919677798285319) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1135002771931217966) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1818723) (lf 122609976631495) (lf 122609976631495)) (lf 1693418338862825560)) (node (node (lf 10256777031044749778950) (lf 1080990363332509798) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 102816351084699) (lf 1080976068271882316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976446263456) (lf 1044913185855356942) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293463)) (node (node (lf 18144022470673) (lf 117653516173340) (lf 18144022470673) (lf 18144022470673)) (node (lf 1035937878814244998) (lf 1022425976594284558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 8560036932408750424090) (lf 909387) (lf 909387)) (lf 3227993))) (node (node (node (lf 1351813) (lf 138547525812252) (lf 1351813) (lf 1351813)) (node (lf 15906152589) (lf 139646433083422) (lf 15906152589) (lf 15906152589)) (node (lf 1008921229187940496) (lf 15235072038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 936852081955291196) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 963882476215304199) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 8855401024664405458996) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401625) (lf 7674539165976971395084) (lf 5973401625) (lf 5973401625)) (lf 1139548161054703836)) (node (node (lf 10805780631) (lf 6040043548) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 1144046255204073550) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 693635710636474388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211559)) (node (node (lf 10773132748219717271556) (lf 125351037190172) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 124804502372372) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 114359544709146) (lf 1859755) (lf 1859755)) (lf 3457381))) (node (node (node (lf 335897) (lf 123154362794014) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 1135030259721961502) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 15235219512) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 999913479639531588) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 139647037456462) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 9371864826031473524794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 8559955861018387841038) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1148555360443678942)) (node (node (lf 10403070090) (lf 1080959575597105180) (lf 10403070090) (lf 10403070090)) (node (lf 12349472928) (lf 9298240000213807661152) (lf 12349472928) (lf 12349472928)) (node (lf 131407143297191) (lf 8560136008302017871892) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 127005338427555) (lf 1144040757645852700) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163810721930) (lf 124809469149206) (lf 112163810721930) (lf 112163810721930)) (node (lf 16980484325) (lf 107762877497376) (lf 16980484325) (lf 16980484325)) (lf 3424627))) (node (node (node (lf 1646761) (lf 95666437832750) (lf 1646761) (lf 1646761)) (node (lf 62125695688745) (lf 837765194242801710) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070428668052) (lf 1044959921408114758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 1818844) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 1026943867054456837) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 8855464078357723643962) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 193520556769312) (lf 7674584203072756809742) (lf 193520556769312) (lf 193520556769312)) (lf 3326221)) (node (node (lf 10478020865789331144716) (lf 102260621656092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840311491) (lf 1022418279878557708) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 87970996813846) (lf 128108608659657) (lf 128108608659657)) (lf 3391821)) (node (node (lf 11879653543) (lf 98961281417246) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 1022408385615937568) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 8560181053094384680996) (lf 16175194343) (lf 16175194343)) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1080962874132037662) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 1022424878290599968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 990888686185218086) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 1080959575597105159) (lf 9597722763) (lf 9597722763)) (node (lf 1450159) (lf 9297996778346138517550) (lf 1450159) (lf 1450159)) (node (lf 65426915254343) (lf 1044959922079203408) (lf 65426915254343) (lf 65426915254343)) (lf 8523800679)) (node (node (lf 83417800140907063963435012) (lf 1080987064797626464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515673) (lf 9372080998813587701818) (lf 1515673) (lf 1515673)) (node (lf 123710025212065) (lf 8560036925811680657422) (lf 123710025212065) (lf 123710025212065)) (lf 3293455)) (node (node (lf 18144022421519) (lf 1135009369000722460) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412634141899923931268) (lf 1022435872064864268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 114359276273686) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457359))) (node (node (node (lf 1335443) (lf 9060335644) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1008918473160097822) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 936838890701586468) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 118759067680816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918813498284261508) (lf 1144013270325116980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 9372026949020989390894) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 6493893502061884063756) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 1677910037) (lf 1144040758250029158) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 9371972922318135263308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 108861181181966) (lf 1892579) (lf 1892579)) (lf 3408159)) (node (node (lf 10625756950164750401552) (lf 131948912164892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899528773) (lf 1044959917650018318) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 7674692296060883664922) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 319495) (lf 95666571690014) (lf 319495) (lf 319495)) (node (lf 1062952877965000844) (lf 1135024762163740702) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728595) (lf 1022435874480783408) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 118759872987196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 1035940073407561804) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 8855464075059188760628) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 87970325725196) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 14563877013) (lf 138546786844700) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705567) (lf 9298239994716249522262) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 84672327663636) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 15369314469) (lf 1026943867054456860) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1044956070164627482) (lf 1941613) (lf 1941613)) (lf 3506535))) (node (node (node (lf 1384583) (lf 138546786844679) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 1144039658134208542) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 16845865020) (lf 14832836757) (lf 14832836757)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1080981567239487574) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 1135009369000886330) (lf 16577405095) (lf 16577405095)) (node (lf 138553499295948) (lf 999881590177972238) (lf 138553499295948) (lf 138553499295948)) (lf 3383707)) (node (node (lf 18143888236557) (lf 98961281417244) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9298240003512342544486) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 122060555845652) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 2751782949) (lf 918829986595848222) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 1022420479841370138) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941709) (lf 1044956070567280672) (lf 1941709) (lf 1941709)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 125353386082309) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 102259816349726) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551622) (lf 124809335013408) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992464) (lf 120957419634726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 1144009971924451374) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 8265060175009817395246) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 124809469689944) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783959)) (node (node (lf 12147925139) (lf 1035953267681312868) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399003) (lf 1135019264605536332) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890961617) (lf 96766553096206) (lf 123709890961617) (lf 123709890961617)) (lf 3227925)) (node (node (lf 34636696870935) (lf 112156226453532) (lf 34636696870935) (lf 34636696870935)) (node (lf 98530627489893313900199942) (lf 16845471756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110232232) (lf 127553416003606) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342673))) (node (node (node (lf 1089541) (lf 125353251864604) (lf 1089541) (lf 1089541)) (node (lf 12684976269) (lf 117653516173342) (lf 12684976269) (lf 12684976269)) (node (lf 123709085556937) (lf 15235055652) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 846777889176649784) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81604190059559036492267526) (lf 1080966174076698682) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 5903624713299868942348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056379)) (node (node (lf 2214797333) (lf 1144052852877934716) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 1080981565829988430) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 122060555796494) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 1335331) (lf 1008923970718318620) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 1022401787740766228) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 103364428267546) (lf 1941707) (lf 1941707)) (lf 3375457))) (node (node (node (lf 1368199) (lf 5234737157) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 126450683035678) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761491) (lf 15235153968) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 13288128574) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 123154228576334) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 918836583800078394) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 9395748876) (lf 15101272265) (lf 15101272265)) (lf 1720444884832075838)) (node (node (lf 1269787) (lf 918829986595848220) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 1080990361923141722) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563297027211302) (lf 87970862596116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869)) (node (node (lf 56628003282983) (lf 1144037459110920220) (lf 56628003282983) (lf 56628003282983)) (node (lf 8560262142083443769540) (lf 1022405086409916438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 6493992592248802672672) (lf 8389501029) (lf 8389501029)) (lf 3375473))) (node (node (node (lf 1384581) (lf 810743599364210734) (lf 1384581) (lf 1384581)) (node (lf 792729753094504590) (lf 1144046255204073502) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443482309) (lf 811070) (lf 16443482309) (lf 16443482309)) (node (lf 8389566565) (lf 127556637229126) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 125353251864666) (lf 1812127763) (lf 1812127763)) (node (lf 101167016493206) (lf 1035930175722438714) (lf 101167016493206) (lf 101167016493206)) (node (lf 139653010940118) (lf 8559982882616152113166) (lf 139653010940118) (lf 139653010940118)) (lf 3260681)) (node (node (lf 33537051025421) (lf 1026919677798285340) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 1022398488668962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 5903651740395191353366) (lf 62129454243881) (lf 62129454243881)) (lf 3162439)) (node (node (lf 3288670245) (lf 1008901980485435422) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 1022435873004388378) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 7674593222366639472676) (lf 7584211023) (lf 7584211023)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 9059942428) (lf 1335429) (lf 1335429)) (node (lf 1433771) (lf 1026922976333217822) (lf 1433771) (lf 1433771)) (node (lf 1712209) (lf 16845635616) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 127554489745446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624369291) (lf 98964972716084) (lf 13624369291) (lf 13624369291)) (node (lf 1974449) (lf 1135002771931119662) (lf 1974449) (lf 1974449)) (node (lf 122610110881943) (lf 1859804) (lf 122610110881943) (lf 122610110881943)) (lf 2023639)) (node (node (lf 10256524826167014998022) (lf 1135032459483644004) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178115550791936065562) (lf 8855401037858544992332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976714764496) (lf 103363622961166) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211543)) (node (node (lf 10551816850382935736334) (lf 1080976068271767580) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023060679) (lf 1022405085873045518) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007725) (lf 999887088541499418) (lf 1007725) (lf 1007725)) (lf 3490135))) (node (node (node (lf 565253) (lf 138546786828293) (lf 565253) (lf 565253)) (node (lf 12685025421) (lf 126450682937374) (lf 12685025421) (lf 12685025421)) (node (lf 132506252353737) (lf 1022431475763118118) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 990910677626060856) (lf 958547) (lf 958547))) (node (node (lf 79174434898054) (lf 112159112151116) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286629) (lf 7896125296833490157620) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (lf 1711436586065756220)) (node (node (lf 5972959257) (lf 112155286552604) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 1080987063388209230) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 5903633724897170210836) (lf 130307766132933) (lf 130307766132933)) (lf 3227941)) (node (node (lf 12013838499) (lf 1135024762163740700) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1022413882368851988) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 107762474844186) (lf 1958091) (lf 1958091)) (lf 3375461))) (node (node (node (lf 204817) (lf 9060433950) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 1026943867054456862) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1022431476971077688) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 15570108478) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 131950321729614) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 8486421110491804434490) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558312547387064346) (lf 14765096972) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 140204511772910)) (node (node (lf 50031738740763) (lf 1008901980485435420) (lf 50031738740763) (lf 50031738740763)) (node (lf 12617973936) (lf 1144052852273938522) (lf 12617973936) (lf 12617973936)) (node (lf 135805324288199) (lf 828743699457835028) (lf 135805324288199) (lf 135805324288199)) (lf 3440955)) (node (node (lf 10847144907794660253702) (lf 1144039658134208540) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 8560136014899087638560) (lf 16980517101) (lf 16980517101)) (lf 3482023))) (node (node (node (lf 1646737) (lf 95666437734446) (lf 1646737) (lf 1646737)) (node (lf 1071953480082833550) (lf 7527109347266800336942) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269854691524) (lf 1022431477910601798) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 127557308317776) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 138547391594586) (lf 14161191059) (lf 14161191059)) (node (lf 135252279607446) (lf 8486511182484352008250) (lf 135252279607446) (lf 135252279607446)) (node (lf 1843297) (lf 7674566188674247294990) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 33537050976269) (lf 918836583665713180) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 1022407284762116108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161865) (lf 84672461881366) (lf 7584161865) (lf 7584161865)) (lf 3293511)) (node (node (lf 7046832169) (lf 1144009971319816222) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 15234973722) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 103365099356196) (lf 8523735119) (lf 8523735119)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 98959536390151) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 1144016568389681182) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192783) (lf 124805576114212) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 11811668016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81000833945388945089052676) (lf 1035926879268028468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1144009971320176686) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 1859806) (lf 122609976631447) (lf 122609976631447)) (lf 1693418338862825528)) (node (node (lf 14429659287) (lf 1080990363466727526) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 1135019264605634636) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1013430876934635680) (lf 9529966606) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326231)) (node (node (lf 53328528793629) (lf 6040436764) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466154191170060422) (lf 936826794463068174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 999895884634652698) (lf 909355) (lf 909355)) (lf 3277145))) (node (node (node (lf 1613957) (lf 139646432673797) (lf 1613957) (lf 1613957)) (node (lf 15906349197) (lf 117653784674334) (lf 15906349197) (lf 15906349197)) (node (lf 1080978823225868432) (lf 1022418282294476848) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 12616974396) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 112159112249420) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299797) (lf 1080962874132348980) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288969) (lf 990876589812301836) (lf 6510288969) (lf 6510288969)) (lf 1139548161054703804)) (node (node (lf 12416393367) (lf 123151745007644) (lf 12416393367) (lf 12416393367)) (node (lf 2072765) (lf 1080981565830021206) (lf 2072765) (lf 2072765)) (node (lf 9003074085041039229092) (lf 7674539170375017906196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227943)) (node (node (lf 10773348927599102173188) (lf 126450683035676) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14564270279) (lf 1022425976996937748) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 990910675612794906) (lf 2056395) (lf 2056395)) (lf 3359079))) (node (node (node (lf 598057) (lf 126452897726494) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1144037459110920222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832787653) (lf 124809469460540) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 114362363281476) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1008923973201428566) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 963872580610670650) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 81373390077966) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 12483518610) (lf 1135002771930857500) (lf 12483518610) (lf 12483518610)) (node (lf 103366442483872) (lf 9298194966416557129828) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805189808295) (lf 103364025614356) (lf 135805189808295) (lf 135805189808295)) (lf 3309887)) (node (node (lf 15503515811) (lf 1135039055815114780) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1044959918186889238) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 108862389141536) (lf 15906676941) (lf 15906676941)) (lf 3473779))) (node (node (node (lf 7379454317793767374980) (lf 1026916381478387758) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 8264979110216524578862) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269451923604) (lf 15235334214) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 15571058792) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 1026943869269082208) (lf 12013756563) (lf 12013756563)) (node (lf 1515701) (lf 9298194943326812946490) (lf 1515701) (lf 1515701)) (node (lf 193520556703776) (lf 8560027918612425900046) (lf 193520556703776) (lf 193520556703776)) (lf 3162383)) (node (node (lf 10478020867438799912972) (lf 1008908577555300380) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13758963909) (lf 1022420478901846028) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404873) (lf 96767089967126) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 12416524455) (lf 963869282075574302) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1022413883174158368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734831) (lf 114360215797796) (lf 17114734831) (lf 17114734831)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f463a287589f9f079c61d4fcd8bfe1b5a7e5c29704893f26300828f0c511f0e3e187e90f093f1e15482f08f7b1f5c3de4fc58be6152a376c7e10dda01827cfc42b1f3e018239ac0610e6a06f27e1c7bb0fd21fda7e0c13f00fd3efe2498ca09f7b1e6438ac7ed0e293eee3e287a69f4b05247d247db8fea1f6c3234fab9f561c623cdc79b0e1b1fbc386479d8f3a1f847dcc72f034d3ede07481189dff068437bceff0ded3ed621c807e9f67013402782f89f6319cc3eec7e90fba191a7d7c7e10f393eb639586ff8fda1bfa7d5c7e10e5d3c6e345848b1e36152a7d4c7ef0ded3e9e0a58fa581c201fa7d1c0e300fd1cd639a86ea8ddf0184377879e9f3f3e7c3764fa18f3a3e7e3f0878a8e6f1f8439b491b9232246c03f4f9d81b201fa0b0c14d00fd057e0b0802102bd0a6e14d829900fd3e5e14484dd8c0209d2240c3151f2e137223cc4790c9a12027cdc19f09fd3e661b6836708ed3b363568ecc9f2f1d743b187aa9d8b1ab434686030dad1e8676287a09e271aac7894f718b6216b42d48f710dad1e4e3f487928f131ed43c44e039cca14bc7014ecb8d5205547654f958ec61d727c9c28704e13e4614382748f8b1f5c3e247ff8b5a16a434886d68d971ffc3a986a50d9618fc1884f8f9d8e1fc27c6c61104f609c27c5c44909a93e26354815709b13e1e3fa87b09f0b1fc43c0c8010f013c762918f1c9f071a1c2f986c89f03035c05b4f7f84423afa7bec38d0a953cfe3d98f3e8d7f175c35f4f7b878e01fa398c7311ef31bbc0304f77840e163a3a8c7ad0ea13dd6224848c9ecb13147b24f738bb2189a7a9c5ed1ea51b9e37386c89ee3195c18f4f6f8bda1b22360c4e10d811f2e300862c8d830cdc36045a78f96169a360c6af0cee1b0236ac68f0da91b8e37187f29e2f106c30946e78d4e1ffc40186e70dc61fc43d18f170b321ae2796c6a707aa174c7964f6d8dce1fc435a4f6b844217127b4c3d90b893d9e1c283fe9ea71a9c3d98f531e7d3d9622784ae9ea71e8436486e70c663d4a7b1c8010f413cfe35384d909ae167479f46cf8d4a1b3a7b0c07700f606b27afc7b109fd1ece35187ff10061b9c37187f10f463d7a372c6e50f653a563578e949ebf136426b85990c6e1aca7aec3371d413a263578e8889671144229802c895b12cc32a84ac9eb71a9434385f30d95153e291854e9eb308040fd853e9eaf149c29581e28f931b9c3e485a68d771aec7aac5a70fe220043e44ee98bb63ba4121828903c51ea637287a89ea71fc43594f518552053c193c6af064d3d3e2e98f4d8d4a3d243598f4b8fe21b9c3d087ff1d653d261eb85f70d4a18cc31b86c9088213527a3c7f50f450f661ed83d90059110622087a29e8b00a40ae4f43829e3b027a0cf1f10093cfe31e86c89e7b14a4295802c9d7f1abc75f4f3b8d121b223bfc7d70efd138e27185e30d853ce610d8f37866a3a8279ac6111e671fcc3fa87d09e633a143e74ee58bce3b92797c3d50d4a3cb640186e30f461ffc37387f10d6618dc26a4f2b8bda3ca635286ca9e4f1fc4791c6e71e453c9629285e11dc93c8e3ff86c89e433c343ff4f1f8fd21f0a78ec38d0a9d3c6e3e287d70f293c662dc85b5063d3aee14b82428da33aec3684f178d4e135431b86b69e2b166c2d2861304a6104a364c6a50d913c4e27086770d793c4626a83e50f4220043bd4f0f8f423c3640087f08e8b1f5c3a24f0b817602e4010807302451bbe3e686ee9e130ab433280fd05e53c1e1b3839c9e0b013c2aa826b03c53c0e01e81fb0366072a780c70d1dff1fbc3964efd818e068277dc0f701ea199277cc69702453bde15082f29deb00ec15082ad02253a0e34a8e829de70ef421f4ef18a1a18b2777c491092a19926f1c3b9076a378a776c03b028a01fa2aec5270aba1712775c67f05b53ba60fe81fb04853b9e1b5839a9dcb1abc10d85c49b9f07dc0f98dce9dc7013c0ff807e9dc303cc0894edf83ea0bf2000c009000207c40de4edd894612743324edb877a110a76cc051078201fa76bcded0c1a379276ac5270d5a1a343324ed3814e179c1214ed186a6387a39ac7ef0e691dbe3f6876e885f10bc03f4ecf8d461d4c3ad86e70dca1fc43d484d709b218dc2cc86ba9d9b181c36b4195868602b40ca4ecb862e191426d4ec98d56177433a86be8eaf0f2c03f45958b2a166c32383110fba1fa43ab4ec790021d4a762c8010f5d11063718802887710ec03b84409d87106427f4ec18d5e086c75fc33506453aa635586771d512d9e75c8b669d7b0cec1aa4ebb9d3a0c52749c67705521abc19b8e930d7d3ae635585e50cee0cfc35f453d8a4a14f275bc7190fc21c0a75ac6970cc93ace35285f707ae1b2431e84d49d63055c18c4eaf85521992756c2a3063d3aae3558ea98bca1afa753c1c91d4b14941c285449d47086c750c6af05520c7a74fc6a50d9a1b3c31985930d693a6e35281511d361b9c3f886b70c6618e436683131d3b200c3aac7f50ea93a6e35287530ffe0c4c31f86cc9d330a7c1884e978d561afa74ac2a904420c7a749c5b1063d3a4620c84fa9d1f19e4362c6ab0bca1b12746c6a50f421e8c37386e30fe2200c35985930d913a2e0ab821109ae191418c4e8985520c8236dc6ad0db53a1e353815706293a1640087fe9d07149c30281e10ac916261e9838d081d161e2c3807d0b11) (q (ReplayFast.packedGroup 6 0x180c36e506d9d1a13542cc859d1e4e1aca3d7c7b10f5e1b8c74286b30b261b22835c56707121582834c7a909ad419e25b869ca0cb3c8435a506386ce0e6a7f6d01508323fb43fd50618c061a341df83cd0ac1417e301868d0aca15841008590a0bb113c23b505b8302361282cc7fb0d65415e7a384d4a0ab0cc435a505386e61d8403050518bba19d435e504f8cd614c2826c7910fc5412e3c785670d390e062ef83810a79412617d82d8a04317748105047811e02d2822c6e30fc9410e26f8516a08308342c5503f8cd615ac34f47c7841a163a3c4c3d708921f043e38f470f121e5c26d8415031a123a81ec74b0dd540ee0f686eca07305140895037a056136281ac3470eba1e8a05dc08f017540ce292838508fa40c677d8112a05f1bac3a582829e233c44740502d89be147a815cf0f0d6940a61c284768f43067c0a987a0a04f046c812c7150dc1408e33d853ca04319d429e501f89be0e1422784c50cf611da80ec5871ecf177c7b3501b811e02da146c28d051601fa80cc6070db5405e14f83188f43135c3d084fca02b174c35950138bbe19ec1c2853c8b1310642c450118bba3c4a807c669201b174c7f4900b9e1e1aca804cf8f0629401e06c80b8a00b1e1c3d350038bc6139435e500181c606b27fbc18309fd3fb637284fa9fd311247f1c3d509a91aee3518211065e1aea7efccfb031233a27e2c20b0b153ede1eb84d49f4b0a54148807e9f3f0f5426c42858dd61d2c1424f8b89721a727bec21106313cbe105858e9e37061c6f547858f0a1e4c2454f1581ae02e2788ce3b0d3639ea786c367073d3c2e2b5869c9dd301247cf44818d521202769c5fb1e293b2e3538f109d170d0c74540938096024a758c5251fd93a6e1568fe89d33148c78d480187aa3b2a3fac04f1dd1165e01c8ed28b2b165c2ca47ef8d163df23f6c5cb1e5d1fa61978e9a8fcf1aa475845898bea16221f4c3e91fed1f863548e988fbf01147db47d98a463f123ebc5db1fc51f562ed8fde8f9b08247d247bf8d4a3c323ddc6a71f151ee60268f0a862b1aa418a45318a4214c2083c033020d152e291854a837b00d40de4375806e0dd21b9c03706e50dde01b8376814300c4050409d8062027204fc031013d046e022811a8233011408c411d808a047208bc045022d042e019810a815f010c05740b3808602ca058c0430161074e02381d283ab011c0ea41d1808e0742086c03302190de601b8378837f00d40df41d7808e075a084c03302110e460248390872701241c9438f80920e3a1cac04907291b3635286cc8a9b148c2a6477d8fea1df23dac7f50f711bc640086f08f2320043df478d90021e423b5c7cd0ed51d063e687408e731f3439c46fb8f9a1bea382c7cd0e091dd63e6878c8ee71f343ba47698fc21da239fc7e10e7d1c663f087188e1f1f8438747638fc21dca3a7c7630e9d1c963b187248f2f1ed43cb47298f6a1ca2391c7b50e45169e3eb85a68f5b1f5c3ea478f8fd21f9a3a6c7e90e991db63f487ba8ec31d843b647798ec21e3a3b3c7610ef11d7e3d6875e8e971eb43a547438f5a1d0a36fc7ef0dbd1cee3f787668e431fbc39046f38fda1cea323c7df0c8d1bc63ec864680c31bcc03046eb8de20182374c6eb00c11b86374806080231b8400846df8dbe0042368c3450bf21a940aa82110da11d763ae876310163ca23d1c34702ae0c4c32286a5062a169431f859f1e52200c3fa87a309b50c46354831086331aa418c43138d520c4a18bc6a9062d1ace35186b28d731a8c35c44d98d4e136226ac6a709a9135e35384d689b71a9c26d45338a4214ca29ac5210a693fce0258ff29f9b1ab47e64f8180963e027edc5d91fb53e5e10b8f968d7f1aac35f46d58d5a1b5277cc04d1df13c160fe8f049eb314947ac4f0780a23c1a271c6ab09c53ffe2fb8f3a9d5b1abc7564ee780a23b9a770c03b1dc1078e02781e2873f01441cf43a380a20e8a1cec05107390e6e028839a874301441d046d98d5a1b6236bc6ad0dad1b7635686dc814f00e4053436f8a520dba089c03b022502ee02580ba8acb149c2b24123809a048a05cc04b017102d602580b4816f012c05b453f8a4a14fa2a1c5250a85158e29385628ac3149c2b041cb807a072a1c3c03f070d0c7e357831e86431abc19043238d5e0c8a192c6af0649150629285408a8b14942a246c38d561b0a35ec6ab0d793fd60258ff49fcf00f47f34fd58bb63f527abc04f1ead3ff6056838d1a4d3e7e06883a91f3d024e05a8091012617126b7ce2d1c4e1a6c70c4d37873e14a41b68664997332e469b816b1add089e2de8227044a199422ac45508ae00b27fdcdd91c8a13e47234ff98b7a16ec04c8f3c9fef141421e4ff581b23fce04980b69fe3012c02782729fdf01442564fed8a5616f40e582449c23347c12b8e109fd7113c23e4cbf82ca05c465f4fe99f66009c07c81e305f13f9e033801f03953e1e00d801d02b91d4e35187528f6f3a143db45018a021fce7c387f29fcb00e401e83291fc70a5c12546cb8d461b2a7f0c66f0b9e1ad635186b49fbf0a5c10d82449fbb37dc6af82bb1c613f6e01c803f086210227ecc16b17c51ade35186b69d33084474c4fd79a9e331c0b58d9a9edb17f43144f0d8892135a365c6b51e1a1b2a3c3c7d70f0d1d4e7b687529fab00e401e8289042e09127e9c5b90c59) (ReplayFast.packedGroup 6 0x50c08952138a8a081c29e4a8b8846107c54552118bce0922907c1471dc146ae33591aaa143038c850520d81aa411a905c6230c3a1712904c44909b53c8e79187e2a40f173c2b59048a40b11f41fd847aa1df113c87752038d121124836502ba0563fa2900d0650d9147fe22491f68c630a6c317c6310b5218ba8fec5d90862189a3f7c5230fdd47ee2ff90f6a3f304f409151f78d663c3c7db51f58d0a12e48f9c6b323e3411434e51ef829e0c8a757c6911d5d3fde20f83d70bde172c35987f90fe21fec3c38f630dca104c7fb84d8a3db1a3c36c51eb8a961a741c484b709551e463c887f0a3d31fe43d6860e9f731bb47dc51e787a6103a8f2c5730d39478e15b8532a3c319dc74b51df883e0f5c2074eaf8d5e3aba8eec8050f1e1a728edc6b723b31fc47428f829d4b19ec75251d78cfa07248eac33b05b1474e0f182f0a34f469c29951d1a38e257a361c4e50d85473e34e904d0a95473634f878f0fa5472e2eb8f128dab17fc36a46478b4e191a8e4d1151e51471e2f28f12a38b1e1c20751c19f6e1ea43fd86b8a37b47048de51c38d5a1a448a551c18cda252c19e866b1d9225628dfc5ed0b9a108c30751bd8cd2257a8ddc56704f618428dcc567202546de34a8664a33317b4340857323311b1633b86c4a333466479442958486092414a80a69d4f179c7535049900e20143de878f0a661a7c0dd9048a36b172c35c51a5a34a201a8d9c1c90bc2090a8d8c7b50fa1448e8918804a35f15cc29991a70d3d46b622784d2a35715cc29851a98b9619a435951a78f6a1f923f6c5ed0fda1b228d2c7ad0c21468e2e586b2a34319c419686b4a33f3cc4364519d8b9619c4359519b870a11fa858c5e121614666798860ea32f03f407d8664a32b003c003840d01620e3c8c9c7670e11464609d81130cfe3be477a8664a31f087c0ee918d8c0a09c28c5c0e9021510262d485b70805100620485af080146261fe83ef0b89461e1d3836302121c4c1b95185818e00c402280e90dd21c348c051838b62170c202461f8c3e18642e2518182e204228bfc0eb02ca042202fc05f00ba01643cec79d098545f61e6858d0a8a163c8bdc5d50b1945e6287862ca2ef177c2ec9152a2eb0f042ad839c8e3f1d9c38f46fd86e61d8437e51738b1e45c603c84d2a2df0394222516d80e6134a8b5c3f7088945a606f8442a2cf045c00681d0a2cb192432a847aa2c716a42db8404a2c3179c86147138ec21c4a8afc14b09a545763068e80a2b701f403a844286eb15a41ba4f358b963cd28acc3ad0dd9455e34886d8a2ab1a5430281e10ac5195e2d785c304850fe61f583f90b890bde0f88035008a04ac7bc42ef85ee195c1775153841a43aa22dc45b08d219928a8c0ff01120c6c0b1514f81fe19928a6c0e90211452e1508664836f06dc0e542d7840e009c77d82d7229314e40e551478a761642083c107228b001c04e42e985d20b8c332514385d619928a0c0eb02d6042289fc4a5073544f604480a68e6702540ae46f383aa1bcc399513b810202c404f8fa90e0144e6083910f023144de156802ca26b02040595119a2321c0a899c08701a602da898c6610ca60bd2897cf29225b3a74188512b811644a606f80a6a24f080c0e54f359e6a1aca892c1870252446c07787030e3204627bdc03f1ef5448e3c7869ea24319fc259847ca23f3f0c298511d8c7e0c4288dc0850161446638c8116a22f1a542b24f5b876a321a3ecc6871eb63d043ec4f0d87763c3288ac78f100906f60d881bca22707d41424eb58d5e0aa475a511181aa02e2887c70d0e2d4436044815ca217023c0ae51098bf23ca267ac18d19e9441e0f98f78a1eb19a435b4323855243d487b432186420c8c32b85b90dad441637d871087cf0f541f351038d021b32880c1e105f143fe2e986b8a1fb03e409150fb9d36078c011815ca1f318f42ce84d4a1ef1a4436b50f58b720c9a879c2111d0d43c634090b6a1df19fc33250e18f561ea47ca880921c143b62f290cca1d70f342c850e98b4a0c623f3c8030eaa1f9a873c9b521cb112483f50e386921b32870c3470d9e1b342cf863f0631437e1a490d6a1bb0bfc86dc2a11dd5436619687e0a1af17e4367508385fe0d627b8c33521053c6619b8f191ee23a5a86ac6911d99434e34187dca1a303840d650cf8cf20cf474b50cd867e3a5a865c2ab03c543261a182110fcd431e10b8246a18b085c13a50c3842e1712860c157062d42fe1eb85fb082942f618d8664a177110426c50b98ce2405285bc6b31e421b32591c5d3164542d6043802ca0ab19c482a502b8ba640aa859ce8d1e7d42c60e4853ea15f1ecc36650ad8b4a1362753c67b1d4d42ae19886710d6d098605685fb04c142a637887f08e631cc40d050a78cd24052852c5c3048d428e1eb80ad0bf6104a850c0db08052ace5598acb06562c0a559c331065e2aca84fc07500f206b278cc6490c9e3c6436b509d80ee0e1a84dc47b08f219ec1c350998b4a136a84bc44f08f5425678784d8a1270dec23b509180e61112847c1510625423638686e8a1170724844c5e10a89421e2cc86b2a10b0a7c18b47e9868e1fa2841c21b063d0a8e1518664a1031fcc27e507f8d0219a4836507d900641ee37186b2a0f3173c33786b2a0ef086c83850758382090a839c38909551ebe3d784fca0e30ccc756506f8d1a))) (q (q (ReplayFast.packedGroup 6 0xffa994c7f90f7a14d2993c0d520354c9617f8ef6a643107c99053238c9e0bca990c0ad1a554c7e2ec820b0c4a3dec1ff531d8b96468298dc66924014c66051821d01314c5e2fe85609f9f03a47e7514d824e453298ac4a502454c4e2ea853ea6230ab4081514f8202453a986c08126194c3e2c38ea58bbe3a920ebc25d03ad4c3605f809ea61708b42e2530986c60e9c1b95307810a4aea7dcc0491f714c161f980a6a4df037c93741d78a92075a981c1650302068a980c3bf0296124c28584d2a53b0aec94e424b879a4bea120c2410b62092a890c021003a00540139120a5ff046c97ec71f07254bee0a58e8ea36f009c0f182ad236d15562aa81e30c02163a97cc53b0b191dae3b584c2a5ef0ef41cd52f59f560692979c16b25c54bc633d81caa5df48a40e552ed87f6029a975c0db014d4ba678081a0a5cf0fcc21e52e581960f8404f52e38106027a970c3a9071d4b7e106807ea5331d4438e4fcf824e4a647e752dd810202fc05852db877e0e6a96cc72d034d034e04380d3014d4b5e1038ed890db117423682e890d721b4435807ea5ab0f2428a84d2a2b301248ac52d3802a007403f52d18026006c03f42d385a60b1433241079f52041a8d6c07300ee46b2967c04503021cc2966c369070d4b2e3ed87c10a9d4b26003809ea58f01241b19052a58b08342c652c3859e40e28bfc12f22fd022e045808d0b894abe24b92ae800b00cc0d3872d0e5e1c34376800502114b0629d8386a57f097405752bd8e5e068295dc40d01614ae60c68257015d446e0c6911aa4ef00cc93b52b7930225bc19689d4a56b0d8c2a48390a56702041f080a0a563138436252af828243f2956c44f09693a3e01c80db00fd1dc61b9873b0ee10d061a08e8e84cf099c13685c4a557122408c52a980f201ec2ad858ea28f0f1c8a352a78a0e06b2952c5391e054a8e0a0849702450bf6375875105f94a863a181d4a20f00d409680450772441a3cdc13302121e6c261529f893e03f4091529d83e20bf294dc20d040a14fa94cd10f02114a5e3b98f7900060e3a90ec0cd24394a56221843d0bb2101a949c1a31e020422831c3bb20c51d5e0728756a52309a40f1802301694a3e01b83b11ef14a3604280aea517252449a8345126119e633c867503952f9e5f3817502d22dca944c48917bd4a1e0478f3ca24b0304892528597de13e45f652818b7a4a025d0c0c117414a0e2f2864b21994a061249127048d49fe3068c0aa4fb197c325837108f949ee0938fcf81d2045a563c7ad0f4d2b162928527158a15b45634c1998323f3c6165279826e04bc5e152779ef21c44084526181a64982925d24b03412f9e5f3816716fd49d601e80390491449e292852b224d49ce06880c3174149c62728386a4df0fdc0534c1983e607b460c473583621cd25ddcbbb02e605a45d74bbb977605945f3526d818e033c5c241078e1a041a92fd25f16fe05c45dd525f82e6497a935c01b00c6029a934c24324cf0b449125265990e13e4648526384860bfc9125261810e02d292fc17516dd497692e8c4d03d230ea92ec1f703da30c292dcc8509f2323a92ccbc309f22f0292bcbbf09122eb237bc0c701061bda92ac77f07c9494e91d8ca2a4a3095c5d351998b92466291dc5250a4e48ea927c5130d793ef608c8fbd098548ee91d89d18ada15cc4e8524d817e3de290fc13b243d1bde04e86f70345492e3958715022d4896292852b244949262928527139215ac4e352478042029a603c52f180d49160948118a48701240228bd6a483029c0108112a47f194c32f85270a520e74258523d9946324c34d8c5ca477149429389d90ad6274a91cc44909ad48de7d4809ca46b324c64584f9182948ce1f8923187860e1a911c03b244548be329866105e548b61e180df07e611128b5c0df22d54876376921ca07b40f4140522b9e0609c2913c0df0879489610281ca97bb31ec647848917b93ba62068ee8a44703cc0448f3ca2872e340b88bc8a1631eac7ca83129a6f0f5c26c4bab879618940728442913b17b436746ef8cfa42c2175c04505d633a22afc6ef098512a62d485b104e912863b9879e85d72ea45d580471a12012469384a10abe22742ad84a91a6e34b4175845b245134de0238d0905ca344c0248d270942156c91344a9808e34241728d130092349c250855b1a6a12a434d8d2c8953011c68491431e0634045d48bab0092349c250855f113a156c69a82eb0cca116c22e84a8913b012469380471a1212842ad8d350abe450c5d58ba90c9e19ec1728f031a26340434d8d2d08b611b4254cd230952337a250d143008e34240248d27009a2eac5d482ed05d60b94689889d09321284696867b244a489a44ecd13008e34240248d271e1a348c69b867b1e0634049128d350d3614bc696889d08da488a912c201244934de0248d271a262eac69b83bf0782489c69652298bc214f2913c69b1a6948961e0858ca4470aec66f521f81e2044a8a1c0471a1201246938bab175219fc8a1921f0cfe011c68480491a4e2eac5d482ed05d61994228839aa4430ccc744521f8092349c1e08d35077e34b40238d0905ca1a6c689476b8ed61e7a254c2bb0a5e2272250c4a1095219928a1c4a10952450a90ec72f03493be677c9142a00719dc801521b85521a54179521983963c0c1038562a42f0abc112831ea42b) (ReplayFast.packedGroup 6 0x12bc3498f06a8733c1c23e508da11a042aa1bc56d0fdd466621191988b4305542d054358bae3f22a19c5f71e5150c61958a0894eb0cac53a42358bb21f2a114c229046a1712a17c16f198d3fc610b939b0bb618043e58fc904863fc41038fb4a85b10c4317542b8862146a22ac5ed0bee28e21bec45507b20df40164d1b815a346aa14c0ad217d509e9ad9064a84b054c6e4542382aa292aa10c2d106bd507e2ed8628a83b1d4c18853ff8bfa4ffa8d8c573236115969c68564a83716a4a0d4f918c0e3e42a0dd163080e0f0c221541984123bb2a0bc14903595056143940ca827055426b54118d1e3b32835c02702b5087e1e9860f20d6103a0eec21f03b91d763ae8318a7ff17549ff540f879610f2a06c21723653cee2b6854a8f7f1a047b744418f7e110479d540b8bda3cea04bc09702c55026293858719454bae04492eaa80f0a7c1615405868a22723e5c28f0f9544be1a285f9042244ba15ac533056a1a7a81fc56b207e0ad4299540385420bfc1785401839a41329ffc57b0c511f262fd83d30f914efe1eb93bea7fb1a449fdc4ed0db14fe614b835aa7ef0a3c13753f58b72091a29ec5d50a794fce2ed824486fb4e341be836ea7e30a1c12253ef8bee1b229f6c5db048d4dae14f935b26d646829f5c34522114fa63488333264a41c474480f90e654f9e3fd90aaa013402435b4b598ae62d629b0c32d26c142a614f90a923414f9610b828723194a460fe9290a7c70d0c9a653e181aa02da879c34321e544de1559136a7bf391c72693dd8d3638c29edc68f0cc94dd609d9374a7b31fec80a53d782ae438426b53d59d0a22729e9c1fb03c54d869b087e0a7a3020405f80a0a6d318049b44f6b8d5a181c7b553cf9bd235a40b88cd6a79b180c2b050c38bca4a0c86153cb807e00f42a253c98d1e12aa22bc5230bea0f5c2d341038242115c08153c78af64552869c52321a51d3e3a787fc844f1a5c11351bb82ae05444e241dd83ba46ea9e2c5df08054f0e80c8a9aa7830f4c2d34d2f831a34ba9dfc5fb0b4d4ef602780510ac94eee2e18244a7734d6443f474183a21d0438d53958bd64e529dbc1b303c54ed62f5856d0d0615329d9c56d0d061a7a9d8c41b23a94ebe3e287eea75b1a0c2a553ab8bde4e9a9d4c5c90ae6183a9d3c41b0c1d46c689f91b10c1d168626d85a10fb94e960aa8a54a747073417d82f0a743180c3468562a73f1aa43d287ab0fba3e542d183188f130e343c487eea73b16bc2e18248a73700f401c8240a73305440ab89c286d30da41ee539787ae136a78bc5ef1e2d4e562b68610a35f17248d753938116029a14ac295011209229c8c5a90b6e0ffa9c7c371227d3d160128f44a71b01441cc802ca71707fc0f15389a03609ba8c6c1e12319440634a910096c315b45b05387848e034c862538584e23e0413c5383804a02da9b2c2af26ca0c9a9c0d2130b1e14f27accf5903c5413634185eb0ada1534826869e8a9f17d41c687890a9d14fe2f082310a7e15141e38f2ea0af3cec224905710054dfe3d484d8a6fb0a5c9bdc5db0c5941d610c9074a6f304fc091537783c21a548aa82f10ace0bec34f51bb8c0a09c48dd8562a6eb03c409150958b9e19bc299443387aa425483c442f886610ba9b9c1531e7d4dc62ed821b04854dbe2b9936da24622728d2c5ed0b9222742b991a49f1b18148aa81e10ace3e329b5d06526bf1fc42cf935ea6d3085c2ed85c4a6cf055c36786cd0b3e167431e8480a6cb008c013815ca06f0f5481b53638b52192436b534f8c8a136a8e6d1cd0c2141968328f289f6b10dc7da534da3423e3c86c508f853e0cac84752cb8a464b2a002c12f00094b3e09492cea06719ec819476b87621daa949c12f25254b1e1d392c6a52f012494b42278d5e089a765c3d51d953a2e3548e8aa68f0ee49a65119831a44620ebc1ed03ad46de7ab91b6a6371a0498d52b9810a4ae2981c12926051bde0b386f6a32b03148ca5185825246128c8c0f1232145f6106917ca2e70f348b94eb18b563ac298cc131268d3e8e0268fa2a2db0bfc8b65307818a4c1a95dc0c525754ad61d992b48aab08042aa52ab825a4aaa959c0c525654a4606b9290a30304bc8c0513b817e44ea81fc683207d4be610392f8a5ab081c9a75149840e4522960c14b25a94a061ed9318a243043c8905147840e451a8d5c3c7258106f60f381bca27f17248d551358b564a023f7c5f50fdd422e1de913e929b02fc89a47df824e1f7a361cf3912990bae02182ea8cfb19f484545e38bc61b0a783c3bb1e0d0a9615382a4a18f0a2486353619f2a1ff435b535f9d8e0c429aec15509b14d6e2c9859b225d475e15082ff23ad05861048160a6b319ec2a15357877a0e8297cc3c725f1128625084c2a6ab011409686eca6a7137c278535181b2406a9a7c53b03954d360fc934b82721bb29a4c5db0c554d1e15d810ca68b037c1fb913ca6871c440855341a0be161a99fc5a90b72090a99ec0d901691d5e1058756812f025c04a85c4a60b037c98242a5854a00b299dc49309d94ce62ec85c4a66f174c1ea83e29f4704f47d1476b8ed60dca99ac68f1f990a8e35782a2a667099c06b8092a3ab0f4c1f1516d8542475288dc3bd0739446688d80ef223109de03b916c84df09dc2dc826ea66313a4517532f842e0a1c2548246a65b0a1c1ab532b8bce)) (q (ReplayFast.packedGroup 6 0xa4c7ab4b6196d22d849b2545fa8be14c2a7ccc2f18ba0aec5e454f784023d5a5b0c5730a4a149c5b054f58c1a313aa79c6530cc209a417854f181e23fe293fcc1324fe2ffaa77c00723012da629385250b0e2da2943c0f9250d2da62928b650a4e2da42b58ca2a9db07f41ae54eb8a4a149c2c35251879a162a61dd251187553a61e48442a9bb1494a6e54e7879644b2a72c5b10b7218a2a71c4e90db15386063812f02e20682a6fcd611aaa096466f54dd889e19ec75a54db889e12c27cec3c91f395366a1e94c4a9af17b4a6ac5cb2635534e2e58f4c82fb026c0be54d19bd239e427c8e72a99f2e345e48171182940961d99024a99b174c334856d23d2405256bc66915ad532e73a8e6d081a34ca3d8c4190f6253267a386e31fc618dc80a50cd8bae19dc86654c780ca134a785c6831e1553162fb948ca987200c3719078a8d7173c7c1856928d6201aa60c6030d1a4ef23a7c33129490b0e19890ab0e9e0b0a96bc03d25ad52fe014839a896b013402884b4a97b236446b802ca9771a5c1558664a97312246c654b7883239caa5acf631e7d3eee1eb87bb1f763c72a59c13f21f9470635391c10c824efa19ec33d25611b2e2fc86caa96313a48ab54af87ae52048028414a87b200c874cf471a6d0c66224943d21d20c6440194ad8b3e3ca29cbc449272d52ae1de839ea9530a7c338941c95ff0cec57f50858d123ca278ec68b1e39077e0ef91169fa30cac0aa908484c308441308fd11d0d3d5629085cf1eaa3f823a9c753062d459e1089166a25b149c292858c8d971b2ca548639225952a679486330d95529e76281e2a94b172c35a4f93842e3e4aa51cd83030e345a78ec5f51e39528610082ee9f27181c7c9549f811200b2a4ec33f0d894d7e1a38f28a6b74d6ca13935f0d692d4633f803d00760b72379cec516a106f60d886f303791cd602387348e4f1aa43934f738bfe3dcaa4dd1fb14d94d3e2b587eea183055c860864509ad4326224815709b52c068378b008e4f055c1eb90af0eb21e9c9a790c8832b055c1eb81950e4e3d1c3aa84db0c8a3df28e7c685071a17d48e74f8b8d0a3e2a9d3c5ef274d431e2ed90c6a3d71a0c8f554999c4214bc6f85497a08a1ae2a49c56707124f329d7c34513e9473e2b591cea74f15cc9d353a39cea14546f551fd8bfa47f232bc6572655445634087bf222a47929cfc5f90d9147ce0aa8f3ea2cf0d0c18a5123868a1b3a88ec6cf0d9a167c88e50af84224efa184c5db052e0cec184500ba73e136a745c5db267e18b2580c5871d012bfe17f835695f71a2c3c44af7a75e1e9a577cf631d8e3a2a333c7f70f1e1fe43e286830cce193c324854d27461a7a310c6210b892b8e17f835c95af1a0c2e5856d23e52ac62e593b50f221aca541c68122461efa219c43315dd286614b93ec886728642198b010d023ae457f86691d1a524a4c1c5d30c7a18cc8058fe28867260c56b83d508662bdc50c93fd0d1e3b345718a830832428c3c18f4722ce13624c1ca191306054c85787a90ff62ac48018afe956342ac83c8ab11d4e2bea857c4d907ae2b8a82cc7b31e7e42bc36787a90c66164c82c5493a6e6260a219caef08662864a128982a0ab19ec1c28401242610ba219d49729262bfc50c84df0a0e057c577898315ae054c2e983d509b210cc6cd87a915f61fec35c905502e62ac46a384710cf94b7e1e592dea92f28645778983292b057c0a98dcaa927138450c898315de50960af9424a9230f5482b47f3883e172c27d87f30d65523e1eb85f720ad523634086c8a0e741cc207548ba2c652262318408a90f18dc359516782a6260a39ac1e70e691c6638c873f22cd521604080aea607061c06093031f5a4a32a41c1431dc1423609980eb21193b2e2248eca9fdb12e47f653d98f524f62a40c4491f6d3f0e84a8fc320f14cde1d883b5266d51fe0aa8d36821b3c0408647dd8bb21f72a04c3d50b4d1e8e1a387a2a6cb1494a044225844a4d9295cc0c3257146561d49194a82b0ceca0a54338d1250ca861c6ab218551f61e687c6a19f175c86752078cde481a824c66b209151ee03a8590a8f315ec80954778f7a4e3a185c68d1d990c261af862d06120c2a9e6c68d27991f76218862c8b471e943d587dd1f2a168c18b531f8bb2189c98f862ca8d301eca3454759e8e1eea2eec5dd279551ce2b99466a8e30a5c19d867d039246cc99f87d7043a4c149be546f80e610f2a36c41923a951ae3d69466a8d301cc21f47b18f6213eaa33c5ef083e183aa32c5eb0c1d518e2b989d6a0430dc42b39020a8c329ac2b68a6c8dab13a436a513981d244e278bc5cd1e2d4ea62f7841f2751517e7e186b2a8bb0d9c1c350e98eaa3d1c874545b8cf648a2a2cc5db1f91515e2f6860ea3cf10648f349938ba6173c4c954558cf6404c1c2856720ce11da7dec12d1f79514e210840e822319fc23b847b06fe0442a28c47b08fe133c1c350e9a1d2136a96ac1b325a94f062e993c0a89f4be499f544d8b6e101aa25c6a90bf208442d3544982a22942a23d13f23ca0dc425b8476a3cb19ac8f24111822201faa22c217270d0c2e1858fb4a883176ca2054438bca433aa20c29704824cfc121912b26f94d9e25c84fa8f471e8c74e9366a87f0cec5604271842e18041448270a87b3e54405875b0f521124794859d09b508d62188234a877) (ReplayFast.packedGroup 6 0xa6436e850d24e10dfe0ff837f18a614c61a98c4086ff11ac14985250a520f0c1c383df261a1be405f8031071200fc1bf8fa30a610dfe02181e51f8a31aa0ffc2930a4a14a41e1838707be4c3437a86ff129a093437c870f1f5202fc01880430152149c295825904ae0dfc61d81e303fe07ec0f28c5b185a3f1498c8c9108d62f1a1bfc0e324660e2432f864b075a07dc374837f020a11ec28a927086ff53ec01f837f0a6a01347fc80f1177914d6383846b0a630f0c91f80e3246649c4286853086ff0494071923306fe1c1c23592710a1a14d2383c5270a562ed45d681e303fe04ac5dc437f977a0a0eaa480e30ca6197c23584ab0a1a06b2059c3c7016602fc061837f29f6378c5bd40b38a4a14a41e3838707be02cc37c930d05060dfe2928529078e0e1c0548b8507f60dfc4138e8f041608045e28c4504ae30da149d4fb171902ce2948525078e0e1c0548c3116c202cc0408bc5050748cc0718fcb24e102ce0548b611862149429483c7070e0f7c02180b30e0e1c043a58fa9013e2f14a7d8b7b20821824141829303d22de2820c70f0a4a0f1c293858b208207941038b7d16ee00d498c8fc516de11ac5c3527186fe06b27e5c5250a4e10c42c34bc58a4a14a41e383870b6616f45c283fb104e0dfc4a88bc51d1d2d861e38b6098630f1c12694f7186230dc12b8b61188930c61e38c311bc714942938de298633f2c12694f7186209646194fcb84ae0974a75862518813f161d5934a980b1494293852918160f0c91994fb070e2dd41ef8031010202fc04f86f90dea1bfc059824d180a53dc5fe825717fe378e3128fc4980b1c3c0218c13075a075c606846b176245345e78c05180204c40fc86ec980b0b945fe825d1809075e1d6873f0086197c32584b7268e11ec600926717f607cc9aa8bcf05ca30140eb8bfc84930a141248c73181e149429489a31bc6159c1e3927128be26a26f1c527134a14944d1856b182509261c4828518e6092464b86530b66197c231847107f654244c592831352378c28384ab0dba267c4ce90e50531378e20b89a1192a108c4d34249850a092229ac6530cbe12acaa4853197ba2672124c52513464a0c4d4866f0b9e149c4d285bd0b56092419486b50ff21ef429885350ad206ec7e589a684934a0c4d48525134616f42d593290491373e2b48627134d30ae24b84ec978b0804139428598e654fc5e28be31856303ca7d8c0b018a010c2318471181a54245d88de30266304c019816d180608ec11b8bff1b9e49fc1424c2b96ea3f642388c0e978b54fc6398c2b192e11c45e2552b994653d46454bc598e6325ca9b952b2aa616cc3298bc50a0e312a5e2cbc502d62e22aa9d53708c6194c32f85250a5212ac2838f61070e4d4caa8c6532a9f16cc36b55378a4e3c1aa95cc73192e1494294952b070e137c63985b308c6194c32f953709561b5c9a9553789da2fc2a95c07700f64a9c5f84ee989123ef264ac5b30b56189a62fc1f10abd0dfe01f865f0a4a14a403d807900ca01cc0a5837f070d30ae63985271e0e54fc6158c73192e141c1fd952a98971b5c275437f8222197c325837f08f6050c9698112985731cca7d8bf118f63214aa78c5f2a6e2f140198c9508c60feca848c8f193604cc941823b046e139c6158c4b09ee07bc3068ee8aa9f05b4a9b8bc4aa9b16cc29285ab0a4e161c5b0862ca9f7149429483c329f5552e642840d18f5517e33785cf28bd552609e90fca13b1494294808907f642749765547809a03e4a4f55458a12550e0719541829606b2a9fc15f066a16f4330831eaa7b43dc278553b81b606b2a84c65f0a4a14a432583c72a1154e683b815eaa6f11c464a553582864002603c3bf180d54ce329865f009a014425850b5809642d2a98c3c909a53cf60788f3caa5f16ac32586bcaa5b197c3258476aa574a0c27353a580964e92994c1bb265152ae29385292955527e29585290072527a94ec1fd04d23d5a893c13125390b6e330864b04620b6c89355238b6616f413a94f6a9cf03040668b9a852716cc2d5829329ce53dc31454e78b563f243e5820129cd2e4ea91818103062e4aa94c04b009e09e2a93c6111e665292a92cb51114d548e5e7818d172d4e9601d852b0a52023c079802ca37746ec9d28948aa4305c45bb54f18cc2192c5a882d905b608cca78551faa3a2b3455a832f12e95476a8e833106562c1aa8ec9e3065a26225ebcbd317be15245eb551ba43e3d92a8cd51718ed5456a8a8c089eb73d6c1dc83b719053d6e7ad8c90a46714942949232aa2f321c2a48c36aa2b2ff42a48c12aa27544c65153298b9e19bc9949078aa2730f42a48c7eaa23328c639852f185d2da65b48c12a48f40e426f9246aa1f0f345b04fd99fb2542e0b88167175d3aee10694e696c3082c89642998532542c1068b6105fe539c9128ebb0b6616ac1a6862caa170a645b0950b0b6616ac1a68628aa170a645b0950b244a3aee2de85ab1d7554362de85ab0491542e17f8298aa1348141c35507859a091aa4bd4970d3d2e565e68b95030e2f8aa82c20103c53f667ec8bb0aa0707f47ab429996c20a645b095018ca6198417885b30a4a16ac293862d0c520f2c100858ca9ff0a3c1ae54a9865a52a2a7ec3cb26f953ee1f98386980f149c2948499073d0a66329866105320a3c7ab82f096d3301c5fd42938512)))) (q (q (q (ReplayFast.packedGroup 6 0x48cc5dc8bc10066157a0d3cc73246602cc4a680d324d9000e6398c97246602cc5628c9718e648cc7ad800503ae0a140018041016604dc17d81a708520e445c686e900c23ea43bc83950e7e11c45df473fa46611c45e08baf085a10343068b91176e1c3e06b901a885331cc919847107f62f045df840d01a62e420d3cc9718e648cc7ad800503ae0a1402080b3026e00cc03086ed0ef21cbc0d38b8d07f6157c5dc842d0c1215b439f41a7816605c40d3439582ce4b8a1c8c033006a00c44078b6e80832c941729242800702cc09b8c73246600fc292839516fa2ee4214878b0ef21c3c020800308e22efc019917f00c22fac0219243250e2e72001c76322b2000c1c8856b11fa137c4614bb9890602cc09b8c73246631dc024848917b204fc87e8bed175a11c45e04bad82ca30aa5becc73246602cc562c0bd129a49b404392ec872b04dc26187990ede2b1406780cd129a31dc6228395253a545a562c4c30f3e2eb494b8c76850b54dc63941d798e6149c78380b3026e31cc64b923324ca075c5c58c87019e3d6c63e804900621ba4386800508e2157c5e38483104e460409f80e70245075e63e8049016631cc64b9233190e033c93281371eb611c45e3803316f900166398c9724663d6c05985250a522b14142800503ae32446438b8b24ca033c23883fb178e0e1c01983bb18fa01245bec55f0dd2209c386954722fe2fd20ebcc73192e0a1400280b3158a48cc7ad85250a5211c40eb8c5918ae2df45dc84f9019e0fec019838707763154024855f0dd212243868bd522fe551c5f241d798e6325c9198471183a0a1400280b3158a3d6c0eb8c9718e611c491980b30d36320c0678c04985703ac93b4c1d80661a6c5e141d798e6325c142800500861a6c5c381d71745301664b80b318e61ba4386869b17862e1c8bf909d17dd0a1660281f703f207cc61f82851839301662d81f503e231341428c2c800b301405980c718e6325c9198f5b185630c42388005178d30c60598c7302e211c45e34c2b992e02cc6398c2b186205c42388bb8986331cc64b92331856301405980c700622b147ad8c311f723152615cc73192e30ac34d8471178530ae60280b3158a31cc64b92331eb605c4618869b185631e2618c5250a520eec1c384df249130160598ac518e6325c9198f5b0a4e496c9328bd724b2301462c81f9185631e478684a5230a2f6a615c1f9016605c406380310092456437486f90e1a45148c04c05816631cc64b923324ca13e434d8c5697af31cc2388c96902308347bd480f96ee499c5be404180821494408856b0ae2203c030481180821494293890f102215d40304bc5809a3cf25d6c3b508523e842614ba183064c1a16dc18105b52dee06680c716f52d8609b812917b52ca6244855e964b01240238c34958b04dc4d2c13518b1268e0f28f57183125360678ba0904f32449448c7c8e7f14942938b290ae62c92383c527158a15ac2b98ac88a6303bc0c78fbc85b703bc7de4293a53a0a4a142c47105b5075e1fd80d2816702cc0eb8c1484e7083477641d784e62ea40eb8c9e84e7325c2838c9e849353d465141d781aa194c05c8ecd09e107563139252816731cc14280b303ae31cc0ea8273049211c40a185271e0e149429885ab0b7614942948387080a036c32985b30cc23ecc98f42738a4e3c1c1e382728deb325491d42498a4e3c1caa5865f0c96092423d85072aa213c229ac31f02bd09ce64a82728493149c78382492a9514c62c38273a476321c2068c7c8493142c23185bb0b56149429483c5070e101461580db029600fc13986530cc23eca0eacc7303aa197c919864b049211ea14cc12722710a4e329866105f10a0e2d985ab1d760d4c314427380fe0c14917424981c61454919927083ab31cca7d85271e0e02a401f814303aa013407882831ff10756639846b0a4a14a41e1838707be53ec07185271e0e194c32f84b103aa1be4986824917110756639846b0a4e3c1c32f86530962149429483c3070e53ec20b803f0b6616ac325827317ba075492784310dba0a642fb829286ff544c4724293936226dc4da85cf23610756071844318f62e240ea8c8e84e711ac2938f070cbe194c25883c301c6092628684431f9a13aa0ffc50d2a69075605f80310286038c02185bd0b560eac0ff93551f8a2f549338ee317a22f4c0d881d51bc609120eacbd30e7e2f5c0ea41ff8286038c0f2807f009e07fc14b925c83ff079489641d78a4e3c1c2928529181210346058c11078648cca7d838716ea0f7c98686f90e1e07fc2358c0d0e7e2dd405f8031008602a40eb8c131bc6548c5ff8bfd04ae07a40e88fc5036230049338bfa83ff194c2d9865f0c962ec423d914d0a122f3c24b8c4a81670a1463980b303fe54dc60441ff98e61494293852903fe0f0c91980e3070e54dc9388fcb134a268c2b58c7c83ff31cc2938f070a4a31cc0ff83c70a4e163405485b30b7a082c1008c43186a09cc12b895083ff54dc63e85b30a4a16ac29389a51b9e268a059c28518e614942938249180a02cc0ff8c87134a268c2b48c95134d07fe292852907860e1c1ef8293261a44ec37c86f50e1e1bfc4a681ff06fe14d42988c41177a314c16d9319183d14d632985b306921b5c14c437f8526149429483c3070e0f7c98686f50dfe253489d80e32466194c2d9837f0692) (ReplayFast.packedGroup 6 0x25040aa8a4c8023000c0598c0906c6304c0298059006e2ff4a8a81b100221b7c3b3873d256a02ac0e94283801a02cc00183710a4a149c1418c0b059a527c02b804f00a22e5c0618bff04660a145b49515121d0b3600180b3001a0a0c605934501e60a4e1b8864b08510a0e05980c501a22e5c1498bfe80b7302c06280d1172e2ffc94e82f880af00e42958529216900365c682cd0506003406480b317fe02f438486f4801b48bc5c680bf0166003494e8353172d003691784a1050a0a0c25894ab0166015c02d8059000614541a98c0d17fa5454604836309120e4c97f8777001a4a8228ad22f01660d4c5e744b18ca6197c39784b089432e3406480cb0166302c1c88c4485072e340658c8b059a02f41e484a108860a0c91744a181663052166cb8d01660b3425085150a123042250c0cb19150b365c680cb0ca6197c25084b1059a322a250cb8d0166000c1b8865f0c961cfc3a0877909421d8c5e74779981a144c64644a189ee032405f80b300ae016c0018779172e2ffc6048285253a0d8c244951509420e4a3bcc00306e2197c32587638a2611da3a0cb8d019602cc60587410a0e32123a0c00306e254b239fc5270a520e8a397c3bd247d1c260a181ac8deb49f4001469982864a9a1c8c353245d02ce02d80bd0006031c06080b3072249b45b68285253a2e2c5bc82cd17060d8c2a4869916e24d445b980ef03021bd438483930e3e4912384c2cd1706000c1b885bb09122e245c385090792119c94a46f58722031c34c8b7100b649b40608b6d01664a745bc828517160b345c1854926a22dcc0c086f500060d8c02580bd16de1c242448b870792121a384d2fd0fbd1a660638391016649b41428b8b01822db494e8b79059a2e0c2a486f500964a1c34c46f580061494293803d121a14bc5bb4699818e0e445b980b301822db4936869904620e4406380b301822db494e8b7916ee000c9368285171614bc1668b830a9214942938b81030a298234ccb73253a2de41428b8b0b7a19845bf83251702149c18784330a920b345c1439181820e445d4448782c248ba214c65f08fd0e460438f8101650b36293852922350a161e58de283af0d8c1c741078e82045a059c0cd019e539c5bd8c45010e49bc624405d83ee07e40f98285187d000e639800308c6325a020c0c722fe44141ca400f81d6060c9494005875a3de2001cc73192e48cc00183c72a99000e05985270a56000c0f28bd7000a324400781f703e607b46238c3904660e4408381e2800b2f5c00181e5000a31cc64b92331eb602cc2d985bd0a4a16ac293852b0a5201040f9805d07f60e1c1dd81d703c60b94214922504660b349c344299766309460f8bd1184213e407481891dd1075e92e823318310176001804103da2f5c0028c73192e48cc05981d7186e13e402e41d781662f5c001804103e600140f281f7050a0e4402c82e503ad0e4692f82312a422eca142c5bd0b56306ca83922483af149c29581e3049a02cc94e810717662ddc60f8bd117320624a4281a79d6e49ea083c231218e48ea02ec1a700ba01645da8b7918322f4c0b892250566041c39681a3031230ca0d3c05d00b20b945da8b7918324894159817103ad01065eb800300ba01640028c73192e48cc0599265178e010491282b3059a318c0b981a71716075e08392d8834f2f5c5e380b3192e00140018c73246649940209225059a318c0b985250a520fec119838724ba0eec02f82e5104d010602c80b318e630644d18c2d049a07bc1728c6d189a2f7c0c4929d24f62e9c38d93030e0a2fd4a42909d1715003e64881f31851000e6398c9708e2000c5e180b324f20014142804118e6325c9198c83019e3d6c5d68bef001e42745c3400f800602cc6398c9724663d6c93c8bc31906033c002828500822eb45f78033192231e48ac872f001e00fc0b8918503462f6c02692871746062c635400f800631cc64b92331eb602cc293925b034e2e1c0078f0d094a11c45ed918524b1003e00282fb034e0e440018b87016631cc64b92331906033c7ad804118f2003c1ef8c73192e48cc059847124f2496437481711f52027c0039276801f02cc6398c972466320c06785250a520e1c238807b24f24964374806102e246145d68fa90ece49dc5ed9285000e003c87e809f0906106497041a7816631cc64b92330006320c06780051eb61494294847107f649e492c838700ee0eec0208bad227a4a12001cc73192e48cc0598ac50166000c27c800518e6325c9198f5b050a010409b85250a52069c01986e900c23ea4386876703ae0e1c03b8bb9175a4a14214913d170910a663b9181230a003c5ec839305ca54620ebcc73192e48cc05984f907be0fec5c2817129de027a0d3c0b3000631cc64b923308e24962001c00518e6325c9198f5b050a01040eb80b3026e0bec292852900060f7c1c3847100f6069c21483910dda157c3978483090e2dbc92b90fd2a162ebc0d181851779121e020813705f60e442af807b175a120c5fb86f502e22e0c24490fd16e110a664b8c7324663d6c00282850a52149400183df08e2069c214838700f601dc02081d7016604dc17d909d01a6029c010848700662eb42af8beb090612240918bcc890f04dc2928bbf175e2e442068ba10e061c247d786ed0ef2130c01a88d10856121c34c91ae88530104059813718e6)) (q (ReplayFast.packedGroup 6 0xf43ea487f800200e401e887f068a225a39ec73d0b26173c3bc8039000200f45be887f0d9e200c3aa8737112f1f54456473d8e7a224c7a688968e7b19c4340907d0e791bc63a088c9114200f475289110b9e1bc243bc21b24e91b2e10886ca909721dc7a6887c8f1b22a47a688aa8ef32df444d473d8002442479485f710ed1cde1a290d88de300044428f39115e199e10883452951171e7b783dd9e42468a14ecec71d0a0d1c88e402f8bda1842000cfd5007a00fc486873d00021de419d88ef0cd6199c47b88f300a6225a000c73d000200bc33389291e9e23fa017c66700021cf41ea87bf10063cb47a3883909b22ddc42540018002199c14e802f118a177433d8b7d1196171c1ee88be805f00ec01c802f003200f401f806f00e23a9426f847908023f6c3b184170a121644488839b19b24e8c7408d6b1cca39b409780c70af24b1a14ec001007600e401e803f00de01c4296829d09be11e42008fdb0a1216447018e80853b19ac29086670d021cdc25b84c5053a1f8c8f28fd511910a7645d86670d4a3a143c688bf08923dd47c186f1022a231c14e91008e6f00ec01f847909c222fc46585cf07bb3d3445b400180de01c439b852d00023f542c8400180020f7446087370cd6199c340803b007e4554463856b1f062014a61878f11961a747c58677096e3fac45d43dd8e6e0f7446f85670ad645544784921808a409a484d4c512073c8485348df8e6e14b4000806b00de01c47ea88cf8b2211143c4c039007e336c73383e11ced0f7639b85d10cd6199c340852100021a94009801907aa1e2446f84b707ba233c88a85f7298a3d3c4838807100a242430085d70b4e1e3c355820f0d3a17142b585271205237e33388cf007600fc1ea85f71e9e415c48488df0cee3faa3c4c6670e6e1e244908fd512491e262e885ed0ae61e22492c73d1251248633386811e9e1fb447fcfd511ad1cde01e803f0e6e243447f4737807a00fc39b890d8cf642223a4c7490fe11cde39b80010cce3f5446289110bda17343c4c4230c1e1f3c3a4ce850f7d1cde01e803f0ace4d643a489110ada1cda3a4c03f007a4d6400088c50e9250d448a4749a14e1fc474286671f061cde8aa890c8003400c01e8ea50002159c39b89150ad6455449047378002159c01e8ea50e921cdc2ec8fc88e6f00f475287368e93199c2b387490b9e15ac7a6915511a91d2633388d31e9a172c5bc47478ada243239bc8f30ae623ba000cfd50001028683d87e4800300f403780711d4a164401d8d6d0072336c8018667000224a448886690b9e1acc47988350fe205aca5a4001807a381401d8d6d0072336c8018ea50cce00fc0008915014211e425b9114814300ec6b6803919b601b403588391d0205c49538dec8003199c2f6868107be093433485cb0eee468c79a87f7019207bc140878f0e921d1c34f87371f52000405047778cd20af415d94968ccf00f4037807116e23f5433388cd1d4a16444929003007a3a9448c866b00de01c42c8892b125a246c01d803d1ada38148d187f70f1e1ddc3c446678e7a199a492cb710d0645544924789914e19fc01d803f0d3a1a7c25b82fb08fa198ca92466796e23f54495892d0cd2246c037807111f60f5480a87f70fe21e3c7b187890cf616448aa89250bd6199a48dc06d00d600f401f806f00e2159c2b9935912351e26334803b007e1354223863d0f112df601e803f0cf617542a24b7b8a423ec25bccfd51221171e2e385cf0b964f2c4884b77866a1de25b8c06b0026085c05b8f9096db3e242d290c096d3174c81b4b51831a35ea580c66308fd2b16324865508fd268e6c88cf51af1253685884d6909705540a9884a91fb22b42ee88b091a319a48fa48c389521f2a407c03d007e177c3c5c58f0a811e26833847c8ef30a1c9cd477785761a7a3b1c03b007e131423c45dd8cea17723a0c2a105fe2d4239ec33f0e791cfe1a3829f065a509a39ec2170bca49d2397c04f0096170c2db82788a2b0eeca2e44b18062010c92644a183fa0bba243c1810252492a214cfab03410b3622e846d0cc9016e02d8978852741e44c04285a40625f202dc05b131217dc34086c9100619ec33b86e3130241e44c342838576357202dd1fb130a016c4bf867b0cee26044c385cf20f21fe43d6947312f1016e02d867b1301016e324805b13123b343618979126a25f414191fb13090a0e29685fb0c1215cc58084e912f61a143c481d39d8a10ca029c5730bda173c34080531edd06c619493f880b719ec4c08677130e173c4bc8f4d12f9014e403931b15061ef48f140119cba103472c400d97c248bc0298011001a4a0c02d851307ee139a02dc01100060dc432f85bd0b56192c1a783530486499c23f405380a6016c055c2930005016e0298011017a000c1b8865f0c9611f402bc14b0a2206b2029c011001a014c2d585bb00060dc405e80570042029c1ff814309be06b202cc5872479015e0a186610c96015c089805904660d4416c405380220034029805706a601669398b9b018a3112029d2670022003405e85bd00420d3c1a98596802302cc329866100b602cc1418be301de0044059800d004249bc607401181662f8c0068039017a015c5cb80c3010a2ffc119828517f6014c008805129560ef424384b080a71494119800306e20a145b48be300ae2e4ca818f7f142e) (ReplayFast.packedGroup 6 0x8e4045439d8d2e13c4255439580ee01d42c743738d0a17bc1c6856d0507152c3e1840e84b70bbc86582f284a7031c1ca424f806600c4657421f8d0a12e48f241b58bde1eb43c3841b043d01c61e985ef081d01be12c82571c1d01b66858d0504aa3462035cd5f02e2333201fc3b106e500f6096812b1c6d00460b38010807704b408c40398846106c57040198eb63e543d487fd09b6166435c40178bca090412381b503950056000804d1f81004e2bf8626802300c406392ce80031d04036882f0bba000401d803d00223b1401c8017002a004c44488810b961a0c6b687771c09005e01e803f0a864d8c2a040138072005c037800100da3b140f18019002500e60368ec50ce601bc038824f0b15006672b825d1c2d00560368ec5002219cc3a34013802601ac00080b51a3a005c037800100da3b140f1801300d602d4417803b007a341c67f8cdd04aa0af415d8d0d1a2a0d3468840118ce60054008891100da3b143ea40158ce6177449480111222173c00b8013002a0064a5e806d00de01c401c8ec5073a162c48e82532962239a129c82f0ce200ec01e87ef071a1f046b18dfd0dc60af435a40398ce6004448880170026005400c94bd000222142fd806b00e2110c01c4011802219cc464806d00de01c4762880e807300fc01c80110ce623242ee89290d460004442882f0f1a179c4578403065a08441e88f54802301b476280110ce601b4762824f807a00fc03780710bc21e2a008c01111aa19cc46b806b00e20f7c21f806f0b16234c2b48788802300043398011110a106c2f785dd1112174c1e9806b00e20f7c21f806d105e005c01e806f04a642e43fc87870f5a103c30783890ace093c9e681e3110215246f74253807e397a127c001007a00fc2b3852f27710046036882f0ce6177412789290ce2094c20c890704b6004427488e7201a23ca008c06b00e219cc1ef843f00da004c00080b50072006401f906f073a00441f08caa84b719cc056886084a719cc035807107be10fc0098001016a34ac12786730bba24a42e9882f0ce21a8c035807107be10fc129825b19121f243f8901484a719cc2ee89290ba601ac03883df087e20bc9a688af106a0cc419a8e3c849f01ac038867307be10fc0098001016a00f420d824f04a6308c6138cfd1bf2173412c825b1e2e1f243e742538076359441782bb1c6a20bc15e8e450bba00e41a7883919a205c46f2424f8b9a20bc35186710d66106c2e685fb07a601ac038867307be10fc0368013000202d400b806f0ff21fc43c387ad0c26183c2b3825308222e7c1c487c9279a093c0f18d0284a7106c2e6825904a631a43e4406d905e19cc2ee828300d601c4496892b11b619c42e5806d1216110c20f8801119a40543fc87ad0ec6519a400c5dd050624b42e58001111a17c401c803d007e468c3fc87ad0c2609ec2f388008b87170c201406d850619cc49588db105e21043fc87f70f0e1e3c03647638506246a036c5dd050624b43388001111a01b4035806f00e21d8c26f88cd11f6106c851886a8ec70a0c01d803f0ec611e447584b712361a1434e4841850619cc49585dd125a20bc338874f108121262e593e2905f20bc44c867311420004437806b002601c405a884908864c84449482f90960a0c45394e3105d212e1418691114d20be44a800110de0a0c453806b0026006403880b511263b141cd88491ffa227a3ebc6911f8d19ce3eb8335050619cc8fd8b7d123119ce8fd884b105e1f5c14188b504220a7c2ee8283125a173c339832910821ad43f88ec7062e055447d484b850600048fd888c905f0a0c8fd88a68bbb0cfc2ee86910dae16a42dc92748e8f1f543a346f185520be22eec2830bba400c46645dd8506177448c882f0de224aa417c3df238e1774035806f00e218242b988ce8023004469048198cfe470a3eac5730ad62472378c29710310a0e4398283066e179443b428390e61d04378828304f62062378c6810faa212c45788a110fa0cac41a428390e61774340874110961bc419f828311fa226c43e832b105d0a0e03787d500e221cc2ee85910d02212c2fc803b0cd617242b991a50c2247341a287d311221db4141853290e71bc443f87d51252212c2fc8039007a00fc44b88a3113a245440385e10f5a15042b386110c2a173420b8f39119622c42018873273922ae7ca880b1139225e378889690ff1bc413d939b066a21fa454c16b1b45228e37891a5112f0d1479c88b090ff21cc458487d853e44ba3eac7d50faf00e401e87d68fab0cfc3788039007a21cc3ea88b090e71a04194884b0de244bc14f833b1145212e37880011d72222240cc33f27350a0e15b828290034eec201478d807200f410d833524211b2e1a286ca8de31bc43bcc6690e92468a39ec4231ce51bc639e86690d02000444285f90de23c9c80a473d8e8200e401e873d06521f5a39ec7790f1a17e439e86f10ba61a0483247798cde19c43bc478d8e7a1bc4000886f0ce2176c2e98039007a1f5414b8fe510e6091414f820f28391cf62ed86f10ba6000401c803d0e7a0d14437832d23420a5c3f882451ec63b1c1078819100221f239ec001007200f439e87d510e51cf65be887f0bb61a9401c803d0bf2225c14b8fe5048a083c7aa83d511551bc63a086f10e7a2df443f85cf10960d1444b878c9097000442548978072))) (q (q (ReplayFast.packedGroup 6 0x30fe6b68c351b1d001602480049877037c2224c39a2d648b41e4847c920f03bc4834c3783023f3a61ac4d3090630ce3ef910f229930c61df8499185b05042694c2b806e414a614c48911c9309e32e865105e5309638a927a98470d4c11982d8984301140689026983f16fc2d686ab09ce118c85046fd875e0d8c37e4c1d8b5616ec20146ff881a4c1c8c981d6813f032c37086ed0dfe1be496e8419013d306e46f88c0859719fc16586649833382c0f48e1898270ae415e8df2981f06847d680ae8e271c4c1694c0b9eba089e1548226981335c46c8818719d5268e4d18191030a063c67149a39346060c0c08ce4800f095c0034c0582ce059465b4b51980a2d440c08ce6980b365c5a88cf897ff04b488c4bfd9ce6335c1f08e6297f7343c2068e2297eb07c40fa8df0915322a46654bef86f600b25f6c41f0bde0f5c2078f8523452fae0ab8f631d8e42647434b85970a53121f1c5cd0f5a1dfc1f190210c1d2f961ec8ee497bf0524071858a97b7085c5ecc5250bc217125ebc0f3221923fe02588fe97ab04ac07482b902152f4e327866308ed2f4606a9383073523064609374838f0fcc06f83c302864c14935807f004a071c9184bcd81be0f0c9734bc7870e0f7c020443f81ca18941e5843e8a7706cc782804f078e14ec11483d925992f168cb91f897871a8c8544b5183062d425e0d08f1d3a42125dfc1651ad50c561ea8314977b055450d4bb9a376287a5dbc0d700fd2ed6575893f28462852575cbb512fe054c5754bb582a2055c4dd4bb399a637140b58d66975f035406b835c975301345d3c04f05dd2e8e027820100fd2a866b581651bd5203e09a880e862b0554195937f06292a4e550841b15252e862118419134d2e7e0b78cd89323272c4c8841b134100e601c8ad5083e2b3a5cdcda31b7a18346e64b99871a52ba5cbc5b10b5254a2220c15508811c660aa871882c74b449698162972347ec2784b8b89aa0f5426b897702a628325c4ca73069227e25c3c43120592e1640486e51d852e0e195887c970337d471782bb1ab12dfe1a3815720b12df61a2887696f318941ae46cda3e61ea43fd86cc96ef0ca49584b71a38a1e9a242c6851e3e1e3c869854b090a1a72594c66b0eda1e3c299869f03760bec16c42798c0a08840f08f7f270a023c13c4afb80f64242570c5cd084651921eec3dd28152ac6167921e8e8f1d1c95e494d806203247bc4311865a0c4237ed2e507c21bf238cd0690c7d1b3635c86b70b2618cc37341078c7e1b3436787a921f1002615082d8800f07a438c8703015e001c0048106925b125c9ba492b8312047218ac15510121d6c1898645062918fe4049102862b253418a863f295924a609c82fc8fab05543ea492583f64eda48ec29b0c59246e1e5844492331a9ca04438181ca2eac1c08442922b12cc1b742958ce20a521f3c5d307cd244606f843e921b0f0c21f490b871a34921f3c031006e0f9a19cc32f0f6d0a5601a8033065a501a0e4c5e104360ce491081c91d4e0a52161c671053e0b0a483c18f0256231c94c8ede8f0b1a2c1c685f507ae11243c2840e800300045e248ff80023e7247ec00120a918c60008630861300041844111800204421bec00106f91596000856491f7000489b42278002089a47bc001271910be000842e91e700047da42a580020a920b0c00102c11d5e0008756851b000414648f180023ac2477c0011f491f3600087cc8537000414d43d980020f62259c001096523ae0008ee291cf000476c402d800200b203fc00100fd237e357815e91b704b459448d78d5a4f6a46acf1d1e8250ca469c24d200e21fa467c6070c06078a466d0d5294d232e33c8e9691933f7c0c9818b1af9231e0958116918b5524460c44f23210e3e0a5838e890f03bc24348bf8d463d5218cc689063109861a18260832b0d0c0ca4735806a1cd245dc5c9274d22de33591ce916b1a9c857400f82ca003a038c41b00e122c609e81ac915f04f495348ad8a5652ea3a7c6710e9d229e2fb935e837b079c0de48a38bea2bea450c6691561212e335884a83af0e9c0eb489f8d224c9244dc0bf2909040e1568102854719fc15148998cfe45b216cc67f05b10b7e33f82de912f0a5c19a9370912b19fc90348938cfe4122448c639207d22362db941a91130a247f848858bde514a440c6a3278121fe1a48d1a90ef19c49b048738d4e4efa437c66b235d2186340936c90971a049b74841806e4b1a41cc5cd276120d610b8f90905f00041e6820b1f4d203e0fa921c90034a7c77c47fd8cfe4a923f3cdeb1caa062c69947d5865e4022188c6e30eaa0a7c8d0859b06211f2630390c48f8700041c2845309660f6405184068f2b112424790bf0f0e1e5207ec2f905e203f49bc47b782a2459a3c6cd8b031a34c22c0c15727ae438485685808f171efc3db913e8f13532c42947779a663c6c6c647639fd240142c4474784aa07a438c42dd8cfe0b723a0c13f253e0ba2339c0011e123da22eec407080a0f0c06c84428b030d1c31e86450fce1b322a1c2a10a8502de2c08f6c81233fd405c80b7088610f404886012671162e00092de8a871a5c877438f9ec2134a058c1810231003e060800e80171c143b980b100160e3a169c363074e0dda0efc2050cca0b4c8a485390b224b142fe81de8a834c14937847889df4ff42774411814e) (ReplayFast.packedGroup 6 0x1f1e76283cd1e5e1f1a659cd7f0312387a5afcb5f0072140c28592af1d8a33446594bc791922f1a659c4b7119232ca668d0d5017532ce9e78cb296bf2d7c0a684d3078a3c642738b011ee12d7e01c8ec5255e2d7c69043218cca11641904cbd8bc2337265acec529423482657c17119950abe157802c995339340b98d6c972b33440b88d64880337a466b8e73196a35a201cd3fd0802140c284850b007232a48998b9499534dd43048ec516e6268c7629013178f298473f4b73879a163c103930e880300e49fe850b0a12140c20091331d8a12dc0558ac508d20e145b989a319ce32ba200c03927fa1424281850b0802418c1e2860906f60e1465e93411952274466d8ded1ada2f1c6e64d5d82ca05cc6d74cf78bce08bc2e24a8b994e2e6c545816519ed2e56235840097272e4c5ca4c45819a3112648c5e71922118c2014d4982d605b46664ac5a7222b1436b4d119d8a348267fc5e7048d33960b88cc099ab336c6b68ded008237325f7d48911192ede09481351b011ffe6c78d7f0c1a361a362c60d1cad0c862d4944c851716dc2d480e301b60a2a003c0c3000d0a2e5f790a0807300e4281846505161ffa01cc28b0d8a00e428584d1099e0c841ad8d251a220d645db89a295f7266420d89a8864300e4285828b18c500e6145860915f60c847298e491b9239cc18780388f1b1e346e44c639bd239240b48dc88e7b24dc39e893e9883329c5cd8181151e318c3068d8e8fff139c3ff8e968a7f05a40b28d5c85173524267850b18824dd422e846708da33fc0a38609096e08dc6728f2f0a7e335414589a299ab32cc5308de719aa371a6accd1d1b3635f40c78dda9a9331040a384d320c22d7c9ba8cff069a348266ac16719a933fe3048afb19fe142c2818d05079a1f1a69fc46d059934ae6658cdb0c1a334267fcc410c122bec5af8cff08da1ab434882cc9a4343546394d1d9a3a36d40c48d769a3b061482d4d1580d2531a620c33f1881342e68a8d549883310428184e69883342c30484b701560d4468e84cf1a4219dc8288f1316e631042d4905f1a5608dc65489a3196534ae7c080250dae1954a284d219a3a133c2688d0b1a4a0a2c6904d25809a23ba690cd0b06a208dc4d18ca91a2134763048d0b06a22bec11b8ca919f9346e285915e95f70f242848afb09a51f1e76287c706b934566b6860d1ac934360c18d1e9a17342c2858509099e3432688c93d126e24ec80789469a1b1824762835d0f8e3412659c939196624f449d87851285342e3048277088a3b148b98d04976f08245db41878252335c0c38d309a0f07d43984d059ce638a43068e7e85172edc1458f149a07526471644458792111267fc6090a4e1494928952a99fb0efc7394cf99d8a31ca67bcd550c1a35b2631cc631b4533d66f28d6502ca36f2654cca91bd1339e6b48de902ca3722545cb9b194e05946b2406f877e31ec545803902a20d0c6da406d80de01b46738e1c998b35540b28da2994f3b5c6e94c1d994e119422c8463183a1992653c0ab194d001e09580068b8716c42e143db87b6026265ed063070a417a659c939083624da376c6ed197a32cc0b38d3e997b05940b88cbc8ddb364c662816b0dd933ce2d585bb07fd2fbe2319162922b0f645f7891499cf09747034cc382da365265fc2a51dd531ee62d8c7b083628ca65ac171077d233e0d988ce995332fc6a0816719692dce0a08cc296bf01f48b8450196be2d642e585010d712dbe7ec8b752a162dbc0b28b72992b32a453042cd992a0b32672c6ad0a4e1a3476a8c9585923252671c96d139a0cb44bf406f80de01b2670c6710fe5337601181ca99a731a41774cc98b5616f41234cc38d5a048c348919699634cac0534caf9286250449d88b7127132ae2d790a4932316a49fa455da0c215721dfc60913222e8420f898a87430efc1d04ca9833e2d62653c45b080132961e28386991305946444c95828e40c22aec6ad27424f34773855c9923179c2024673855619ca647c5c90cd6469c8f24b4b847a4c2a5a2c5af2775245648a802c96732d7c2b9856d0b9619a45a28b4b23fe2ce2646d2f125dd32266238f0122fd2d7e2b6857316bd2eb60978bac990f19c4a524c85804641aa63ec3cd1eed31e60198037006232c2629c2e10cca16f46294c5798ae31e263dcc5b144d315e0668c5698f3315c06880c9198929862b9856d14c1314e13a8f569347268c6294b018c9e2c0263bca3b141e0cb44fe4c738d22096a636d45b1e05061e04081871dfa48dc396409d80860272376cd4908ce378204ec08100621bb437c809c98d703a48c34c69809e07f403f4c639ba606046bf48c99192347c6ed81871b0931360678c4c8df71c4437d92f298b3033c7124bb780962eda604c04f00fd268e4d18c09031606246704c5798ae031c0678cc898af330c0658dd08c2f185c67980bf1985315662a8c5918ad316e211841f1441316606580c51949315e66280bf19ed315606380cf018232a2629cd9b19f606346be4c4d818234aa5acc56d16b10436097810d0341185e06380c1194d18561e684d28b27185c2c986149897172c334952695273f84337911e951f36f46f281811b0d2a2e3048a8b15262a3a624c3f32355311e09781a08e8f04a43a34c45818603246524c4381d2046a620d06307360db423f48db808a236a3a3c1890e8d)) (q (ReplayFast.packedGroup 6 0x94c6e540418c1201046728088834314046f640898082182421d8095089e119402090131a360224455849509361a4c3bb8bc68113025402084170c120f248b5846708ca139468d84c90652068424d849718620224055c4970fcd022680983df0c1212dc1278deb0ac2177467085b5015602220d0c60900820f2404a841722d6119c1ef901309ca118c68d845d065212dc24181a10642124c278905f049f14dc66a41a1849e12440d04537983e2742127c24f1af912462ee824f1971010604a804108ff0cfc27342e985d20d72020cc95012a01046618495092230ec653846508ce22ac23f4041812a34ac6618493092a12443ff83df08ca131c264901308c6119c45584091a162e6c2b0804102d6329c4e88c352a820354475437b8fbe002c38d437580921ba4030873b0ece0dd21b7c36f03ee03340248c790dc21ba43b7873b06ea3992129c2531f521cb4a70437586c60dd41c9424f849e01146638d4f1bda374c6ee81270fbe07dc0649024834314dc1bd812903421cac39687151f524b2408c447f9516342c23f80cd18b111fe3ff8483188233121bdcd7706f611fa29bccbb07fe330223fceff04a50ffe09482cd81de10a408c40b181de02c204acc970129061e2498c7e812b18240c382cd089e30ec1ff88df2a82427c1ca90eb0d2619ec69f8b4508fe453c8a3853702b6025412243ff8c12061c1669541072a1a4c69a8609030e0b3484f90eb2a86113c61d8cb719e50b3673e84950922061c30483ff0c12061c1e682cd22d2125469a8ce70b510b361668e7c888b113c1ff835d0d2651f2166c1870c12124424a82cd07ff22ac1ae867b22a50b362228495059a12440c3832916a216a4235846d07fe19745fe88d7188916a62498497092218242d48cb71ac613c22d4c88d0e790b368018677059a16a2222ce7d0c12061c6c08491092e12542228d35993234fa222ccb7088930ee06d9540830f061c2638d050c1245a25e3ca611d01061e0c384c9178e306c8008d0498372d4460d93ce978f061c24b84c9178e40046614bc7830e125c6618d1b0c12061c24b8d910652455c3f38bc6830f34140c384c9200123ae6c78d35031a37320c3cd050992131c0c38d9502be0ccc1ae8ee1279e11148098c3b0fce036482388eb271136560c38d9508d6398c73f8de91b1638a466b8dc9076607dc0084d958992131c6738b5f088a404c61d41878c1212546688d9511be34fc9e781869b2b18246688b51030d364e07c910c9b23400c21d4c43a29a1c2e3858c3f8e2a310a2d4d0510c12131c22786770d7a11fc2d48387004a00a40158d0521d6161c1008564987725042b98c3e888b0f243048c3b088a4f3c06c81869b03456c8754d7b9ca6362c0c98d309883310464ac4971985307e64a850081fb198c07e465d8c9e1972353c511183d115e35384569527173c549492b825224aa058c129016135e62e5946689430c14250454f8d16153a6b8c1272315310e0938c429ab7050ca9d48cf83f6233a6a5c21727e13506019908c912b1a0c44a42838bea0a0a39fc6710e7d014e33680529a770134a784d298bd653322b2c6930ac9338649c8947127e33844994313868e0c4a362c6c51ca122ae5a2815e862722ac1894cfd96a233f268dc60919a133de2da8560830f11740c342cd8d5654bc1664cf39ce60a941df4cef84ea158412d4ce58792336e0718442830f061c6f44cd181b253a25a2c6af2179101e2f38b45080d33163ef87150e56311a37dc0cb0df51946329865119ed330e73a915d1c55197632e8661059932de33d919a99533cac798802e98d704bc0844c45933617b44cc94d51335301606780c11a512fbe5f78c051a9605a46a04c0597de05cc6614bef9ab637540b28da8978f251ca6b894887ff33cc16685ad0b7e0ffa309d19f0c25165e77a82f28373008c0dc859696e733bc12b8d9c96bf37ac6e581811b192d466f48cd702ce372259cc3cd2702161a486c3f312192be61e68f2e958b33146e9454583861512561caf906562b0a446cdc91b1606046f440398072455a035c06b1bb1185e7eb85dd980a33946a3455d8b9617344cc445d988a185a22cc17502e632da1edc50f0875061e0c38d8a86f704bc0948d3a86df0ecc1d68e5a86432d446e542a59b9235a40b58cd6815702ac33185b70b7216a4190846308060dbca7488ff05490c862db85b90b52101c44685dd06f60a9603183db054902ae03a915b17dd02262d9845b064100e6aa886910072022422e80ab0546057a1fed4a31bb102ae044920f007102265af91330112140c27640898c1200e40448b5f01560ff45b9868d221a0f343568029229e19ec1cd8d6287fb022401c8b5f0c1244f47628394811300e45af8089158a140c937827719b64bb422c8465227a0f7c1f783fd20062f1c11b822b0072516c66d92af0aba0e846688b391b1e39bc6b68ca91cce04a46354cd19a9e37b46be8de51bbe37745ac8579024e109c4204bc7aa560d6c356915119ee1b4c3324ac5958a00e47c3850909a2133c4778d04958b2d7c3048ac5079245a2562ccd1202600e49578ec5158a0f1468d8bc699a300e413b913d16bf00e46688b5e9acf43540f14b5f96be18246b38ec516e5359e27680391e8a4b6c2818cdb255e359c9e68bc69acf404c5af4d63879a4d025afcb5f02be00e266dc50b071d) (ReplayFast.packedGroup 6 0x182e1c6860a880b10c42ec8404989715cc64745a386561a142d14bfd9bb233340b38dae910b335c72481771ad11d0e334869c8b4319a4342829f0b4242aa305cf1d0b4f097485f456f9d4a51540e187c2883b0cbc1c5d4c5042b3c8487a421380fe0a6c05b41d18a461a8c2e586690ada1a0ca528c4b0ff21fdc3e287ad0f1e4ed42a5860f27661a740f4838b0842102c09c86eb0b4e1d0c108821303a102be1c685f50d16148c22483d717fa1e9c3d287870f8a1e4c20a840f110a1fbc245848f0c1610742b79355116a115c3818215015d313e3d487fb21e931162b3945a8b431fc47b187f70d4616822d1c44902aa168c5fe4b7b88923d1c7db47c38bce1f0a15ac78f0cda17242b982b516f5168622485a0988323bc1ae4aab86620cbc555453d8cf614f261dc1550ea6166426c4c25889230947db48cf919e0b723a9c6b50fe23d8c0aa84d909ae169432287529697179c5a58402986319c48ff49c7a0f2271a612c7a927cd307e3388b68980f11448494c05a7160be20dac5cd03690a0e1c6828286330a7c18c45a3853e19b435485a297fb05549cb4bdb8d2a0784a01457f8bfa1a542bf9349077a4c5a5e3c56d18952f0e3388bc2977f412c4024bb7976e05a40b68d4c976f35140b98d988a7f36b429f8dd6975f2eec6014ba18c020a249bd4b959abe37640b28dae97273a7443b4aa19542372a3f3c7e71c912dbe2338e488da31a0436846c58d8a387a483ce531b1638e471489071b912d66010833b02252ce605f9118964707ac0fa8e0895f30a5ca0f4ae794a6284c1968a00959b0f049548ba2958708141774ab580f601cc22141a198b60682557c6ab1956264494190c3012516165ed82172455160e2c2858300fd06960d28dea8c473fd4311861d26652a9e1e38ba2826704b40998d3894eb32848c4491b8b962c8a312c0e50c4a246a50ccd9b19f606446ed492b84362862449c8050f1e201c3de85731126198ca23490f8ae6224a47fcce31586338c1978331155d23de2b385fe8a8b17842a241c185fe070400448eb80ea072a1aac23306a922ae73c8d8b091239aa243c0cf090d22a63998ea086f712241bd488d8caa11da43bc3451ef912461df84908fff39246f4817519ad1f9e6f481731ad11f7e32493228f8f0cac5734381870210ea39ed51d156a0cbc566472d956625c44ef832d13091cae06f913c8e2b01dca3d426783c20bba0c3c267030d1bb633f914a8d7b309439546a7a5160d1c1a486c28cbb54744ba4307860e0c1403f462b8c56197450e46738cd243c232ec349150d18ae1a393ae8bff1a04791869e8bbb19ac34f45d792be29d454345a98ba64c6a10cc07b28dd00b610c802c8aef25042b589428ac316bc2db862c8a6f35ac66c81711bd505ae6e58cd902d635aa280c0a31229126e7628d2129da0bba248cba1132d0dbe2eb86bc84cf0dbc1a3826688ff16cc2d5954d0c4d024606c809088bb17fc9bd44459b1234bc6e24401879a0f2431543db868621da1d9c1d905dd0dd600e801b009601340ae8b6f1726205a1b7ca1b068a27ca146d0d5153509b67a48f4b0d6d099e1a48a84834328a420c8a38830f2c145378343154d01bea89890e8083010403782310c120ca41a6835126ca15dc0c381a1192d061e00180370a4a149c3048483185e317460a9365191607cc09a80b316b2108c1ba8187193d0686304852715f212dc20b83c922d645bc23390030a4a149c1749143034101be19f806e821b3fcc133409584da3c52037c04106a20d340378095046e04345d7804b098e132414680b5011e139c67e410d8082025411b835100de043424a84f10d5a34fc2738400821b31543f38c7b1bca39cc25b84671aca2e5408682b319c102562638041012a012c78a84c90519092622e8fd6834b061472a4095898e01040378095092a069436b823729150696278809580820d441a6806f012a47b424188c91bd639d472a8d8d1a6630145db892b0e2a1cac0d2841f146228ec51e91250283172c7a9409580820504692406f899201041e4806f069a0394669406f8082050402683c911dd017632782f0808301049418095008201bca9583c908ce18248b58249000614942938329096e0dbc6518b8d00ba0ecc2808be1230a2f221b7c6092a560f248b584630906125c603843b07be33946278ca3182a2f2463f812f06dd0ba629285270c1227449b2406f8c12025402084630c9616ac2938b3880830254227806f008218241a79541213e0e548758693067e139c23295410d4e19940318c3b02964004231828b0b86177c33942559c22095412c8d08849f420435c410391523552044c0890206063c0c88ce8820733c40c98d768113347c6c2818d1b6901be3048041088a025423f8609008201bc1ae915304763a92037c089012a0104233860905d20d748a9947d0d26040ca6e83db0906093c5478b5f09263a0c037424f98f61bb412743db88c610248bb8ea5277a100c0e183d8811302243048041012a11fc6c084630992119423385df1d4a124459c86930f8e040c9a981c3250223dc95640898c12010404a83db0c12132423383df09220222174c09508ca125c2278ca105d1124623284631b020fd490988fe88bb2efc6e543ff86c60e9c1c94253995e3552127cc571b0e37941ff8dbc81570f846604089892e02ac6f58d6b19b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54349338ab1164b3ce40af49a5982a05d45c640b3801a18b437a922f24ce5432006c62d0dea488c5f3800d0002487c04382b30fea08cc69d82e5182a324c6178c3d016604dc39a47f5a43e0bfc02c400da45e18b437a92230b6616ac006862724a614ae60a8c6502d22fda006c62d0dea19645e782b30a4a14ac1198b61001a16f45f385270b0e1fd45d846598b7a16ac934805883ab16cc2d581d48c5b2f9c27b851d0c5a1bd432c8231069a269460993a518aa48bc09d90fd090612945928003006e324c6178c5f18b9304e31686f50cb20d349178ab18b7616f4000809901ae53cc05c46598b7a16ac02c9267048918b637a84df0cb101662d985250b56149c31680588cb3194c2d9865f0cb214942d58527046e034c3168587247a0b3c0a28ab1036e314a606c1f5125101be00183710a4a149ca88806e980354444e94b9d8072265a592cb9d253a2c925e7d2670b7a16ac92380dd04852ec6617873518792d865b08bb0934b2f3c4d28c0c973b01240218b9c97cf000c1d783b119052f8e10382d8979f04e409b8c00977728bc51f8f4f14452ec6606812d179d2ebe5d78bbb17c605b45d84b7597ce304c5ba816f17c5300e00a8c7b21050b1633f8c031fd60b148be40099dee0024177869527a5331e0af87331d59241617f8008920324042b58904880316cc2d58400997b16cc2d58cbd0c51331603480672259330660a8bc902e208dc5c64cbd9d7618b216ec2a11dee0b741774caf97ea0bf217cc71b007506860d082f88c4319a4657461b8c36188216ec695276e0b72200c497080131ee19d8014983312cc23d4c0589ce179c6624c039dde3faa591cb231831286650c818b030a33c25fec47320612fbe4c8824119563c940e54401880230b25cad25f16ea300c0bb8bb09713301417940159e7200522e2c0e31db50da6177921b03c5022e2e2808b06d12ace5ca8cc71a42353a0b2cddb1ac205946da453f8e7a14fc2eb4a6187ee10ea478c3f7244d22fe317917b0c591b4e8db8ef88ca30cc419789f88a7f0d1431583311711126e316862f0bfa163221ac70d17a90fee24b825a85f331ec52d41b780ea01e4920401582be06dc21a8353069a101c0db8435069a0d4c10484f105f23b1406e8287046608e414b926123c2057c5f784e71d4a0fec1fb85870936268c00a84ef092e12941e7449b8b0e14fc5308ab285f3487c81c802701ea0be221ac435036e0384458909f1a2213c221ac43502be185c1ac8237036d10d60db921f050e0a4467c84f0836f057c32881b7086a34d432884ef0d2e13c44c886d6886b06dc81c80f5004e487c27882f9860a13bc34b88cd05f1101e6608bfc85eb1a5c17a41b78ca2057c45f81b709ce0a94203807300ea194445f81b709ce13c40af921f0226009c21a80d51d8a1e346b38ce4886b057c5a844078ca222fc0db84e702be126c15241b789e219444788075086a101c07186d31d8a0e5480981b6886b10d422e48f189e2101c46bd09f1ac51b4e8b186d2836f06dc369c6d70d1e13b20dbc5e70b721b4c204824527f611bc22f81b71a99101e328840702be185a23ac4b31a35101e2788651093601d403988f10226009c22980f509da235c23984750cf6101a24dd21f09e21c2424d48bf867e005c84f835e8ca33ae465e815f1aae35dc1a78d5d1aae35dc1a7823b197a057c0528ce709e2351c1a7832907f60fdc1f78ea50ca2181c27886d327f617a40af8cbd1d8a161c5459261060a22fc4d18497094a0f3c00a48bf9436294453689f31472298c10883d7117d194632886d69aef13c41ae909f01b6358e4588d109abb139c6734d5786ae0d6c6a8c0db282d32f690f84f1197a40e4762802701ea43549c5869105f13536347954f11ad351e99a84ec997b356c1ae4093a26a09042c280b5197a024a2d0ca450b4229b26a2cd4518e503ee091802701f6474a6a2c0790b2d16865038a1b0b422942203c1cb080d314e2398ef518a60be2350c68123921a8269cd2830bca4cfc0454ab395662e52002c1ed000934d61a78616984307dc61040179d92005a697d20509cd3306660942f1b3533060b48175198134ae97c862e9a4b4d1422c4707a6ca53e43834cc79aba05b46cd445980d6116466381771a9d34860b48d469a370e1433d847c99fb2ad40894c179ad237240b68e4897972f2c5fc8165182d2e3e5c78c1699e7095470f8e0904ba343a2d8c5b11fa533966c58e131c7238a40038d30971f2fe40b38b8e99ab0eac1d88e5a845703741154771889e3352115c22b27250fb62ad950486d30fb41b4439386c60e9c3b883929577338c84b425b8d2e096a555c04304b240ba3e3caab0f8e2aea2e2c22f047e1712671c6490c9a12ba490c129124130861db8c20959b2b342ad839481b3036476d4c1397ce300a5dbcc131aa20adc6ab41b9836606e229fcbb70a7d338622794392791335690f8467095d334e1da855e95772aac55d4cc588e2100a115c22b2311330e0a19030997710ec73a4cb98c061a340da4caf8ada468c7998d7891a33e2c46887e50b3251d2653c56707124f342194c958cd23fb2647c14f1a6d322e2b38d7898f3107c2094c578742315a62dc6810cda171a1b7c67706dd175e2eb8331065e29ca62cce151c7634cc0038d8c94eb179c53a824686db0db41d1439f80560e7a62bcf990745) (ReplayFast.packedGroup 6 0x1eb43bc89c50a3a13a44cf89ad286e01c49d59493137d0f3e1e7893706ea1474274900f12750f3e1e7851d09d219a48d187f11ec60e8c4c5948113190e8e33491a30fe23d8c3fc878707aa403c26c83a313390f3e33491a30fe23a141e787bf13350f3e1e7815701663ce44c443e58cd2468c3fc87f10f0e3d8c74287bf13360f5426c89ab074717bc20d8de50306104a16fc68305bd0d560a98d3709b20f5458841678f7e200c7a38d3709b20f5458740ab8272334a001c4f70a3a02ac0b388f5163e294c47c85cd0006120c2748b5716661efc20d88071bca39c472f87ad033606741d8855f0af24eaa001c16714a62c7c5a083a316ae17b479c815f15e6000c560943f05fe22641aa840687472ccc20d83d306e61bca0b3c51d09ee059c27483a314e228ac0ea87bf0b9a0f546f28e71100e200c09b877f1e8e0f9437b84d88747054c293815f17f20e8c0b2416782ce0ba45158a47147607541ea948106e61e9c65c8a6a82cf059c174cf390801059e53885ed05d102ae000851d0b9602ac0b384e90a56149c0af85250ce628646ac80d3171e23040b2452582be149457a91bb1b7914ae3bc8a548a4f1abc1d18feb0c9e3dc2292cb2108362cd21d1c001118214920b3c5cb1e72057c1d18a25146219a41e9841b234637946de87f902ce4952200c15f074705949ba85248723181c14380a9218902ae2e580ab1e9a02cc0a08153144102ae28e80ab09d20e42055c5cb015610041d1815f156633d419491b50fe23d8c293863708921d4c568841b15bd149ea098b8a8747172c1d1852b02a646a43f88f63247234dc5844401880228b48078a488803054c33491a30fe23d8c91c8401163502ae2e593750722149c0af80ab1ab214ae5118a210a5319a48ff40ab8b96147427b80ab0a5237947388e5f1b0e36f40b383b11d960b6a294c41b201e4cc2055c15313462a3c6db80d30155149e9ba85cb06660e8c2928a2313f630c451045259192356425ac0f322150e8e1ea83a323de1362199d1210666331c91043919e7212bc1c8832f079e2b72257c153177111fe0a9923888030f5480684d902a629221e7c3d509b20e8e3d487fb23510e462e591b50fe23d8c26c84d707aa18dc3a98adc86ff270c4cc9491136d0dd649e8937128e02cc4a4410d93c6266c4e28975131219748dd8c1e81af000406b810c85d3294c523949114550b7e2f58f3a85b30cec86e42319516082655982370c2d059630b816501a628620eaca3b083628aa006c4df00190706066874681fb195407e4163867607020b0c335125502ce79689831edd027e021809e80df030460740598756236a006c5df11f9000e1a38bc08003325c00080650006018c32f865300de1444034915f254e12d2001d28300020034001805880df0004a998cc500a2013c026852719262f84a898c2918fd01666628051009a194c32f85250a4e12d468a8bdd11c623942b58c9a8007000c000801b00b249bc037400380021494293883d106220cc001866920f21a0c2b584b723e101be006800100ca018c03380690b7a198463d8b75063e058a001d533198a014402685250a4e20b44188003106501660068001198a075463d805908ce0b7c1ad4059998a014402685250a4e54cc91a88e11202209a006c001198a0144027804d0ca6197c293800d096a01642878bdd06fd0166000800d0a3a119c26f926b06e900360008cc500a2013c03485030a0a11fc006952b00b201bc6518c650466269491d40598a0a0004662850300d211fc006952b00a2013c118806e801b54cc6628051009a149429388e91226247c001c56b104d000664f800d0002038445783908003058402c83a300020164006816124ce000c1b8852505d20a5c6004001801a000405985bd0cc2005410482d9046614d45ba420982c2499c059950d244614aa0b0c209001a02cc33083cf02c23bac89a4161801a082437a80e502c10f3e000865f0c960a5c61c420980020034059820905bf198400a8b9504660b7a059c00d06a2003402c80b3069a0e8e233923c82c30f240b040b3801a000402c8b91016508260ea80598a4e149400682970b0d003602c800d0b7a16ac934835680b3000463d80590a4a149c2c38cbd2a01003600686f50412052c66480db254d08261ad800d801a000463d80598b6616ac3149252801b1bd41e6912d0402000429385250b0e10049629130800300042828c9e8003000423380590b66000428885ab001a543c3138209172a494a104d50f0a2216cc2d5862701673304929400d80b216cc00085110b5645e4a67800c80b3000423380010b5601642d98661074608cca8782df0c4e1c1c00085b30b5601641d1950f0c4e140c28882090ca6149c059949f050e3a6a059cbaf01650e8e00080590a2216ac1af85bd24c501660008467066a057c02c40b3a476326a02cc0010a06144427b84df01a62f246088bf1001e2e92006c5250a4e161c92940018b7a00341d180b30dea0004750815e8003487c00086530b7616f4330809905fe1fd494e82f0801b003433080b30746016490f8c230cb10166059800d0b66198402c937d18460d4c119870680b316f42d5926300b10e8e00685070cbe194c25780b30dea050c00183710b661494293852926fa161c32c88ef07460f3a059c00d069e0d4402c400d816618b400686f51992)) (q (ReplayFast.packedGroup 6 0x2ae26f8f3903aa000c28280ab06aa066c21c84370d2e0c1c7b2811f188102ae055835582be25244c481571b9502ae0558f4f06a9189e3c3907283ab3ce40ea80030a0a057c6e5861f82a6055450e40018002187a30dc0010c35188e0008bfc8ba30004369422b800208aa2dec001198516ee0008a748b6700045a545ab8002188a165c001059516a600086ec8b47000469f45a180022d122bcc001183515760008be48a8700045e2453b800214ea29ac0011181025e00080968a4f0004400452580021d0228ec0010a851046000841089ab00044624229800208a2048c0010121077e00081de88bf0004436445b80023daa216c00126d10a8e00082a2885700048a744258002482a1fcc001232d0f960008ef8878f00048b043a38002206216bc00105ad0dd6000845a86bb000475a433380020fe218ac0011df50b660008ee48557000476e428d80023bba13cc0010cc9075626f81d48463172ca2b420982a634da0eac0030a0a3ce40ea81b1033a055413c8a0c83ab000c2828f39095e06760af8dca82fb0aa4183869706ba0bc4179811f18d1000e26f8002821b159c7b9408b871a50a2007c5cb0cd20cbc3a94003821a000c238846f02fa000c086808b05560dc428e800f1332270c4db8987128e4e644d492390f4e1dfc41c91fb13bd003e0af847106e247ec0b2800f132e06744e0400f89ee082411885ef051a106c0ea8d651bca003c6de42ab800611bc22f810d00023aba146c529131d08c64d6898d074624ea104c939133e0e8c4c541d587a620e420d877b0f02104a0b2c5cb0ba6265a086c08b000611c40b2810c8337082411881d50336055c4bb410d821a0aac14689c3130e26a416c8946851b2e849be82970d4e17a4367835b10060ca414642ab84620aac4e1898713520b663408400855708c40ea819b07ca265a086c2d902190596001808b02c908c61ba8944833702cc0cd4165800211bc22f8eb502ca08c44cc89c3136e11247f187a910121efc21589de846305942158681055608c44018f6e8557270487389de84631b8c85380aa8413059c3bc89c10336265a0b3c9df02ce270a0eac779138105964dc89e31336403c4e2408b800611bc238808b02ca05f6274906f19c10596001808b02fa13540af847123f63b140b28a5314d629b40ea8a4714760f5c1b9417d8116000c26a800102be11bc22f84710d5a47ec34890d51032199436b82ab02ca16840be8617041208c40698ac5078e155412a417d82fa279a045c42500062c9426a808b08e22e849be82970bd20d6c16c83290a4a0ccc5298a2b141228743158314811711c467a861715662f2c194842d000208fc19481d5011608542f4948c8a4b28b45388a550e7a282c2578c1e89ab2c94001847109a907560ea8a6c89ab0cd4559442d945a29c452a8669095e2da2215d37d052e225c2fe8d2a884b3ce4001815f08e205921e7c15327322bca1afcaf7290105f64f6900f13d5000e0be91fb000505f60be800306be0f3c4f189c3128e26a434084011e72261a200d399287a229a1e7cf39079e4df45d085e90d4e1a043398f291326174c401867d12ee0c444b243cf821a19fc9be829706763faca10933e86bf05f41af899913860f544e189b7089213543d4880913c653144d4435f82fa0ce619c866906aa531440186e3202a02ae055898e86ab267c4ce900f13150ce64cd89c5201e26e2162c97b065a25a213ccf4f141d06c634086691d1a4dca0bec279000605f40d882c50bb64df43e585e91e720ccc52989f50da22872199c38b0b522882162ca7114aa28b43348b691e7212ba0bec17d03620b12174cf2120290b162ed937d0f9617a4162868105d20ccc54e90e310061d543db8f3915e50cce0a98d37206a1ea440490e31e722a1a174cb33161e2a5c0a983d52176438a162c68107164c6c37385d3161505f628e817d06524df414b94410b6a17f4317835f058a3ce439e42c580020b44162417d8bb64df43e585b905d205f45ab8aa906aa1eac7ca90f31e722c1a0bec6690d6a3f842e98b2716422a4433d835502a63b3c8798feb0f562b74082872502fa0582174c7f11ec63b1c1aa8a9f0f6e3cdc57a428d8dc643d213cc4f50a39083e3bc89c48157266c872898c80e319a48d187f70f1e1fe43d685cb15ae228469493952766011c0f484250155000e001807116a6277c59583d5041e2dac28e84e91e722cec5a38b030b462b2c13c867d16c509e653685210ba21c9c86a8aa4841f29b40a9868109b21ea440493ef167501c600180711382265c0cd851d033b13a480789b4833727847a789a680e3000c3348071163a174c0cd8b5514a23ce4578832f0d6a1fc476383390519066e2e98669202a1fc47428a510d02438c54d86731f060d1c5a7827915e101c6001866900e2066c514819d0a3a13a48158a44833b0cc41978a070666286a0cdc51d09d20ba2038c00300e228a45378f4f147101c600181530cd213dc79c815f1b6e366c6e18dbd033606741d8807109861e7c3ba842b085a4f6469b4071a1ca403c5964003800601c44a389c3041e26641ea851d09d226a457d89b706e652044ed87a70d1a1e1c76690a312bd083e4e189e3128e1efc40385ed0aba26641ea88031e8e13543208919041e13640ab8f51130d0e8e27483a280e315741e7898f0cd2468c3fc87870f8a) (ReplayFast.packedGroup 6 0xf2c9618d6e82eb05a425b8073019e24fc27c84b91c4a38a449d83e5047623c47f583cb0cf6340c4a041699c56033c0b48ccb02ea0e7a0b4ce2b019e140c6d18169073d161624184ec8a07033c5eb8d5502e60e7a216c42925550fae35e8c46859b120c166439f98f6386a06cc3c107da156c1cf4087810e0fac06c842d26790f960678bcc8207033c0818e2501c622c2081c0cf11621b0c70f8b251b4604f403b80d501b60f946878103032224e21f2cbfb1c564c5425294be85c709044c88cab0b09094e1e58ba2819f38a406785031c4d033e0678d7f009a12dc171819a819f38a40678e250a0a38aa067c0cf1c4e0ed41298d0f07ca374c0398e2909ee066c0288e23091246547de40cf819e119c71442538096094c067437ba5ca11c4710425387ca38a4233819a819f0f946e980cf025201cc27b8d5506f6094c0d1c6bd03450dee1bd8e271c52140e2818e2a86f735541f28dd3019e01cc71484b7076a44cc0cd8d0f00a2388c5fd837a8cfb0ed47de467385a231b21b5c02506d632c21f2ce2905c7141c715412383320d6a039c0731965047e1598bee80e738ac33e8e270d4e368c03984f91c4a4d4409140738cfa389c0398483094a388c3618d550066077c1d58049025e047c2af41df818e03043398cca823f01cc24f86a71b461afc62881df1c322c8c0fc8bf51c5a1ff408f83e483bf01cc253849f094a314417282e31c3e38240c581e703da343c6f88e2d03be01dc80d46c398a214d2360c0eb0f35048e687818b1c3d01ce35f812300e6387c0c2818b1b46406c68746bf81f2368c353c1851c3d19f670f818508bf368c9578e2a825f314409b8135025204bc7138e191afe117c6aa4673a266343a31fcbd50476386a31ec0e905ee0aec9a145a5841a239a2cec1550e3218fc31e86450f524d742d2859d0eb919960d581a900fd197e219815502ae250a2cac18b04b201ba0d3c193034e4afa2b1c4b916b90a6e26884cf053508e60cd8518845708e411540038a0e140c00142278cfe089c8384481809a3fba1a0c68b0b290c2e28e801484cf18140f08563222e099c10683c10f9a052447380d504dd08862f58bc6832f197c0cb822106163d7458c4197931a0c2c58c848109c22b440cb8b1b0902288c1a3830b16320d0455b908f1f2a202c44e91cb162d0d0618583411631197e546865f156e0c2c58c84810cca1b045684665832e2c6c3408b831319197e1858b19067a12020cbc98d06162c6478c8ad11626288c45c944321aa2adc5468b090656065a185c65f16360c2c44f869121ee500c15082ff26ea233a185c665162e2c242f785cb1e722b4455b832d0cbe2c6c51188bd117207449f18b1506162a32332c6650cbe1a4458d46658cbe3f3458d465f931a197c79c8ad08cbf288c19787a3162512064c68eb914462c4c27381530902057c2768dc489033ae42738e7d131a41dc00a444da1ba14d444f429da886098e00a915684c30d1c196829d06221fc44018e9e832f0f5c2fd80ad21e608441a1815704c206543ac875b090203343a287870e52113413194292146065c0f483a91241191e1a183491311169e479891c8b2b0e3429186a908920f5c3ed92cb0c8e1e0c2d38594890f1ea43728797247213f427d84871ee9196629589610cca257c19f89550cb2255c33b85e30d7e197c4a7895d291a0f54211880707c61eb44ac8573237d19964aa852b12c21b0c5bf89308cbf14ac4b085f712a10e7625b839c8a5747ec4ae89550cb2255c79c86c3237a2544498815f0a56107c7fb895f200610ec6de465992aa197c4ae91fb1e72057c32c86c30a5613d46e5465f8d8619648e8865f06520cb44a590dd02c64dd4316465f8cb2254c49886c30cbe0d1c4b08ec512a2256c330c56d1145197e8e8865912a624c436191bd0cbe1fc4a52465f88922faa32cc6c312aa14ac79c815f0cb225842748dca8cb31b0c4aa89310f461b0c4aa852b1e72057c8e8832d12962fe428e46538b9647fa325cccf02de36d2316c2ff001118ae12a8e1e8c5327044f089450f462612313c6810d0a26e230bc143027a2aea295c15502ae24c2016c21d0059002e062840d0015133626584cd053512be0cd84c5067110e68dd8989095e2bd219cc33922ae1006281819a8673066c28184df08ce3ce40af8aa106710d561a28672834b45544df419b89c2000a0bec153177902ae6928ab28007000c055850522ad059e9ea87ce8157066c05589c309be059c200819b0156000c2828a5306aa10e421b81a502fa0f3c6e54355963e2ccc1e985f7089e105c5a987bf100e1a5c31341678802066c05580030a0a137c5298b3302ce10e421b830729fe234c54e416794a651a40b38354883b1a2c1414401833602ac5ab437f852e3af20d2c437087205f40af419b800606940cd435596be4dd455041d5883a284a0d2c505086e10e41838b791e21066e26f81a50006066c0ea844f0a0a1a5c2558771077a244430b8459041f0cd40af41d5800614140cd844f0d2e147425588df077a24445c7419b89be066c0d2c0ab041e27020cdc0ab033614ac528419b800651a4282816719422d7c29a81230c2e00848944167a6a243f43bb40ab83aa02ac4f1800309be059c21c84371352066c3408947080205f44c3419b935217dc1bf416789be075405589e3000614144a381a502cd))) (q (q (ReplayFast.packedGroup 6 0x368227cc92f0d022e0c1a6401fa19e006c00f806721da527419f82970cf23a2c937801689df17b4309445f80a2013473d94b91cd9116e340935a886b014402688aa88530144025890a87db1cbc5cb845a87d739442068e4e823b012c08e8051009a39ac6c58e731b9237a4206912487cb0aa47d9439f809e012c9fb437b8b9e413a1a6c8170697012c0268f8701110d06025804d13450cde028804f0bfa445a195c2a90d223eca16ed165212e11e4255867b0a290abe07f82af02b50b5634091dd11390a662f783d30836104a146c2110681090600a8dca844f0d2472a41e78a0e10020eec211238107062568ce3089e50ec82e41a7a1aa14aa0bbc1f503f218420bacddb1a1a36d20b9c7a7100e3aca0b8cf3912fd003e0b8893f149605d450a8173001e29720b9c173127e31ec754417582e624fc42e84ef044e00520b9cf39142a24fc0b98a5d065e05c42e5817513de1b2c52f817720de29620bbc17102ea27bc2f8893f02e6297479c8a15065e216c42c81d1146505d60ba833b050e0d6c86e8d5b0e120354997417582e629745018671127e3ce450a832f02e2172c5258bb50d6a1fc47b18ec7215a3f420b9c17110ba19dc0b98a5f0bda05d419b85e31496289ca488c0b148105d60b8817314be17b4355893f142a0cfc525815f176a1104520851d14060cac6d54173853a24fa0b8ca5b02e247ec52f417194b6433479c8a15127e2974197817121ea29720b8c93f1e72285452e832f0ff21ef40b98a0323ae226452b81bb0b9e425436585670ad605c44f741738fe23b1c7428a5d1e72285439b89ef27ca3e0c52c4171a2aa2962090c6971f1a0784741860503ba088c1cc856511f6048488041698d2a163a097c6491119047e3898108823b0474689804d19d2018c00e801b025e029c0b481711a2e05d467d812902e6337c6989039034e047a0bac1711a2e05a408e8d13009e0d4c039826f04aa0bfc79c8871065621d20b8c11d1a260d3c0b88cfa82d3047468981691a2e0d3c0ba8cfa82d301940338063025e006c05385e7003a007c19481690226208466f82bd1a02232c0bb411f8566047468980511a4e013c68482d1023e1cd468041a787ee31320b8c04f1a1204bc08e8d13047634040f3804d19d200749618cdf024e018c11b80730036029c1ef80511a4e033469892ed1082348a097c12f19f632b4032801d02d2044c66f8171104205d468b82bd1a023f9c7648177907a0cb479c882482eb0474689804f1a120134674834d1a3e07040394169823a0bfc689412f995a0474689801d025e337c81c82d1059e0d4c120412f823a344c027834f06a6345c039826f02ee095440d411f874e0eac691846b1a59047602682fb174d040e1da81390dd5033e023903a80e701cc6e981031afe027c0678da3031e387a067c0731ba64c9c0398dd3020635fc04f8d0f0326387a04fc0731ba6040c6bf811d1c4e04b402280cf023e35540a18d5b0e12400466580bd01aa38940188d0f076a027c70d834f1c3204bca4181131b4600a40738b39118e1a6c5fd871b1c5a45d459184b0825f0acc16a8cae813f033c0398dd3023e35546ad8ccb0652027c0b78da3024754e4a41409f819e01cc6e9811f1aaa356c665870901aa343c040811d1c4e050c8008e25076a00c40818d7f025a24fc120809f1c52048c1688e19164607e40d98e2d025e1c047d4837a824701cc6e980cf028640046ad909f1956005c602411f80e6374c067909f023a389c0818d7f0246386c0b48ccb02ee24fc120817505723864a0b8ed1017a03546878081034e38240d9811f13224cbc87b928a82eb12e414c41698246386c0398dd3019e040c6bf8d511c3203a446384350e2d048e0398dd3020635fc074834f1c32231c38e87170ea21c348938df10c7e00cc0398dd3019e0d3c0818ba9023a389c6bf80e91c321a6c71688c70e361c743a891271be2048c7b0909f18a2332c0b48e2502ea0244687417580e6374c0818d7f01d2386470f88c70e361c1408280cf010202fc0d3889b1c1209340d98ab5124a18642ac93ff05ba48620b4c0731ba60d3c0818e191afe03a470f88c70e3a1d448938df10e361c1438b870d0ebe0474713869b1c5a00cc0968045076a032c7bc8b23036604bc68791411b464834126834b061a057a097c0812576226c711824d07d9048e38280731ba6033c7b0909f020635fc08e8e27025a011480081ad1d1e389405e80d519960ed46878f7901024aec44d8b231c4609340d983ec823b01cc6e981031afe033c0a58e29023a386480081ad1c4a035406d8d0f1996119c6aa80e9118e1c6c38292dd02ea38aa08ec0cf00e6374c71484671aaa052c0818d7f1ec235441a78ccb1c3605dc61a40739c52048c6bf811d00e6389a091c11d1c4e048c22f407388ce35540978ccb018e05a403983ea83bf0a34276412fa26638a40918da3023a389c9a28e251c5604bc0bac0cf26762fea097c07302d224e2091c1df1c52047471384671aaa01cc644411d824605a40978073019e31440ba8ccb018e0e7c49f8535097235fc08e812f00e610a21cfcd55065205a47158073019e24fc25c893b089e30cc6bf84a7073e31ac8bf80ed1b46057c2d0893d0cee135c6278946873f05d466580c702d204bc03992e882eb05d40b484b700e6033c49f84f91c4a38a493788f10042) (ReplayFast.packedGroup 6 0xdbc5448501053a2a1a270c36f0a562a221b7ca790a022a1c2728a7f06de138432c819f13c91386a6288090dca3b0c281436f8a022a1c1b784e089cb138428091cb150d13862808a8709ca138453c8501150e1414403852e8a0b2a143d69051150222ec28244e5950a1394219856d14f214045438a7f298a201c3d68ae12752113c33b853d14ed139653c8a850bda1a4c2b794c5100e29f42808a8714fe1eb49d48a810cea1aac1f18a77089e13942f1838504f201045e9456f950a1a042808a870a5e201c40287bd0f1e13842278677288e15768088a808a7b13942f18a81008240a2282d00314ed14062808a7f0a0a2a142e5866914fa1acc3fc87f10f5a3a143df8a8914f219a45f68621194e35e2280c50129622a22282c50123f62a22280c50514e614bc40186e30a01141653e853d1502173c282453d94fa14bc7968ea714ed14bea628a788a0b3d3453c450389ca29da280d0ab0cb112ce5c984b288bf17948998aae886f07cc5d641fb83f62b0a211d4fd15f10b7e34b85a884ff0bfca0182ef0d2e4dd20e7c687068a442440387ad0f8a172c33386690ada0b7c9da939505aa21840e7827f075624a203ac0130bfa084c03a845e802717f421b801287c70f5421183e289f316c422194e4899b3ae44cc443f9d72251c21f87f11d0a08644a48f8312863ce449a84b327ca1962259c5f9224510fe21f89450966467483c89331d4e2502259c43f128a08644a48937202a18cc3f6893c887f41e44a090f528e224cc1968f3912690b0633f8892855f19a44684219843247ec4a24219855e24ec1608567127208643e98f1f0fde3b144a1421992723ae44a382c10ace35e400782190b9617bc30784170c12137c87b8ec50b6e4072157c93922ae13a40078eb9128e47ec87b89450c0618844a142198582159c49c91571d72251c4098815126e0abc49d84e9001e139c49e94b72992260c3d8843f281e086480087e500e602f46f481370cd212fc683869e858312cc49b82c112760abe75c89470cd20aba160ceb9128e12cc49b85d31272455c274800f09ce24f43d890a7296e39fc33484b70ff21fdc21d869b23ee1dfc3a6864528da0dc429e905d08f2250433f81050a5e0b0449944b3896624e48ab8eb9128e404c4a084cd127613a400790790ff21eb49d48fcd12891336241915709da3ae44a390131282173c33786a309be24f42248ec50d0a120c4a085211272250c2bb838d269e39bc3e087c518ae1ed43ed87eb0cfe224449944b39272455c75c89470c921a3c346893b12860e342598937202625042bb88b71cde12e462b800f0a0e0ce2259ceb9128e19a4347893b055f403449e401b80360aba0f3c01b03cd048600d81208537006c14d44018036100211cc01b047112be00d856e895b006c33242678036099a001c01b0005120600d84ae805b006c01644758036133222fc01b0b4d0ce600d83388337006c0cd444380362f7a21ac01b08e910be00d8c188427006c10944298036160a1f6c01b28310f9600d8500860f006c18343d9803632fa1cfc01b12290df600d855c869b006c408434b80361f0a195c01b25f50c2600d882e84e7006c2c5424b803609ca006c01b0019089e00d863082bb006c1844111803604420adc01b263d047600d837c80ff006c217406d803623ca034c01b1d1d019e00d824a80cb006c3ab406380363dea028c01b11dd013e00d87cc809b006c1ec404b803612ca00fc01b00fd007659487d280370d2c429801b009e014402594ca8037006c1a5801f069a0194031806700d20074431880d10aa01b4435401d80361b1c27a401b8696007c028804d0036218c00e84ad1d72057200ec4c50037013c00f834d00a2012c00d8c7b09020104a6588d88037120c1138ea90656013c1a5834d003a006c434800f02b6213408e832f1566119c7fd432b86560cde357851c8657013c1a5834d00a2012c00a8788844f019403181ac809f3ae41a5834d044e0cdc406842902ba2154027806da982217c4298857015e0cac426404f844e0cdc214815d069601b4423804f009609541cf415d869621a42e5806500c6019c03484e910d6215c7a6885280db10a41a58869066e089c032806300ce01a442b806d09d20f94435406d8696006c1a6801d0096013c137827b02ba215c11384290a12141442a839f00da0fb40aa884c88530d2c434833700ca019c031806922ae21ac42b83e5a9a6214a1cfc34b00ca019c031806910d62154344833710d2172c20b84ee868347a435c43378696007c4314227803e018c0348442815702ac3f341d18bde0742036c051009a36fc6dc84891ae5007e27c8341003e01b42858507044e10d442a422789f20d040368507009601346bd406d80da007c1a0839f00a2012c1f2822710f20cdc43d43e5803e0144025834110aa214c19bc45f2582532a036c01f00c601941cf91fb00ce01a444788ed10d601b446e80ad08520cdc493406da3f60d041cf888f09f2013c0258507052e01b200fc01d0036012c026815d0112007c34b83e489f3019403181ad06833e1c1a08ebf04360d061a0801fa3f6007c032806300ce01a4435884d0cd213e41cf884689f30d341a282110faa215a00fcf39073e0d34027801d0036012c0338069003e22cc445829702b621a40a891fb066e248c27c88a523ae245c2c6856b16e6)) (q (ReplayFast.packedGroup 6 0x11621fac3b506aa422c72241359a2e3764718813500e602041f1c5951c7d0eb609684891c8239341d68031008a0fd470d83e305a61d943b0876f07fe151c2a485711c1a0fe403043e3808a39347208489025a0fd470d84b7075a00c41f1876f27be15d437080c706a637621fcd291017e345a1fac3ad006203240fb86e90dc21cec3b782d307c715ac1ff43d9824a04ac00f83051c610efe02693c4854f38c463381eb03ea07e47068e1b054e39321bcc04920c6390a1b9cc67019602fc72283678122345a153d2d50a760a9c0878eea86ab0eac1d88e4306ce3902114ce4d05ce1ff4633842b05ae0fe42299310820308a408083531c6108a61848e4701c21ff41018c67028603c407980f725ae01946c18daf236e390c72282690912345c04486fe82030c24723813905f60ec4010802903663c141018c6707b2072c11982290a5a33340808e4506aa0f7c312836f8a2639221aac3790ed21be49e88ff51a2d04066668d5f0ffa319c1f0833f1b5e04040af8e95236d0cfe37d9140861733cc32c400180024c4a174d2ab0e3e12241ff40638416018a06bc5ab0876401c1fa80d6858b0504356830b23d9076e1958d2f08f505c63568c7b089a00520a0c2c5065205c44e58141127e069c79c81db0b9619a435a87f107463d8c22389bb15d6135a162c1410d5a11340d3414183b605c44e589cf058a05044dd41a7927e3ce44bf81a705d219620d3c96d03b605c44e58f391d7223fc0d38c870ff21eb43e2833f0b3e085c2e58f93039a4ed47c689c8834f076c4b68f391d7223fc0b889cb139e321c3f893e51d0a069a19fc1db12da3ce475c88ff02e2272c2e58c870ff24f944e489a108ae26ea174c96d03b605c442489ca858b3ce45da41a79f0627220b8c17123f6273a0b8c171001e0d1c881800f068e076c3348681034e200c37191d7138d069e1868eb903b625b447f936a834b159c4e89013132902ce16280b31d72069c19f82e9058a02cc75c81a7067e3d3c1aa865906de08c42b3856d03490d5605982c51d72069c19f835506df1f3c74294c486ab3d3c2e688bb046226f42b386ef1e7225ac333897c867f0f4c2f785cd13c6270c34093ef09de201c3c387ad0826183c0ec865904b23b4c637887283b3159c2b681d885d319a42f785cd23461fe43bf87ad23aa22ec3078371188a275a14cc4c50471069e0d382e90cd202cc21f80ad05320cfc3c142e9887e455c75c80b307a60b14056829906aa076c2748ec505d10d563c087cf0f061df475c80b30bde0b142e693a90c1e27542b3945b06e220e2174c9db06e626da141c569050502ce14486b1058a0f7c30480b30876268485387fb0dca13fc27d8199096e139ca6840b38cd20ba405984e9133a40344cf42e9a2ae02ce4d580b3133d0b161ef83bf08360b1417489ab06aa13a44cf900f13390d5620d82e922ae26aa174c2c50cd21d2480a42c588360a2675c89a883b73ae44e641d9a2aa276a0b9c66903b23e2c2b381730d0a12e44e286b3090e1fea0ecc6690fca3d1c37189c5210e1eea0b9c5d30b9e266c80989d6803b05cc4da801d23f626e20b9c1d902e619620ecc01d21aa26e20b9ceb912f626dc334899d135a172c8d191f70ff2190445a401d803a26d41aa801d136a07644db897b0d02076c32c834521ae2014401831112d2475c19d82a11362173c44a8b291366159c8fe817283b708d40b941d9936e00744da819705d2196414485db0c020b141388f97288a07640ed80d30676072c1b742e992f60d1416289b10cde0ba486b433f8dc64052162c01d136a0b142fc85f30cb24f1c4d942c58ba600744da897b058a159c2bd868113660cfc32c866728e225a219fc5d3282a09c44b481cd23421e442a642c58baa0b147e48658858b199c3778968803b00741f189af12d225ec19f8659058a26dc5bb868110f90b1600e82c4867f17b43408f3912f6138400e89690cda10fc1a3873f10c226dc17d833f26590b162f685cb058a4c6a1aad1cb02e726bc1f189b5219a26dc4d68355032e05cc4ce43558d0219a42e389b52166053c83686451d820d5432c828f133a3d3413685cf06520b14a0689b086ab25ec340912f06aa0b142e78ea7136105ce4d689af07aa17dca6c8b8502e610643c38413030610fa272c34307ae055c39386410c6a18ec321900a89c3159c2b6915513650076363862706760a848eb89b10b9213842b9801c89c33ae44db85cb056617b436388291056189c2b98899046218440dd80d1189621bc1da8c0c87c7140440186e3100e0f8c32c84e1136e13944b48c8706523a5416244e58a02201c1f1865909c226dc9f291d713662674a3589b087c7139428088030dc60f8c4db85cb0cce25a48eb907913610f8e1a28501100e17b4801819723320f8a280d4c51339138627087870bda26b4741899d0712477a1f1c9b107c626b2272cf3912f513863d689b30ada46fc801819685bb113c0e0921f05b9136e289819a86df0a2410b93f281db03b407584da8563114c1588278853b196414e8a7b14fa112419e8a7f09721e844f2433d867a19644f28a7d02be054ca1280031b950cf619e8a7306de29e453e89e5053a29ec1eb84f50cb2054c90487a70f8a3b142198c25269e1574543436f8cb22794a4a8a7c853b0dbc544829d14fe29f44f284e9292a196214ec4e109ee) (ReplayFast.packedGroup 6 0x15405f80c3199a386c032804f1c820f0c1f99305003e06dc01286ef070d013e0408e450022050c0328e4d0e2e00a46c180971c1a02c472183bd009e4f72058c54905d1025e00880811c8a038c0a180291b0601146338c6903fa0ef4721836305d21b7c2a381af03c609ac13283330821001604280291b0604b438d87050e2e03bc00880811c8a038c0a18045251a093404b8e1b00ca39348838df70406007c1e183bd1c82390c01b836305d2001436f85471c1a06bc0f140978052360c09687050022020472280e30286011495c8e0d04a639341dc81f7220e4a3c2588df71c82071c6664081807600440408daf012e02f406a80db1a2e33345b78e47018e103472190631c8202c438b8fa9256502c60408daf012e004406a8d1716de391c0148d83025a02c2063c02917fe360a058c0ef031a045a04bce4900221a6472540818102004201dc01100760206a4180f3198d00fe28990008077392c00880971b5e00fc7218e49094612740148d8301de02047208b6f1c8e0ec424180110286319c31180b10cfe0b2c01d82ab1bee1c6c1638e3105ee4f7c05e88e704160d5a01fcdaf010239041b180291b0603bc5b78e470762120c00880b100763ef417487170e361cec3b9803f06ee075c1ef856b0832393472280e3281d02c600880291b06063438480d51a2d025e2838e4880230044041cb6f1c8d00460088e41010311c47244011896e376409d80110052360c09483710762020470d80dd0106025c7188145016216941398e431ff612241b182db0ed636bc1ef913c816339340f981ed1bee19cc7064097802207c40c240819bb2033404181f5010238c2041c4b70022033c0148d831bb204a4022928f0e36020c7fd8e49268a36bc47880ef03020ef49558e42810700a4007913307f902060fb81ef03d237dc70682d1045240e2008c0291b0637640948ccd018e392423384711c8e39041d880f11ff602046d7840701de060404b8083002210b4721401180e64d5c00881f703d239342ad8e0c802300a40088d828107025c724846701e23fec72384711c820ec46ec8ccd018e033c0148d830252011407280830912390c1de8bab07360fb421e8e4d06c238c41ef81f91855020e04b8ccd010236bc0418dd90052360c0c080ef080e02c438b872102b20c3400e4097999a02046d78dd90052360c0c08407018e04a416640819c92119c0788ffb08e2391c2398ccd019e392c0148d831bb204a463380f3096a345c04084ed01f238fc2ca8e1b01ca2eac1d68e43077a0aac76d83e9087a176430e8425063a025a07cce4b019e300a078c0cf005203c40678407028103c625a83fd001d033e72584011c9102568318e40805300a4725405f9a9236ba024c8f11a9100a602f813d026a38c407c81830052142c49692a31abe039c09893011c86012404a8e450752033c0788ccd01b622c2067ce3103d607d40fc81f1019e383470d8e4d1bee040472040f1819649da04ac4972a6100a602f802901e2333405f80cb0192345c7228e1b012a1434a9e40f180be04fc72440299c8e319c0148ccd0a6a03e46d78d5f01d604d47188139030603c47218049075649dc0fa81f11c3606161198df681e303e46d780eb00be036c09a8e310272060c09e913307ea0bac93b81e503f2239c7264029826a38c4723813901f2060c6d7805f027a03c472184a507ea4c549ba802901ce357c8458e45067e0f847208379019e49da078c1351c62391c09c83ab006201240788f790e2203e46d78c67228214d46af40f181f236bc0418183026a38c402f813d03ea07e40678e1b1c9a03c40328e4481f303e4454815e826b319c292864f026a060c07c815f0e660c7a0c1c05f18ce14d46af8daf182e352409fc0db115d04d609a8d1700be38fc1728e0d04ba19641a9826e826b017c06a88af1c9103c637e8e4081af035c21f405f9bb2017c1ac94b31b5e035c1fc843e81af061471f40cf9c6207c409a405f9bb204ec1fc8483092e12947238e43026e01241d580f11abe00cc067813f199a035c02f4135854e37da06bce470756012463384f71ff6392409a80d70316345c1ef83f1261a390437c8769261104d66ec8e471ff638c46af813700e604d40fa894d26a21c448a08dae827f033c71880f11abe00cc24b8e47094a390c1d580491bb204dc09d83f9027e13dc7fd91331c92345c1fb93451b5e060c6838e1b031718949ef413f9c8e0eac6ec813709061e72067c0cf027e364c6d7413f827e03c46af84971c8e129472183ab09060fe4360413f819e03c424b8e47094a390c1d580491bb204dc09d83f91ff644cc7248d17268a36bc042813f07c601ca09fc13f01be09cc7268d5f046610dc6fb40cf999a125c1fc81a71ff6033c1b38e3e819f04fc0788d5f0066125c72384a51c860eac6ec813702760fe49a88e3f05ca345c706818b01024afc2ca87031c36033c0328e4c834f0fe424b8c670a4a19fc724819b034d0d9e6ec8daf030a10fa02fc05f0abd03c6253849f1bb204ec633836701e214942398e4886cf319c01a8df70596487a09dc0c7018233348998d1681e338c424b8e47094a390c1d580491bb204dc24183f901e2157c7fd8e3f1bb204dc2af84f71c62319c34d87311c9a062c1e5836681e304ec0788c6703d607e40f88e0d1c9a37dc3fe852687f3319c29a8ab31b26)))) (q (q (q (ReplayFast.packedGroup 6 0x201c40188090f0e3d1c37280f112ca3fa48f38fe31d2225a41c48447073903c680180e581ca258c070897512d625cc5bf843e81cb25ac4b380e112ea3a4c4b983d70bee415c7a689690b9e53744b740e18d2247ec4b88eb912e6172c21f89671d9a19644b584e51e72258a06ec9990166277a06cc1a903560024214862e81af117427a40cf85ce0b5c81c40cd99aa39841d38e688197232421f407d8d5a113200bd443002d014603e8050818f19ac78540bf8d2a099a05cc14b0c2d02c60f384e681571abc158409f8a1e136a04ec35700120d62049ccab0125025e3488d44812b1db415a408781860272040c32f187500a65a98b03032a2cea004c029001203841a988d6805303841a9808700520bbc21f8081011209a405c408186a60d4404384a1012a057a014c08706a20d4c3ef8eab001203841a9808706a21c2486d909f012a00a4143815f0101025690b8e9506d102461a383490539021e0708009116101ae5cf8dca80c70224a658c7680a319ec1c192ef26b10026031809106a24ac4028806b00120a1c0af8007010314fc040408382be305a031c09106a24ac4028806b00120a1c1a98083040612b41d2829704664444031408380a201ac1438659087e191c048835106a6020c043409180120a1c0d48353243e044c25087df184e0bbc07b91b6810f014403582870cb210fc32383512562002413d881d12e6207c4b1897521ae08442fc88071bf61d1412f8297037a073c4b84083976e2e02028c28703520d4c35694b10d2201440fe84a100ba150a040cdb502da3582028c69100a10176324805c80d70d447514063887e196432380291c66333c6b08d1f05d61cb432e8031057204c405f889d0be225cc17e88070b961eb40bb4051a9623b1407d8d1080130d4c1a8800900a219fc14381a901c2241413f8203181224940d984cf0d2a18b429a93750cb641741cb81e70955014633f8eeb0cc62c04288847c80130d441a990db01c206a4031835300a20eec1488351050e118433f816304fe00240f185d105da33da032c651087d017e3408345042a4422002d133000901261e7804880ab13140e04005800a3722027c17d28922bc2002ce53054a2d4464c8cd702de001402782b3059e14d41a88906809f05bc00280310286035490f81130e12362c01080e706a20d3c022818f016a027c71c81f5019204ac463871b1ef20e941d984ac8093187c5294007800e00a409d8dd88053001c024801118ce00a468b80c5017e030c7228ccd1c36392c286804f179a11e2027c22b0c3a2982014d133000e33340658e4518ce392c2868f610121001e00384f71c9616140148d830022357c38580291b0600446af812701d2001c27b8e4b0212042c1598014800f0044027806500aa001c02f913300d5017e0088d5f22664c9c02f40558092391c0148d830912390c24183b10129001e0148d171b0601540088d5f0052360c09380651a2e013c24180491c96020c0408e310c7a37dc72384891c86003c0f3850d110a036c1198073000e418c706836b22ea4f7a041c01100520ff43f38401001d02060248e470052360c03284891c86392c02780111abe049c01981490102003c0f3850d110a391406d85a51c7e0d4c72680730c1a07dc5554081805201546c14065809e01940248e470052360c0088d5f024e130c61f879880cb012472380291b0600446af80e9024e0ed41d883b906aa39147208e4d0156110c08d87170e1a01947ee8d7080cb46ac62483f11109013e03280491c8e00a46c180111abe03a409380450906122472181090e22013c9478094809f00a46c180111abe012472384891c86120c633804f1bb23f3c0408e3127be07d40f583c11c36383477380d9159a099430d4081810239340fb83531c3502060148d8307822f4468b8055832638fa027c0291b0600446af80e9009e4a4a024c0291b0600446af8127007613dc0248dd9027601540d1803b009200443f381e71c9501560248dd9009f00a40418d82809300ec2858e4a8077392c024803b009e052ca9d8e4902be3a4c27384630b863a82027c0291b06376404180491c8a0044027806b2266345c02a84ec807700a46c180111abe36bc01d80811bb100ee6d780111abe052c01d804f2a76352201dc0290076360a041c1891c7d02065598c3680ab00a46c180111abe03a4093848309260464721871b00170ea400540498092550c6ec404980aa36bc1e480d71b5e00446af8049182d015600880552a8602aa032c0291b0600446218d5e80ab550c02a84830022357c0148d83186600a49a883fc80ab004402a83c922be02aa02ace4b26a200a4aa283fd009f00446af80291f9e360a008c011010239140ff8e4a800b00a46c180050077063c71f40058052360c077801101023914071800500760f241ec8116807700440408e4501c600ec0a180291b06391c9558e4b1c8614341de93570b8a10f42ec8212800b020c38b80291b06001468b804f1c821cec07780811c8a01541e583bd1c9a390c174856b05a5015638b80291b0604b40028d17009e39041d88065006e1c6c00880811c8a038c0a18045003e01540f28f7880cb0204722836f0021015639d80811c8a319c1b98ccd01a6021c1ef93091c85013e0408e450022319c1e18e4b0a1a0242002c0291b0603bc00880811c8a038c0a18085000a) (ReplayFast.packedGroup 6 0x2992058ceb913a9002e244800a811f197c527401b9d72237c0af80b103ce08947a29077038e032c04781c5003611940ef41c79d72086c83b909f1ec2520c19a8f710012193c33181db19fd071675c80b10bce057c10d9133011e12d43878435203623ac12241c19d72139c262819a83070cec86e81830b720cec168837f036f050c6ad90d127d9060e19d81c521ba06dc0a1937d03062be20dcceb909cd06de14b8ae2826752c475c80031e72057c6e580490872075475c815500923d3c7a68a0d0b9e407c099400b8016465417c40c1a00e444428f405d954e0172001ceb90006030446f80ef035e083c0db8d9309aa22120dbc1af264e35ea0d7c1af0af24f3c25a88c8835f44cc6c988c881df03040af84e901de29545188eb914a60e2ca6283311006280437181c920f22932077ceb90182057c0a784e901de29c4a6c8a3a81df13a43d980ef1e7e1ea43fd90ab20f206bc0e494c513f906bea628a3481df28f41eb84d90f521fec85590791416072453340c19d7206dc0d780031b1606e475c8483036e000c0d78d8b1b9203bc0028d3109ee37a4060924502524bd20dec4950b4506e66e480ef090613dc286850b1ce619f473c41b79d7206bc00181b3800a1e320d7ceb90006033c286800900e6125c253849f090613dc0d7921f004639cc0688e791c7200146b481f502720bac0198cd2835f32642d440cf9932033a0d3d1a30ff21eb43c385cb083e47dc769864110e5068e4c580b3134d067634085f31f06201c40287c50f1e152c34e83890739059e2f681670c1d00ae31783c10ab608048ba88bf005615520cac331087d063e1a381570631063605d800483174d5c087418985fe02720c2d5491711006635b86b90c6e18e42cd8019062d060e1e580e3003d060654a8aa307ae0e345b8920882fb172c1a04079a1fa01e487d4175864210fa0a6c14d0c2905b60f3915682c73ce40ce415b943602b45724149a8fe2b1c9d4414589220502099c13315da0544526413382a6055450b4093801201ca048c4c509e9021e00f824b17c5014e1808303003d0146028834f1d510146182814900120bec1a782ff1e72001c072866d02b61cb4028830700d2038c21f813b0122024a028cf39069e001c17f8009060a056c39685ed01ca19b417d88f70d023ce40298987069e001c17f8009060a056c39680e50cda0bec028808713aa178454181d90cb20d1436283c32045021e2b9886f057a35b2028cf3900a6261c1a7800705fe0024182815b0e5a0bec81c9483004e014495b884b0ae60c3c6e640539e720d3c00382ff00120c140ad872d01ca19b417d8087028a0c1c81c8133004e0144029415b869e01cc0a484f90bb605641218069084615fc30089250cb2498412a41458d023ce417f80e5069e001c196805b0cda002417d8087060e04cc0a283c32452014e02992b6828b0394196805b1a160af443792b7070648a2099c5ed11ed024e362856710c1021e2e580e50cda1a0406d843f0276024485b401782b60bfc21f81ab069e00240038c711e72005ca8f80870a6a40e4a418089004244cc17180b4810f0bfc1a780e51e72001c00481ab060a005c6388073060e0e9417d8d61057e05141718159199e264432c872d012633cc2fc827d1a3e0b943508133010d051621f80092266057c0a24017860a10fc271845f002e44f40a2415b869e00240a48f39000e0bfc072843f05f6191c32c888925621cb4a8f813b27ca0d1c336815b280210ca0a2c08905ca04fe137830a826f28640ba411183ee07a470b40fd887e0d3c60b40cf8a6a339a03fc567055d008e0a4802280db005421f40678f7a413a031c50d2001008e592814522660d3c004802300c64cfc87b40638012018c13781371d82019c09f40638046051406d806d0b4a0c142218137069e3b0400481b9119a04fc99f90c50a7e04443e34023828a036c03685a5060a110c09b8069069e3b046a88009045a008c78181b30ffa0b9411e857d1eb209d42da80cf000e305c2838062804704dc1a78ec10012008c003826f00cf14fc31585d6804705146a894b11d8a036c036834d00460c1403381370b0e455c07e8539000611da036c137028a008c182834f1aa20024036834f01b63544760807e82b744cc1374137860a0d3c764813680ff001c396807f248e341203fc72d1a1605b45cd406d81b600fc03f80a70042044c60b4023828a35441a78009004618bca16806d040a5102011c1451aa2002427c80db069e3b04106844308520d342b091fb0046141c09b913309ba001ca8f87c70bae21fc3289431143904de0a28d5101b60d3c271815b19ba029a011c0db196204dc01181cb2881056e1a780090d5605142718d39014d05161a78145000d05661a78991283e110c9be4145869e3a240a283050012264400b90f70a7e192a0a2c009027504fe1a780068277085c12385ad05c504de9c8815a826b485c642412b83ce300a08dc11b08f23d8484f832b110a083c152411b88f204662858e7c822f0024317411187d6347a087c19b0a3d042e19c851a810b04c4817406f810a04dc037410982ae040687a8ecf01f71fc47b18b6c81ef19fc60385e70cfe41d407b821d005a043c21740f78bce41d41218247038a028c052804b0221039607b80e481f3108417e40f7a38e03c60a080e112ea25ac4b385f7298a)) (q (ReplayFast.packedGroup 6 0x24404bc0a7065a025c2198ec518b60912053c205053e025c10180a703e24f9432c940510061d5443b823d087d029e9f28205004e050432c843f02be0a2411e8343015a33ac20f90071b61028633d83850a8a0d2c23b409785660ca42a3856d0142018412280a705f60adc15c8097050e04ec89987c8812f151c1598659012e487c102843f02be0d0c11e8d3c814f151c0508061048a19b482693b3039a1f8c7c98659040a083c577843e814319b42e580a701424eca04bcc73012e0bbc0fd82011aa5029e19482fb0139011e2e586830ada17ac35a817d0ff21fdc06887c50e9a1e3c9da93ad0e864ecc02381e9075204e481e82951045018610180a700c23ce410240a78cda19ac07291d7016101862b6852303fa08a434085ed0d4a029c21f834719523cac3ec886102ce0b540fa8807100a0eac06881391252018414f8767207a434c242944b06ca102c97040a78d02166c2e480b123ae039421f83471e56200c3aa823d202d024607283290311023e1888803065a44747c78e9e811710fc0fc81eb001e0054a3f81490f4e032c0da8ea7038d01e633491a30fe23d8c03c8081149e18845184079886618845074027a1aa009a02ec32f087d009e8fd802700ba294402e80271d8a52c4045816d167e2a6c5a7838d015a023c88880b900f1023e04783a10315023e6938ddf0f7202ec68e408b80ba009c598405d804e3b14a58805d0d221b640f3808b015e023c04889a6811f02b404780a713b102be32c809182a606346bd8dc92a920242047c0ad011e26d4053c18d1a61023e056868b071a153c3ca81cd022a1bc2045c6910db2079c0138ec5296227cc5348a39148a08640c68e531a6209747dd405d804e3b14a5886ad011601744f98a691472291450d85fb07ae00e41c68a0716f61e0c3e08415081e182c20b83eb06da1a442d4405d804e017454a8ae5068639540f38e5280bb52c4762802707ae017419e8aa311062a6444381570bea228c345844903020e342a790c9076e07b43d387a50f0e1e4c20a848b091e02a4062812d022a40f404988c880bb52c476280270bf602b402e834302ae347c05d8db48117078c0ed81df03b22d9c0ea83d701164014864407995e2294454d8b31068602b468c405d853a10cc0ad8ae517322ba201cc32d0ce20a7c1464027804e52c401c821900f2023c11c819b00ba2d42047c323004e00240398219296200e40538ec5015e33cc0e680c10092228404740c19b6a096467840af867a27ac4f889ed108a02bc4f44079819a01e202ed4b100720304087805d019b02e40af405da96200e4060810f01b6079c01380cd0012033c069800101fa3414a5886ad03521a4487b8cb5272201742a140d39d8a52c49ba8025012d033e60b800b013a03dc01140cd804e10fa060c027296200e4286807929623b149ab80df121a033428681e709ee08640678e531cf237246c588ab0a6101e6a588039004e01e40af819b04321f9c18d8f7080f352c401c819b004e3b149ba8bd702be1a4411282190ffe0c6c5c44027a96200e40538027026e23240af94b129661a4476280790fad009ea58803902da02e48ab850d0d22029c76286ad02be002404485350a8647e4327802701820d3c17895051a09030660b809d271604fa05cc6911d8a52c411282a9030a0c8a053c0c12222066a048c1af026d023626f84ae810f03940f8898904aa4c7454987f706e21e3c3a185dd096e0bec34a847917a6487c1794077a406065a031cad300b22b740e289770362283202cd1fb00b2065c5068ad91d8a2b3c219866115a501660318ad90daa0162031d4b1038a19a45698a0d15aa3fdc5674059941a2b4c0dc942512ed015ea158091170d00d601a8077028606ac269403782e607c201ac05702325502012c2cf0045000660b8ce7054a08dc06d80d300e608ec11f822f014e0bac012808d023637246b48d311c0203ac06181ef006a00040a58ca508d20f14034852d253606fc71c873902624d0a000cd69193239e46a083a5076a0eac84d83871ce639ac32680011de500d615982bb004638e2005c0b91cfa4dd40698d8b0f1a002c0318de90252034c698823700e6030c27b803701be14240538e790476009470092f7006a07bc02c8e6a806f37a411b80731932034c17584f71ce6147c235846d0b46398c01b83af101e38e411d869505ce45f4088921c80c7036c0a18b59014d002e0698d311b924dd43c68d8b18c6036c0a180630a16029c0048e731cf2008410e800b022639ac06b9221236614540278bd31a0a0f0404340b9898a000c132851901c644ac05c80a7004a0084089867f20ba0f0c918801f0dde082c19d91b284d30a9464c853484cf008c00b42658006145a024ceb90091037675c80dc80533ae4014425f9d72158a12aceb92a3d094e75c8ae684973ae439642479d725182122ceb92a39090e75c949a847b3ae49cc42339d72219a115ceb910c908a675c883684373ae452342179d7228ea10aceb913e9084e75c8b5c841f3ae44e142059d72261a101ceb913b507fe75c89de83fb3ae441d41f99d72294a0fbceb9159507ce75c8a7083e33ae44f141eb9d7228720f2ceb914d5078e75c8a6c83bf3ae45a341db9d722cea0ecceb91549075e75c8b6a83ab3ae458141cf9d722d4a0e5ceb91411071e75c8a2a838b3ae456d40cb9d72) (ReplayFast.packedGroup 6 0x20143de87ad0f1e019c06585c90ae61e2c88a809528ae00bc29983b1097a112c21081ef1855019e0e5866d095d018602380390bde01c426f807f00ce0244a058689100e2014401878f0dc6023403085cb26360ca43d687bd140a15cc3c59095046200bc1b881bb082e09ec32b408d8cd20232048c5cb13fe1a0433881952401019e03f804700e200e4048874909be172c03386891ffe200c7a39481149a3f8419482c080cf019c52140919d4e01c2033c43f1fc20cbc033407f9492172c01c852914a901c601c807f00e210fc52a94810f521fec043c74f236a41e4505832f14ce072450f407f80e200e47ff88031e8e5204512807592063ffa038cbbb1491019e79c8a10808f00e42798047043629242e58f4d147d011e01c804700ce003c01c841f0c1219bc65d85cb00e23ffc52a8a67003a404c3e88c8a80e3172c40388030f5a00746bc91b91499019e01c80470ca60f7452a404783e6523c0fc40399e72085c334807123f628e401c800f042e468c3fb87fb0f1e1b940238a2f043e3e2c51a8567202606849b340478fe23b1c507804713d2084403886ad0a3a019c4fe4047842e01c48fd8a390b961ab45078039001e2144427824d0cd2468c3fc87f70f5a1e3c0238f8b145e14744fe832d27ca28dc2f58ad70442228430784bf098207a4213903c808f01c48fd8a390ace15b40234071947a283c10b843f065e01fa033ca311fa210fa023d155146d00e601c8027147900e601c8067007228bc0238455087e41dc50784411461019e517821713fa19c49018a308073011c22a843f042e28e42e584f7109e120c01c89fd00ce1d3c19884df0ff228843d68071146e3ce40908a0f0d9627a201cc039042d019e21f800300aa13140238a39042e27f416e921f0e9e407c23c87f928ee28d2023c067008e2882033c075098a28bc34284cf09a212dc10b84df08620a6c11387dd0ac2159c9c88f670e860dc451a87eb0b9e019a03ac027008e288451e868100ea4e7c11a89e880eb28f40238a210bb210c426f808706522e1c0d4800900ea1f74317944f2721021e40186e3100a1e3c34082170cd23f840468a34808f085c3348087145e1b5451e8681202a1fdc3f8878f1d0a3ce450793eb13d20a3c30080471f0628da043c2170cd24034518407f8d9a28c2030c74f087d011e8c79377231a078415682230ac900e619b851d0ef210fc0af804f17f100de2e9824e803b3d1c37194871f6d0066787801880270074030807f006e01fc009806113c200e419d8091000d00e6030807f138a11240f8801313c2172c2418627002203940238bc303ce3272009c07f00c207c400889ab015a19642fd89c50026277401c80af01c9004e03f8297010e01844e285db03e219a42fe8013016e1f74256899b02ba095481540ad80c201fc04389ab046a51645d0899b0ace105c1e9841d0139021e030807f006f00dc0a0404780c201fc4f080e5008e518c03f806103e2004498e87f70f1e19a42418627016602b2023c07f00c207c400880e5263a1fdc3c7829f0cd2120c31386a9008e17c424289dd010e27144eb900d015b12bc4cd404780c201fc12a80e503e219a432c93e513ba011c110409da7ca2772030c0af015a1a2400880610cb20d142fc8f2910061d5403f80e510fa4364194809703fe0a5c04e801706b502be19d8188815b050421f80ad0d1200440308659068a17e479488050f1e02bc072826110fa025c0ff40afa3ae02bc0ff8b7f138102be10f80b116fe26f2056c6890022018432c83450bf23ca440180ad062203940c18898815b10fc344801100c219641a285f91e52200c3aa823d087e08448b39017065203940c1890480c302b405793e500c2080c13881cd11aa0a22057c011015a0a1c0478aff01c902b60088347087d018603081fe80ff02b48fd80af004e3b140a080b9134e276425c88b700fd02e605685cb23f6009c0a08ec5015e0f7c33486850972024435a87f70f1e1a742b681a4815f120c0d18027028210ec0a284b9192a2e74738407f93a6404c03f89c0815b0a2401381411d8a080c05781ff01ba107c10783d7015a10748dc80b0815f0a247628203071a17d40138141041e12e422487850ec63a6420b810d099902b6345828280b73f8482280c68023081433480af130a25e404894a50ff21fc43e28e85002200747ff943703a62622008c205015e261433480ad02820244a5287f11d0a02cc031897900b61314a6284df089e262484b8d4d0d1e13a4a8d82c9002102be10280ad028225e4057898912fa3d3c05c8062815f02b405740bb805a2f62056c979040a19a44be843f1fee261405691fb131102b61028979015a24244bb40ad8d0202ec0628985015a03041028681017603144c280ad019e200c37188050f1e201c3e2866900b603344c0947920260e1421985670be615342ff8743039a0bec25b82f5243e3faa067c8030dc608147538292818b200c37182050cd252941948097018a0a8407240c1840a19a414b86630d8e13dc06085cf13024ffc80984330ace0672066d0790409031610280970b960394753890f1301030610282a101ca19c435987f11d0a02eea62897881731a044bc93ef100e20143c787bd09be0814334843126fa0a5c04693910c5e26041b8856706f502be0138140815b007410286690509029e052801e8123))) (q (q (ReplayFast.packedGroup 6 0x14dc073811e806b003401584df20260e1433d847d003e185455a83cd185a09dc8af8ea518fa070c7538035192200c411d80a30b6a180c302855304f213ac05a839f01fe2acc0ba403589be16fc02683ef085602ac0098015049100c6006802b09be404c00f8615156a3a9c7528c9105b208ec01a402b9d4a070c1a58cb6801b0414753801f2026159c1c28ea5001a01ec1e683cb078215f405084df00623b8407a80370b8606ec193802b0052004c1618050806f08ec1168325006b092c003400d9d4a070c8098207070a19ec01a84df069611dc0a380a7001900d68098ea5040e163c0e1801f1d4e0e1433d8037006a0134018855302260df455a824b00260efc2d980150476318201bd0131d4a081c0b4403581e60c5405586ad002613ac0278bf280633a940e1838507ca33f41df402b957a2afc564835f1571007ea6e8ea7003e120c7529013070a0f7c0158c7d0a8e31d41c98fbf190100ae00f86ad0d2e407c22783850cf6417423e84f10ee1007e752851d2026081c33d8697089e09e415688ad009a0e1400f847d2066487c03d94db0b1e0e642a980ba803f1a5c80f8ea52026081c33d844f04f20ab4456804d070a131c2648c7d003e0474052821d077e33440af8098805307fc01582130062075c0f1819f006a00a404681d8806b07fc01881d700564fa4131403183fe00d40e7859d068e078a015c02b03c6073c0ff800302a6058a015c02b03b200c40eb85f903be078c34483491e52200c7a381ff08fe073a018c1df004e084c12f81cf089200c40f1402b83be078c01581d7015e07dc0e7818f006b3ce40ea402b815e4064013802a80631e840ff402b802a07fa010c081087d006e00d833b242a00849f0401b800e12d4899806a802f00ec01a8009002e052c80081ad213e035401b8031012600ac63d843f0112006c6bd402b918600ac72a8d331b1a064c62c402b8c5e096c0158559255900c601d84970932052c01a9001035a035400b80db017a010404982eb1942336471d8e551cea39b46998535006207d41d48259010a35aa01bc017006a00ec84f814b035a03540299001008212dc0cc803700aa1264a658b37167a076c34086690f5d015601b8035002e002401d909f029606b406a80530126010406d900105de015425480db0d2e3bdc05f92ad072a3c1c6368d4a80ab0bbc241825b0d264ab42ad921b0b2e061c7288d85199e358472b812701d200c46104037806a005c004803b213e052c0d680d5235a036c8008041065212dc0cc8497092a124c63d8141087e07fc044803711be006c4cb81bd051632dc8c1871519dd014ea0891ed1d8a0fea028c43315ca2bc41af8ae880770e3c01ac50b0a2239f200bc03b0a2206ac1a7802704ce005c02984cb006a3ce4041403baa860e3c02a834f00a2052c868862f060a1a5c17f80231ec20c1c03480d501e210fc32c803b027e0b941708089241e237c09a94df183a0dd464682bd028a37fa02ac34f0296434417f8d510275014610683cd029a113c02a947d0b223b1433d834f000e0bfc01180f106ba01441224055841a052c1e6830900d20562022c06703e500960238a2d1cfa403c0018a488017002400585af0b6e3bc473e400b80160094202843f008a0cbc0b08062808b00940238027145a00f6136803880170464004843f007a10c4395800b000100f628b826501ad009601e8119004900f61ef843f007a22149758c16807b0f7c01e8cd725d6002a01ec00702de048c6e44025808e39e464c800900e60664304832921fe1fe43fd877f0e460f9c99b8055020a10fc29a8d8b004a05fc022803d1c7203248894055808e39e427b83d521fe1fc47b18d6901da1fe43bf933707be3e7c7f4814f00021e6a023c039008e07e402a807523f6295203ac075147d015602383df011619ec02a809f01b20702045c0390daa011c52a85f70d0207e42e98669149a148404a867f140202c404f86b3087e1fe41988881052e022c83240b1808e0f7c262843f01de0b7204ac047149a1b5452a868103f219a429080390daa0f7c52a85f700aa405404f81c10ff21fc44408e851e520024045c07304a22e844f6404783f22894013808b14aa1a0421886690072011c240851f096e11d4a168bbf2989011e218804700121f7426f9390808f011c00487dc808f00e421886010bfa444478380472995022e51f8a550d0210c401c84f51ffe042c402878f0116159c08b408b8e8612dc8214067812a1eb43e2878700ce078c86a82150be2009c00786910072107c05894670b26166479c841304ae4ed40f28603011641ba058c067004e02c4065824720de475c03640b1804e003c04a87ad00ce078c9d48038812b07e404a81eb0f4e02b67608c8f007102560fc87a7012300e4a3f843e811b181c038c1710db5019e3048242805f009c01781e314a228a47a78a6e80ab131484b843f0006326429a8054805f009c017803900c304cc21f4047800610fa017c0390bde01840f9821b005e071ca4881f8805f01840f9821b0d1208ac11980390bde00bc15994c5100e20143d6878f00ce404c06585c90ae6011a033c061043600e40f994c5100e20143c787ad005e0acc344822b046617bc2b38ea701961724023d1150bba515c25e84bb02ee03e2017c04709be01840f9803903960f7c10d86890d4a08cc33694c5100e) (ReplayFast.packedGroup 6 0x54014804a8033000c005864d0cb619542de90970a86111200ac0211a09000e0068015004e000a00ac0150019004e0088006800713c400184f480230044006801304820032008c011001a372c009c00b02a2054c024833115590046006832903ce002c60b921f0365003e90f89a2801b002c00880e5053e00340098671065a042400789c480270064006c00d0059003e1a3845a801b003c07280110016057c009823d041e025c3d181f1004e05047b0800d051200d420f8da680270394008801300160cb464388490fe219647b18ec704c22db4a0889c48033083c00580110b0207c2007c00f00220394009800b003213a400e8659003e07c412a883f108626ac0e8809c803f004414f8347011e08f404b8312803b0a7c424823d096607c200cc00f0532004a007c0e5001a025c003400d82820044072800b06520034007823d0512083c00c90e90f0500661eb841f0bde428c63c83910cb1003e05986ad190e21243fc87f10cb21e1c7b18ec7106a181c5b680a9133e263c2f783c707a231e2006c00b001a46ec0f889c51d9e03ec643400d853e098411e83128017002c013800e8017006400e800f008a002c21f80250902027c0208a67145a00ec00f85671f8606ec2908669001a0f542e98031005600dc50f85e90d7627da00ec00b001e00bc01c400b80320114005807f0016003c26f843f0032011480f800314ce021c3fc87bd271e131482e812f08f219fca8d401980a601140078669001a00e47a7800b00c201da005c00f09be002a007c039087e00f40078a55008a006479c8a1e801f00b400e800f008a188401c401d8072011401686691e72468c3f88f630ff21eb43c38047001e172c20f85ef275235e42b3804d009e0f5c5f6841309b21fcc00e838900de4f3403c404f9402293c5ed89ec809b01140d38a010dde2932023c045005a19a400785cb1e7200e4023804d23461fe43d68d790ada10cc52789f1065a0772026c2b300da4062023c2b300da41ba01ec047008a41dc0278a13007a0ca486e805320fe439401d844714220b7c2da85c1087e326402681b9025616ea01ec03d0089013e022804f00a210fc366805f13d9014602e8044809f011402e804f23b243d4022404f808e2f6c0228051149d011e02280471e72013c02a8a1316fa4f944f6405580aa013c79c8045008e19c412991da80ab293c027c047009e00e2029c77900890146366843e809f01140ca826c808f011c0228f3900c9011e022843f1e7227e43668a0080170114005804e808b011434080530d9201440fc830d008d014e02285f70071014679c81ea808f07ac4018f4701210036023800c805f18240174025804a0032005c00b0019013e02b800c809b06dc006404b89360032020c0d9001900ee14b800c806f2e8400640358c12336a018c897001900b68fd800c80574df400640298bb60032010c6090b21007e317800c803b00747af400d803e003401680350fe23d8c010803113c2082459e401f806e3d0c018802d005243d43f88f631a6e269c0168029006e43d43fd87230dca1fc47b180270d2200840188153005608247cf84d7033e3e6c223817902f613f420b82a3020a026c25b801520de1b7400f8b0d19c210242379162806f0084018803b0082012c01b804d0fe23d8c1048ae4808300c4010802d001a00d40208b04809b00b435c8028809700c40108157005a040401440418fe23d8c7638b6c807700b40108031005204244c240378052173c2e9803700b100ae0148031005a008401582c50d722d0c3f88f6308fd00b601d8029005a0cb4197832900fa038201dc029005a0cbc00689e0805b3ce4194800d160a01f4125400d806200a401081b1005200340b2802d0061003600689d3004200a401d80410cb2530c86f4041865200840188e950022057c009824b068e055c5f4851c80771b1c79c8628806b00a47f090ff006900661eb832f02aa00649ae402d9e9a269a010c02d007600a401886b70fe23d8c01080ad1435008601480310d6e1fc47b18020805b00ec01687f1008229bc014804b00ba286a025c02927d20654503402d805241e480a802c80830ca401480311ec63a1479f8107029e0c3c7448a1a807719a40144037801a2bf201acb2d001a2d92018c031006a3ce4578403596aa00a452887e9138100c64e080290062113c1d18abf0ce2009c34b90ab002a294403887f90fee4f0c83785e90f8a1e3c1ed8b4f15e247ac2b594dd169900c60148b3f0062270483b8af1065e00dc1d18027113e111c5a481150d0a12e401a87f70f26123201bcb5500622704014907715e21fa452840319e722afc59f802915e20cb401880350fe23b1c01b8a9b0fc20d0c5284037804e2d240148abf0ce20cb401a87f70f1e3e2c2b387f90f0e12e48aa8b4f00b62d340068b1d0b122cc2018c029157e2bc41968b3f0ce22d5401887f11d0a3ffc598403180523f8435a8b4d0ba600c201ac0291fc243fc5a68031801a2c72016ca29001a298a015c0290b9e246c0068b5a803f136491c83d7165d003633d85df1d4a404c1c2801f001a070c01584df0062114c228804b009a00b4051840307960e0466d8cff066a004c0af84ed049100c68098385001a19ec23e83cd003e00ac26f8ea5038614b463e915f0c2a049401a85510d1a155c01884eb009a0fbc6b58e6d1cca)) (q (ReplayFast.packedGroup 3 0x40018005001a002c8998321243e2a82001c0052266003400181e70002002c0078ce68007000c00940058002003400580050492487c5af4005802600040068b5103ce000e63d800c800300140008003001a008c008800b000e36946d58ced0086002400b8db31b3e37040c9825903ea030c6ba8281243e04f43a58d43007e00cc0818dba800f0014001800b1caa06446994005a266000c006801b02d5000600680050022000400b80068003007400c8003002a145c00682690002028c2a0401d8112002a00cc00b243e022200ac019000600340058015243e111200ac47b023619ec00a8bcd176500567b0909f0012) (ReplayFast.packedGroup 0 0x1e72000c0c4800080070cec19a800182be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27952 : (runProg 6 (evenMask 217) (s27952,get4 s27952 0) p27952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27952 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R (R Z4944 u79 79) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,Z6306,Z1972,Z1972⟩,⟨(R u117 Z2836 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4234,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5229,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2188 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u65 Z431 65),Z4652,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1422 91),Z5580,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3384⟩,⟨⟨Z706,(R Z4820 u78 78),Z706,Z706⟩,⟨Z1750,(R Z5994 u95 95),Z1750,Z1750⟩,⟨Z2699,(R (R Z7247 u64 64) u128 128),Z2699,Z2699⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3988 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z4991 u79 79) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2040,Z6374,Z2040,Z2040⟩,⟨Z2898,(R (R Z7666 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z251 u22 22),Z4298,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5294,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2230,Z2230⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u91 Z535 91),Z4702,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1496 u95 95),(R Z5686 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7013 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3443⟩,⟨⟨(R Z779 u32 32),(R (R Z4852 u78 78) u103 103),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1816 u103 103),Z6078,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),Z7341,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4046 u78 78),Z88,Z88⟩,⟨(R u86 Z1123 86),(R Z5022 u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2080 u103 103),(R Z6458 u95 95),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2926 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4486,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1312,(R Z5395 u109 109),Z1312,Z1312⟩,⟨(R u60 Z2261 60),(R (R Z6778 u64 64) u128 128),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4745 u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1544 86),(R Z5794 u109 109),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2609,(R Z7064 u46 46),Z2609,Z2609⟩,Z3503⟩,⟨⟨(R u86 Z895 86),(R (R Z4879 u78 78) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1854 68),Z6146,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7389 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4106 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,(R Z5042 u79 79),Z1153,Z1153⟩,⟨(R u106 Z2171 106),(R Z6560 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4596,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),(R Z5535 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2386 106),Z6901,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3327⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4783 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1659,Z5856,Z1659,Z1659⟩,⟨Z2660,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2660,Z2660⟩,Z3613⟩,⟨⟨(R u91 Z961 91),(R Z4900 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,(R (R Z6230 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7475 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4950 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,Z6322,Z1976,Z1976⟩,⟨Z2859,(R (R Z7577 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),Z5234,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R (R Z6669 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z462 u42 42),Z4666,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1431 96),(R Z5654 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2485,(R (R Z6970 u64 64) u128 128),Z2485,Z2485⟩,Z3390⟩,⟨⟨Z711,(R Z4825 u78 78),Z711,Z711⟩,⟨Z1765,(R Z6018 u47 47),Z1765,Z1765⟩,⟨(R Z2714 u124 124),(R (R Z7287 u46 46) u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4013 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R Z4998 u79 79),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2052,Z6382,Z2052,Z2052⟩,⟨(R Z2907 u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z281,(R Z4378 u103 103),Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5312,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z551 4),Z4714,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z5698,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7024 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3465⟩,⟨⟨(R u96 Z803 96),(R (R Z4857 u78 78) u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1825 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7358 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4058 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1127 86),(R Z5028 u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2095 57),(R Z6478 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4498,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z5408,Z1320,Z1320⟩,⟨(R u106 Z2272 106),Z6823,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z589 68),(R (R Z4750 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1573,(R Z5819 u109 109),Z1573,Z1573⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,Z3547⟩,⟨⟨(R u86 Z908 86),(R Z4884 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1862 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4116 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5047 u79 79),Z1161,Z1161⟩,⟨(R u106 Z2176 106),(R Z6577 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7826 u64 64) u128 128),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),Z4608,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),Z5555,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2433,(R (R Z6916 u64 64) u128 128),Z2433,Z2433⟩,Z3351⟩,⟨⟨Z655,(R Z4790 u78 78),Z655,Z655⟩,⟨(R u65 Z1692 65),Z5865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2667,Z2667⟩,Z3635⟩,⟨⟨(R u4 Z976 4),(R (R Z4926 u79 79) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,(R Z6260 u95 95),Z1952,Z1952⟩,⟨Z2806,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2806,Z2806⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z4970 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2000,(R Z6338 u47 47),Z2000,Z2000⟩,⟨(R Z2881 u64 64),(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5257,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2216,Z6682,Z2216,Z2216⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u106 Z482 106),Z4678,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1469,(R Z5662 u103 103),Z1469,Z1469⟩,⟨Z2493,Z6990,Z2493,Z2493⟩,Z3417⟩,⟨⟨Z719,(R Z4842 u78 78),Z719,Z719⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨(R Z2718 u124 124),(R Z7298 u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1113 86),(R (R (R Z5004 u79 79) u103 103) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2070,Z6402,Z2070,Z2070⟩,⟨(R Z2911 u128 128),(R (R Z7696 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z303,Z4414,Z303,Z303⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6740,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R u4 Z560 4),(R (R Z4734 u78 78) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,(R (R Z5728 u103 103) u109 109),Z1519,Z1519⟩,⟨Z2581,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3472⟩,⟨⟨(R u1 Z814 1),(R Z4870 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6110,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7364 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4079 u79 79) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1131,(R (R Z5032 u79 79) u109 109),Z1131,Z1131⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4529 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z5523,Z1328,Z1328⟩,⟨(R u106 Z2281 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3237 u47 47)⟩,⟨⟨Z602,(R (R Z4773 u78 78) u103 103),Z602,Z602⟩,⟨(R u96 Z1646 96),(R Z5830 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2644,(R Z7086 u95 95),Z2644,Z2644⟩,Z3586⟩,⟨⟨(R Z938 u27 27),(R Z4889 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z7428,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4192,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R Z5056 u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2180 106),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4630 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5562 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R Z6931 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,Z3357⟩,⟨⟨Z663,(R Z4795 u78 78),Z663,Z663⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u60 Z2675 60),(R Z7179 u95 95),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3644⟩,⟨⟨(R u4 Z984 4),(R Z4932 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R Z6282 u47 47),Z1961,Z1961⟩,⟨(R u53 Z2810 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4974 u79 79),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2032,Z6350,Z2032,Z2032⟩,⟨Z2891,(R (R Z7642 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z225,Z4286,Z225,Z225⟩,⟨(R u96 Z1226 96),Z5281,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2224,Z2224⟩,(R u60 Z3066 60)⟩,⟨⟨Z515,Z4690,Z515,Z515⟩,⟨Z1473,Z5678,Z1473,Z1473⟩,⟨(R Z2503 u128 128),(R (R Z7005 u46 46) u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3425⟩,⟨⟨Z758,(R Z4847 u78 78),Z758,Z758⟩,⟨Z1805,Z6046,Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z7305,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1118 86),(R (R Z5008 u79 79) u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4477,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1300,(R Z5369 u103 103),Z1300,Z1300⟩,⟨(R u60 Z2248 60),Z6749,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4740 u78 78) u79 79) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 Z1531 86),(R Z5738 u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2601,(R Z7044 u95 95),Z2601,Z2601⟩,Z3493⟩,⟨⟨(R u65 Z849 65),(R Z4875 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7379 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4093 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R Z5037 u79 79),Z1137,Z1137⟩,⟨(R u106 Z2163 106),Z6514,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),(R Z7800 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4540 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,Z5528,Z1336,Z1336⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z620,(R Z4778 u78 78),Z620,Z620⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5838,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2648,(R Z7128 u95 95),Z2648,Z2648⟩,Z3594⟩,⟨⟨(R u91 Z948 91),(R Z4894 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4212 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R Z5224 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2184 106),Z6634,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4643 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5570,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2472,(R Z6943 u47 47),Z2472,Z2472⟩,Z3375⟩,⟨⟨(R Z675 u46 46),(R (R Z4815 u78 78) u103 103),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1738 u42 42),Z5978,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u60 Z2684 60),(R Z7193 u95 95),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3651⟩,⟨⟨(R u4 Z990 4),(R Z4938 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,(R (R Z6292 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z7533 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z4945 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z6310,Z1973,Z1973⟩,⟨(R u117 Z2843 117),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4237,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),Z5230,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z436,Z4654,Z436,Z436⟩,⟨(R u91 Z1423 91),Z5582,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2481,Z6965,Z2481,Z2481⟩,Z3385⟩,⟨⟨Z707,(R Z4821 u78 78),Z707,Z707⟩,⟨(R u106 Z1752 106),Z6002,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2704,(R (R Z7256 u64 64) u128 128),Z2704,Z2704⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3993 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z4993 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2044,Z6377,Z2044,Z2044⟩,⟨Z2901,(R (R Z7672 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u86 Z264 86),Z4306,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,(R (R Z6710 u64 64) u128 128),Z2232,Z2232⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),Z4704,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1497 u95 95),Z5689,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3456⟩,⟨⟨Z780,(R (R Z4853 u78 78) u103 103),Z780,Z780⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4047 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1124 86),(R Z5023 u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2081 u103 103),Z6466,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4489,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,Z5401,Z1313,Z1313⟩,⟨(R Z2264 u42 42),Z6781,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z4746 u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1567,Z5798,Z1567,Z1567⟩,⟨Z2610,(R Z7065 u47 47),Z2610,Z2610⟩,Z3505⟩,⟨⟨(R u86 Z897 86),(R (R Z4881 u78 78) u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1857 68),Z6150,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4108 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,(R Z5043 u79 79),Z1155,Z1155⟩,⟨(R u106 Z2173 106),Z6562,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4600,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R Z5537 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2388,Z6902,Z2388,Z2388⟩,Z3331⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4785 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z7156,Z2661,Z2661⟩,Z3620⟩,⟨⟨Z966,(R Z4903 u78 78),Z966,Z966⟩,⟨(R Z1945 u46 46),Z6234,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2787 117),Z7477,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z4951 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,Z6326,Z1978,Z1978⟩,⟨Z2871,(R (R Z7587 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),(R Z5247 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2210 u47 47),(R (R Z6670 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z464 u42 42),Z4670,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1432 96),(R (R Z5655 u103 103) u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2487,(R Z6978 u46 46),Z2487,Z2487⟩,Z3412⟩,⟨⟨Z713,(R (R Z4838 u78 78) u103 103),Z713,Z713⟩,⟨Z1771,Z6022,Z1771,Z1771⟩,⟨Z2715,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2715,Z2715⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4015 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),(R Z5000 u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2055,(R Z6390 u47 47),Z2055,Z2055⟩,⟨Z2908,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z291,(R Z4390 u109 109),Z291,Z291⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5329 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2236,(R Z6728 u47 47),Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z554 4),Z4718,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1506,Z5703,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩,⟨⟨(R u96 Z804 96),(R (R Z4858 u78 78) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1827 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7359 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4066 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1128 86),(R (R Z5029 u79 79) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2097 57),(R Z6482 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2932 121),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4506,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z5413,Z1322,Z1322⟩,⟨Z2273,(R (R Z6828 u64 64) u128 128),Z2273,Z2273⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z4768 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5823 u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2634,(R Z7078 u46 46),Z2634,Z2634⟩,Z3550⟩,⟨⟨Z914,(R Z4885 u78 78),Z914,Z914⟩,⟨(R u68 Z1863 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4118 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1162,(R Z5049 u79 79),Z1162,Z1162⟩,⟨(R u106 Z2177 106),(R Z6582 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u1 Z392 1),Z4618,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z5559 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2448 u103 103) u109 109),(R Z6923 u95 95),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,Z3352⟩,⟨⟨Z657,(R (R Z4791 u78 78) u109 109),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5871,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2668 60),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3637⟩,⟨⟨(R u4 Z978 4),(R Z4928 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,Z6266,Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3973 u78 78) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R (R Z4971 u79 79) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2001 u47 47),Z6342,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4270 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1221 86),(R Z5261 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2220,(R (R Z6686 u64 64) u128 128),Z2220,Z2220⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z487 u78 78),Z4680,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,(R Z5672 u109 109),Z1470,Z1470⟩,⟨Z2495,(R (R Z6991 u64 64) u128 128),Z2495,Z2495⟩,Z3420⟩,⟨⟨Z722,(R Z4843 u78 78),Z722,Z722⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z7301,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z5005 u79 79) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2071,(R Z6414 u95 95),Z2071,Z2071⟩,⟨(R u57 Z2914 57),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,Z4416,Z304,Z304⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨Z2240,Z6742,Z2240,Z2240⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z4735 u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1527 96),(R (R Z5730 u103 103) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2582,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3488⟩,⟨⟨(R u65 Z840 65),(R Z4871 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z6114,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R (R Z7367 u47 47) u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4080 u79 79) u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1132,(R (R Z5034 u79 79) u109 109),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6498 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4530 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5524 u109 109),Z1329,Z1329⟩,⟨(R Z2293 u124 124),(R (R Z6878 u46 46) u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3254⟩,⟨⟨Z603,(R Z4775 u78 78),Z603,Z603⟩,⟨(R u96 Z1649 96),(R Z5833 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,Z7093,Z2645,Z2645⟩,Z3589⟩,⟨⟨Z940,(R Z4890 u78 78),Z940,Z940⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4198,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,Z5194,Z1178,Z1178⟩,⟨(R u106 Z2181 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4634 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5564 u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6934,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3359⟩,⟨⟨Z664,(R Z4797 u78 78),Z664,Z664⟩,⟨(R Z1734 u42 42),Z5966,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 Z2677 60),(R Z7184 u46 46),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3645⟩,⟨⟨(R u4 Z986 4),(R Z4933 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R Z6284 u47 47),Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7513 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4975 u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2033,Z6354,Z2033,Z2033⟩,⟨Z2892,(R (R Z7651 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z228,Z4290,Z228,Z228⟩,⟨(R u96 Z1228 96),(R Z5288 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,(R Z6702 u47 47),Z2225,Z2225⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z517 u27 27),Z4692,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1479,Z5679,Z1479,Z1479⟩,⟨(R Z2504 u128 128),(R (R Z7006 u47 47) u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3427⟩,⟨⟨Z759,(R Z4848 u78 78),Z759,Z759⟩,⟨(R Z1813 u103 103),Z6054,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4043 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1119 86),(R (R Z5010 u79 79) u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2077 u103 103),Z6442,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2920 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4478,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1302,(R Z5371 u103 103),Z1302,Z1302⟩,⟨(R u60 Z2250 60),(R (R Z6763 u64 64) u128 128),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z574 68),(R (R Z4742 u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5748 u103 103),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2602,(R (R Z7052 u64 64) u128 128),Z2602,Z2602⟩,Z3498⟩,⟨⟨Z864,(R (R Z4876 u78 78) u109 109),Z864,Z864⟩,⟨(R u68 Z1848 68),Z6130,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7385 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4095 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1143,(R Z5038 u79 79),Z1143,Z1143⟩,⟨(R u106 Z2164 106),Z6526,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4550 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,Z5530,Z1337,Z1337⟩,⟨(R Z2320 u46 46),(R (R Z6883 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4779 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5839,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2649,(R Z7133 u46 46),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u91 Z954 91),(R Z4896 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1907 117),Z6214,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4220,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z5226,Z1182,Z1182⟩,⟨(R u106 Z2185 106),(R Z6642 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4646 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6945 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3376⟩,⟨⟨(R Z676 u46 46),(R Z4817 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u106 Z1743 106),Z5982,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2693,(R Z7199 u47 47),Z2693,Z2693⟩,Z3671⟩,⟨⟨(R u68 Z999 68),(R Z4940 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z4946 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,(R Z6314 u95 95),Z1974,Z1974⟩,⟨(R u117 Z2845 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4238,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5231,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2191,(R Z6662 u47 47),Z2191,Z2191⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z440,Z4656,Z440,Z440⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5583,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2482,(R Z6967 u46 46),Z2482,Z2482⟩,Z3386⟩,⟨⟨Z708,(R Z4822 u78 78),Z708,Z708⟩,⟨(R u106 Z1755 106),Z6006,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2705,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2705,Z2705⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z4994 u79 79) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,Z6378,Z2046,Z2046⟩,⟨Z2904,(R (R Z7677 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u86 Z270 86),Z4308,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6716,Z2233,Z2233⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z546,Z4706,Z546,Z546⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7019 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3458⟩,⟨⟨(R Z783 u32 32),(R (R Z4854 u78 78) u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1818,(R Z6090 u47 47),Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z7350 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4053 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1125 86),(R Z5025 u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2082,Z6470,Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4490,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨(R u106 Z2269 106),Z6787,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3209⟩,⟨⟨(R u68 Z586 68),(R (R Z4747 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,Z5802,Z1568,Z1568⟩,⟨Z2611,Z7066,Z2611,Z2611⟩,Z3540⟩,⟨⟨(R u86 Z901 86),(R (R Z4882 u78 78) u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1859 68),(R Z6158 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4113 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1156,(R Z5045 u79 79),Z1156,Z1156⟩,⟨(R u106 Z2174 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4604,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1375 91),(R Z5538 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2391 106),(R Z6908 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3337⟩,⟨⟨Z653,(R Z4787 u78 78),Z653,Z653⟩,⟨(R u1 Z1674 1),Z5859,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,(R (R Z7162 u64 64) u128 128),Z2665,Z2665⟩,Z3632⟩,⟨⟨Z970,(R Z4923 u79 79),Z970,Z970⟩,⟨(R Z1948 u46 46),Z6250,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7478 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3898 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z4967 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨Z2878,(R (R Z7596 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),Z4250,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),Z5249,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u47 47),(R Z6674 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z466 u42 42),Z4674,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1447,(R Z5659 u103 103),Z1447,Z1447⟩,⟨Z2489,Z6980,Z2489,Z2489⟩,Z3413⟩,⟨⟨Z716,(R Z4840 u78 78),Z716,Z716⟩,⟨Z1782,(R (R Z6026 u64 64) u128 128),Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1108 86),(R Z5001 u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2056,Z6394,Z2056,Z2056⟩,⟨(R Z2909 u128 128),(R (R Z7687 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z301,Z4398,Z301,Z301⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5332 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2237,(R (R Z6730 u64 64) u128 128),Z2237,Z2237⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z555 4),Z4730,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z5704,Z1507,Z1507⟩,⟨Z2560,(R (R Z7030 u64 64) u128 128),Z2560,Z2560⟩,Z3470⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4868 u78 78) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1828 4),Z6102,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7360,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4068 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R Z5030 u79 79) u109 109),Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6486,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4510,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5417,Z1325,Z1325⟩,⟨Z2275,(R (R Z6847 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4770 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),(R Z5824 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,Z7080,Z2635,Z2635⟩,Z3566⟩,⟨⟨Z917,(R Z4887 u78 78),Z917,Z917⟩,⟨(R u68 Z1864 68),Z6170,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4120 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,(R Z5052 u79 79),Z1165,Z1165⟩,⟨(R u106 Z2178 106),(R Z6594 u95 95),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u1 Z396 1),Z4620,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1387 91),(R Z5560 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z6929 u47 47),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3353⟩,⟨⟨Z658,(R Z4792 u78 78),Z658,Z658⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2671 60),(R (R Z7172 u64 64) u128 128),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3641⟩,⟨⟨(R u4 Z980 4),(R (R Z4929 u79 79) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1957,Z6270,Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3975 u78 78) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z4972 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2003 u47 47),(R (R Z6346 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2884 u64 64),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4278,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5264 u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2221,(R (R Z6690 u46 46) u47 47),Z2221,Z2221⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨Z1471,Z5675,Z1471,Z1471⟩,⟨Z2498,Z6999,Z2498,Z2498⟩,Z3422⟩,⟨⟨(R Z729 u47 47),(R Z4844 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1790,Z6038,Z1790,Z1790⟩,⟨(R u53 Z2722 53),(R Z7303 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4034 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1115 86),(R (R Z5006 u79 79) u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2072,Z6422,Z2072,Z2072⟩,⟨(R u57 Z2916 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4418,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨Z2241,(R Z6744 u46 46),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z4737 u78 78) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5731 u103 103) u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2585,(R (R Z7036 u64 64) u128 128),Z2585,Z2585⟩,Z3489⟩,⟨⟨(R u65 Z843 65),(R Z4872 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z6118,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4088 u79 79),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1134,(R (R Z5035 u79 79) u109 109),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6506,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4534 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5525,Z1331,Z1331⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6879 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3258 u128 128)⟩,⟨⟨Z609,(R (R Z4776 u78 78) u109 109),Z609,Z609⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5834 u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2646,(R (R Z7117 u64 64) u128 128),Z2646,Z2646⟩,Z3591⟩,⟨⟨(R Z941 u27 27),(R Z4892 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1879 53),Z6190,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R Z7449 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4200,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),Z5206,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2182 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4641 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R Z5565 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R Z6937 u95 95),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,Z3372⟩,⟨⟨Z666,(R Z4798 u78 78),Z666,Z666⟩,⟨Z1735,Z5970,Z1735,Z1735⟩,⟨(R u60 Z2681 60),(R Z7185 u47 47),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3647⟩,⟨⟨(R u4 Z987 4),(R Z4935 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1964,Z6286,Z1964,Z1964⟩,⟨(R u53 Z2818 53),(R Z7522 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4977 u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2036,Z6358,Z2036,Z2036⟩,⟨Z2895,(R (R Z7656 u46 46) u95 95),Z2895,Z2895⟩⟩,⟨⟨(R Z249 u22 22),Z4291,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1235,(R Z5290 u109 109),Z1235,Z1235⟩,⟨Z2226,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2226,Z2226⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z518 u27 27),Z4694,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1490,(R Z5683 u109 109),Z1490,Z1490⟩,⟨(R Z2505 u128 128),(R Z7007 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3428⟩,⟨⟨Z760,(R (R Z4850 u78 78) u103 103),Z760,Z760⟩,⟨(R Z1814 u103 103),Z6074,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z7330,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z5011 u79 79) u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2078 u103 103),(R (R Z6446 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7735 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,Z4479,Z334,Z334⟩,⟨Z1305,Z5386,Z1305,Z1305⟩,⟨(R u60 Z2252 60),Z6773,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1539 96),(R Z5749 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2607,(R Z7059 u95 95),Z2607,Z2607⟩,Z3500⟩,⟨⟨(R Z885 u22 22),(R (R Z4877 u78 78) u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1851 68),(R Z6134 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4096 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,(R Z5040 u79 79),Z1146,Z1146⟩,⟨(R u106 Z2166 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),(R Z7805 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4552 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z5531,Z1338,Z1338⟩,⟨(R Z2321 u47 47),Z6899,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4780 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5848,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2658,Z7135,Z2658,Z2658⟩,Z3596⟩,⟨⟨Z956,(R Z4897 u78 78),Z956,Z956⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6222 u47 47),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2784 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4222 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1189,(R Z5227 u109 109),Z1189,Z1189⟩,⟨(R u106 Z2186 106),Z6646,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4649,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5573,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6953,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3380⟩,⟨⟨(R Z677 u46 46),(R (R Z4818 u78 78) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1744,Z5986,Z1744,Z1744⟩,⟨Z2695,(R (R Z7201 u64 64) u128 128),Z2695,Z2695⟩,Z3672⟩,⟨⟨(R u68 Z1002 68),(R (R Z4941 u79 79) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,Z6298,Z1970,Z1970⟩,⟨(R u117 Z2833 117),Z7550,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z4948 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,Z6318,Z1975,Z1975⟩,⟨(R u117 Z2847 117),(R Z7574 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4239,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5233,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2197,Z6666,Z2197,Z2197⟩,(R u57 Z3010 57)⟩,⟨⟨Z461,Z4658,Z461,Z461⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5586,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2484,Z6969,Z2484,Z2484⟩,Z3388⟩,⟨⟨Z710,(R Z4824 u78 78),Z710,Z710⟩,⟨Z1761,Z6010,Z1761,Z1761⟩,⟨(R Z2713 u124 124),(R (R Z7282 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u78 78) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z4995 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z6379,Z2050,Z2050⟩,⟨(R Z2906 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4310,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),Z5309,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z6719,Z2234,Z2234⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z548 4),Z4708,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1499 u95 95),Z5697,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3462⟩,⟨⟨(R Z784 u32 32),(R (R Z4855 u78 78) u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1822 4),Z6094,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7356,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4056 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1126 86),(R Z5027 u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2083,Z6474,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4494,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,Z5404,Z1317,Z1317⟩,⟨(R u106 Z2270 106),(R (R Z6792 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3211⟩,⟨⟨(R u68 Z587 68),(R (R Z4749 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1569,Z5812,Z1569,Z1569⟩,⟨Z2613,(R (R Z7067 u64 64) u128 128),Z2613,Z2613⟩,Z3546⟩,⟨⟨(R u86 Z903 86),(R Z4883 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7393 u46 46),Z2753,Z2753⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4115 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R Z5046 u79 79),Z1158,Z1158⟩,⟨(R u106 Z2175 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2946,(R (R Z7817 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z387,Z4606,Z387,Z387⟩,⟨(R u91 Z1376 91),(R Z5540 u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6914 u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3341⟩,⟨⟨Z654,(R (R Z4788 u78 78) u103 103),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z7167 u46 46) u47 47),Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u4 Z973 4),(R Z4925 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),Z6254,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7484 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3950,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z4968 u79 79) u103 103),Z1023,Z1023⟩,⟨(R Z1998 u47 47),(R Z6334 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2880 u64 64),(R (R Z7601 u46 46) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4252,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),Z5251,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2215 u47 47),(R Z6678 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z476 106),Z4676,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1450,(R Z5661 u103 103),Z1450,Z1450⟩,⟨Z2491,(R (R Z6981 u64 64) u128 128),Z2491,Z2491⟩,Z3415⟩,⟨⟨Z717,(R (R Z4841 u78 78) u109 109),Z717,Z717⟩,⟨Z1787,(R (R Z6028 u64 64) u128 128),Z1787,Z1787⟩,⟨(R Z2717 u124 124),(R (R Z7292 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R Z4026 u78 78),Z35,Z35⟩,⟨(R u86 Z1110 86),(R (R Z5003 u79 79) u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2067,(R (R Z6398 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2910 u128 128),(R Z7688 u95 95),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z302,Z4406,Z302,Z302⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6733,Z2238,Z2238⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z557 4),Z4732,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,(R Z5721 u103 103),Z1510,Z1510⟩,⟨Z2576,(R (R Z7031 u46 46) u47 47),Z2576,Z2576⟩,Z3471⟩,⟨⟨Z811,(R Z4869 u78 78),Z811,Z811⟩,⟨(R u4 Z1831 4),Z6106,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4077 u79 79) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R (R Z5031 u79 79) u109 109),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4526 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R Z5521 u103 103),Z1326,Z1326⟩,⟨(R u106 Z2279 106),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z599,(R Z4772 u78 78),Z599,Z599⟩,⟨(R u96 Z1644 96),(R Z5828 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2639,(R (R Z7081 u64 64) u128 128),Z2639,Z2639⟩,Z3570⟩,⟨⟨Z924,(R Z4888 u78 78),Z924,Z924⟩,⟨Z1865,Z6174,Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z7399,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4190,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1176 u95 95),(R Z5053 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2179 106),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2951 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4626 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5561 u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6930,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3355⟩,⟨⟨Z660,(R Z4793 u78 78),Z660,Z660⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨Z2673,Z7173,Z2673,Z2673⟩,Z3642⟩,⟨⟨(R u4 Z982 4),(R Z4930 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1959,Z6274,Z1959,Z1959⟩,⟨(R u53 Z2809 53),Z7495,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3976 u78 78) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4973 u79 79),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2030,(R (R Z6348 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R (R Z7632 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4282 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5266 u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2222,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2222,Z2222⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z514 u27 27),Z4688,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1472,Z5676,Z1472,Z1472⟩,⟨(R Z2501 u128 128),(R (R Z7000 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3424⟩,⟨⟨(R Z731 u47 47),(R Z4845 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1799,Z6042,Z1799,Z1799⟩,⟨(R u53 Z2723 53),(R Z7304 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1116 86),(R (R Z5007 u79 79) u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2073,Z6426,Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R Z7723 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4470 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1299,Z5354,Z1299,Z1299⟩,⟨Z2242,(R (R Z6747 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z4739 u78 78) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1530 96),(R Z5734 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2598,Z7038,Z2598,Z2598⟩,Z3491⟩,⟨⟨(R u65 Z845 65),(R Z4874 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z6122,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4092 u79 79) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,(R Z5036 u79 79),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z6510,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4538 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,Z5527,Z1334,Z1334⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z615,(R Z4777 u78 78),Z615,Z615⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5837 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2647,(R Z7119 u95 95),Z2647,Z2647⟩,Z3593⟩,⟨⟨(R Z942 u27 27),(R Z4893 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z7451,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4210 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),Z5223,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2183 106),Z6630,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7842 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4642 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5567,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2454,Z6940,Z2454,Z2454⟩,Z3373⟩,⟨⟨Z669,(R Z4814 u78 78),Z669,Z669⟩,⟨(R Z1736 u42 42),Z5974,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2683 60),(R (R Z7187 u64 64) u128 128),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3649⟩,⟨⟨(R u4 Z989 4),(R Z4936 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,(R (R Z6290 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2820 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3987 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z4978 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2038,(R Z6366 u95 95),Z2038,Z2038⟩,⟨Z2897,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z250,Z4294,Z250,Z250⟩,⟨(R u57 Z1242 57),(R Z5291 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2228,Z2228⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u91 Z529 91),Z4696,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u95 95),(R Z5685 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2506 u128 128),(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3430⟩,⟨⟨Z762,(R (R (R Z4851 u78 78) u103 103) u109 109),Z762,Z762⟩,⟨Z1815,Z6077,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z7340 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4045 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5021 u79 79) u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2079 u103 103),Z6450,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2922 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4482 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1307,(R Z5393 u109 109),Z1307,Z1307⟩,⟨(R u60 Z2259 60),(R Z6775 u46 46),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z4744 u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5792 u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2608,Z7062,Z2608,Z2608⟩,Z3501⟩,⟨⟨(R Z890 u22 22),(R (R Z4878 u78 78) u109 109),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1853 68),Z6142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7388 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4104 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,(R Z5041 u79 79),Z1151,Z1151⟩,⟨(R u106 Z2167 106),(R Z6558 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4594,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R Z5533 u103 103),Z1339,Z1339⟩,⟨(R u106 Z2385 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3319⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4782 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5855,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2659,(R (R Z7136 u64 64) u128 128),Z2659,Z2659⟩,Z3611⟩,⟨⟨(R u91 Z958 91),(R Z4899 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4230,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1192,Z5228,Z1192,Z1192⟩,⟨(R u106 Z2187 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4650,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5579,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6957,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3382⟩,⟨⟨(R Z678 u46 46),(R Z4819 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u106 Z1749 106),Z5990,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2698,(R (R Z7237 u64 64) u128 128),Z2698,Z2698⟩,Z3675⟩,⟨⟨(R u68 Z1004 68),(R Z4943 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,Z6302,Z1971,Z1971⟩,⟨(R u117 Z2834 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27952 ok27952)
